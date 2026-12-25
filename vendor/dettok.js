/* FirstAI.dettok — deterministic symbolic tokenizer + combinator evaluator.
 * Implements the holder's portable ASCII BNF grammar + type-checking spec
 * (2026-11-28, second message): Lex -> Bind -> Combine -> Emit over typed token
 * classes, BNF statements/expressions, TYPE_REC domain/conv/scale records, and
 * inference rules T-1..T-5 with deterministic diagnostic codes.
 *
 * MIGRATION (session-37 syntax retired): the new BNF has functional calls ONLY —
 * there is no infix ⊕/∘/⊗ production, no `@` separator, no `.` composition token,
 * and comparisons exist ONLY inside ASSERT(...). Bare ⊕/∘/⊗/∆ now fail with an
 * explicit error naming the functional form (e.g. "write fuse(a, b, c)"). The old
 * demo expression is rewritten below as DEMO_PROGRAM in valid BNF.
 *
 * SPEC AMBIGUITIES resolved here (all documented, per holder rulings session-39):
 *  (a) T-1 names "/" but gives no division rule -> T-DIV is NOT a mirror of MUL.
 *      (SCALAR,SCALAR)->SCALAR with conv fold (scale: numerator tag wins, unit
 *      ratio tracked coarsely); (T,SCALAR)->T only for T in VECTOR/MATRIX/TENSOR
 *      (conv fold, scale kept — 1/scale_scalar applied at runtime); (SCALAR,T)
 *      rejected as ambiguous (reciprocal vs inverse vs Hadamard); same-domain
 *      Hadamard only for SCALAR/VECTOR/MATRIX/TENSOR (GRAPH/DIST/LEDGER rejected);
 *      a constant zero denominator (literal 0, or a constant vector containing 0)
 *      fails the static non-zero guard with ERR_ASSERT_FAILED; non-constant
 *      denominators are VALID with the dynamic guard (abs(b) > eps) noted.
 *  (b) T-SCALE-L/R both accepted (k*x and x*k infer x.domain), but each T-SCALE
 *      MUL node carries node.scaleKind for audit: "numeric" (NUM_LIT),
 *      "convention-factor" (k_-prefixed rescaling factor), "scalar-param" (other
 *      scalar vars). Amplitude scaling vs convention alignment stay separable.
 *  (c) `f . g` has no lexer token (no DOT class) -> compose(f, g) canonical;
 *      bare ∘ is NOT infix (rejected, naming compose(f,g)), but ∘(f, g) as a
 *      functional sym_call IS accepted (arity-2 SYM_UNI callee). Scalar/Hadamard
 *      (*), outer coupling (⊗/tprod), composition (∘/compose) stay separated.
  *  (d) COLON is lexed and RESERVED_UNUSED (no production yet — future: type/conv
  *      ascription, labeled args); stray `:` fails as ERR_RESERVED_TOKEN_COLON
  *      (message names RESERVED_UNUSED), never silently ignored. A stray `.`
  *      fails as ERR_UNEXPECTED_CHAR_DOT (the lexer never glues `.` to a
  *      number/ident — "3." and ".5" split — so it always surfaces explicitly).
  *      NOTE (map audit 2026-11-29): this "glue" is LEXER-gluing only, NOT the
  *      filed Floer/Klein glue (rows 1201/1204, OPT-CORE-0061: H0->H1 glue=ending,
  *      closure=broken) — 1201/1204 remain unincorporated, no claim otherwise.
  *  (e) Non-constant ASSERT (e.g. ASSERT(x == x)) cannot evaluate statically ->
 *      VALID-deferred (only a provably-FALSE constant invariant fails).
  *  (f) BOOL/GRAPH/DIST/TENSOR participate in ADD/SUB/MUL only under the same
  *      rules (same-domain + conv fold); BOOL in arithmetic always rejects.
  *  (h) Shape conflicts degrade to unknown (null) and are SIDELINED, not
  *      dropped: each conflict appends a structured note to result.shapeNotes
  *      {rule, op, left, right, leftShape, rightShape, pos} for later analysis
  *      when spare time/compute/method allow. Glitches are features waiting
  *      to be expressed under the right conditions. No VALID/INVALID change.
  *  (g) Constant folding is pure-ASCII-arithmetic only; 0/0=NaN and x/0=Inf follow
 *      JS number semantics deterministically (comparisons still decide).
 * Pure JS, no deps. symtok.js (statistical ledger codec) is untouched. */
(function () {
  "use strict";

  // ---- 1. Lex -------------------------------------------------------------
  // Lexer token types (superset of the grammar terminals; classOf() maps each
  // token to its grammar terminal; anything else is OTHER -> parse rejects).
  // NEWLINE is significant (statement separator) and always emitted; WS only
  // with keepWS. Total: every char lexes; nothing throws.
  const WS_CH = new Set([" ", "\t", "\n", "\r", "\f", "\v", " "]);
  const TWO_CHAR_OPS = ["**", "==", "!=", "<=", ">="];
  const OP1 = new Set(["+", "-", "*", "/", "=", "<", ">", "!", "%", "^", "&", "|", "~", "?", "$", "#"]);
  const DELIM1 = new Set(["(", ")", "[", "]", "{", "}", ",", ":", ";", "@", ".", "\"", "'", "\\", "`"]);
  const NUM_RE = /^(?:\d+(?:\.\d+)?)(?:[eE][+-]?\d+)?/;
  const IDENT_RE = /^[A-Za-z_][A-Za-z0-9_]*/;

  function isWS(ch) { return WS_CH.has(ch) || /\s/.test(ch); }
  function isLetter(ch) { return (ch >= "a" && ch <= "z") || (ch >= "A" && ch <= "Z") || ch === "_"; }
  function isDigit(ch) { return ch >= "0" && ch <= "9"; }

  // lex(src, {keepWS}) -> [{t, s, pos}]; t in SYM_UNI|IDENT_ASCII|NUM_LIT|
  // OP_ASCII|DELIM|WS|NEWLINE; pos = UTF-16 offset.
  function lex(src, opts) {
    const keepWS = !!(opts && opts.keepWS);
    const toks = [];
    let i = 0;
    while (i < src.length) {
      const ch = src[i];
      if (isWS(ch)) {
        let j = i + 1, nl = (ch === "\n" || ch === "\r");
        while (j < src.length && isWS(src[j])) { if (src[j] === "\n" || src[j] === "\r") nl = true; j++; }
        if (nl) toks.push({ t: "NEWLINE", s: src.slice(i, j), pos: i });
        else if (keepWS) toks.push({ t: "WS", s: src.slice(i, j), pos: i });
        i = j; continue;
      }
      if (isLetter(ch)) {
        const m = src.slice(i).match(IDENT_RE);
        toks.push({ t: "IDENT_ASCII", s: m[0], pos: i }); i += m[0].length; continue;
      }
      // Strict BNF numeric: digits (. digits)? ((e|E)(+|-)? digits)? — "3." and
      // ".5" do NOT lex as one literal ("." falls through to DELIM -> parse rejects).
      if (isDigit(ch)) {
        const m = src.slice(i).match(NUM_RE);
        toks.push({ t: "NUM_LIT", s: m[0], pos: i }); i += m[0].length; continue;
      }
      const two = src.slice(i, i + 2);
      if (TWO_CHAR_OPS.indexOf(two) >= 0) { toks.push({ t: "OP_ASCII", s: two, pos: i }); i += 2; continue; }
      if (OP1.has(ch)) { toks.push({ t: "OP_ASCII", s: ch, pos: i }); i++; continue; }
      const cp = src.codePointAt(i);
      if (cp > 127) {
        const uni = String.fromCodePoint(cp);
        toks.push({ t: "SYM_UNI", s: uni, pos: i }); i += uni.length; continue;
      }
      if (DELIM1.has(ch)) { toks.push({ t: "DELIM", s: ch, pos: i }); i++; continue; }
      toks.push({ t: "DELIM", s: ch, pos: i }); i++; // total fallback (OTHER class)
    }
    return toks;
  }

  // classOf: lexer token -> grammar terminal.
  function classOf(tk) {
    if (tk.t === "SYM_UNI") return "SYM_UNI";
    if (tk.t === "IDENT_ASCII") return "IDENT_ASCII";
    if (tk.t === "NUM_LIT") return "NUM_LIT";
    if (tk.t === "NEWLINE") return "NEWLINE";
    if (tk.t === "WS") return "WS";
    if (tk.t === "OP_ASCII") {
      if (["+", "-", "*", "/", "**"].indexOf(tk.s) >= 0) return "OP_ARITH";
      if (["==", "!=", "<=", ">=", "<", ">"].indexOf(tk.s) >= 0) return "OP_REL";
      if (tk.s === "=") return "OP_ASSIGN";
      return "OTHER";
    }
    if (tk.t === "DELIM") {
      if (tk.s === "(") return "LPAREN";
      if (tk.s === ")") return "RPAREN";
      if (tk.s === "[") return "LBRACK";
      if (tk.s === "]") return "RBRACK";
      if (tk.s === ",") return "COMMA";
      if (tk.s === ":") return "COLON";
      if (tk.s === ";") return "SEMI";
      return "OTHER";
    }
    return "OTHER";
  }

  // ---- 2. @TOKEN_DEF records ----------------------------------------------
  // Same flat record as session-37, extended: IN_TYPES/OUT_TYPE elements may
  // carry convention/scale qualifiers ("VECTOR@UNIT_1", "VECTOR@UNIT_1/NORM_L2").
  const DEF_KEYS = ["TOKEN_ID", "GLYPH", "ASCII_NAME", "KIND", "ARITY_IN",
    "ARITY_OUT", "IN_TYPES", "OUT_TYPE", "MEANING_EQ", "COMB_RULES"];
  const KINDS = { STATE_SYM: 1, STATE: 1, SCALAR_PARAM: 1, UNARY_OP: 1,
    BINARY_OP: 1, NARY_OP: 1, COMPOSITOR: 1 };
  const DOMAINS = { SCALAR: 1, VECTOR: 1, MATRIX: 1, TENSOR: 1, ROTOR: 1, GRAPH: 1,
    DIST: 1, BOOL: 1, LEDGER: 1, FN: 1, ANY: 1, TUPLE: 1, UNKNOWN: 1, RHS: 1, CONVTAG: 1 };
  const CONVS = ["UNIT_1", "INV_2PI", "SCALE_1", "NORM_L2", "ANY"];

  function normKind(k) { return k === "STATE" ? "STATE_SYM" : k; }

  // "VECTOR@UNIT_1/NORM_L2" -> {domain, conv, scale}; bare "VECTOR" -> ANY/ANY.
  function parseTypeElem(s) {
    s = (s || "").trim();
    let domain = s, conv = "ANY", scale = "ANY";
    const at = s.indexOf("@");
    if (at >= 0) {
      domain = s.slice(0, at).trim();
      const rest = s.slice(at + 1);
      const sl = rest.indexOf("/");
      if (sl >= 0) { conv = rest.slice(0, sl).trim() || "ANY"; scale = rest.slice(sl + 1).trim() || "ANY"; }
      else conv = rest.trim() || "ANY";
    }
    return { domain, conv, scale };
  }

  function parseAlts(s) {
    s = (s || "").trim();
    if (!s) return [];
    return s.split(";").map((a) => a.split(",").map((x) => parseTypeElem(x)).filter((x) => x.domain.length));
  }

  // parseTokenDefs(text) -> {defs, errors}. Never throws.
  function parseTokenDefs(text) {
    const defs = [], errors = [];
    const lines = String(text).split("\n");
    let cur = null, lineNo = 0;
    const pushErr = (m) => errors.push("line " + lineNo + ": " + m);
    for (const raw of lines) {
      lineNo++;
      const ln = raw.trim();
      if (!ln || ln[0] === "#") continue;
      if (ln === "@TOKEN_DEF") {
        if (cur) pushErr("nested @TOKEN_DEF (previous block unclosed)");
        cur = {}; continue;
      }
      if (ln === "@END_TOKEN_DEF") {
        if (!cur) { pushErr("stray @END_TOKEN_DEF"); continue; }
        const missing = DEF_KEYS.filter((k) => !(k in cur));
        if (missing.length) { pushErr("missing keys: " + missing.join(",")); cur = null; continue; }
        const ai = parseInt(cur.ARITY_IN, 10), ao = parseInt(cur.ARITY_OUT, 10);
        if (!Number.isInteger(ai) || ai < 0) { pushErr("bad ARITY_IN " + cur.ARITY_IN); cur = null; continue; }
        const kind = normKind(cur.KIND.trim());
        if (!KINDS[kind]) { pushErr("bad KIND " + cur.KIND); cur = null; continue; }
        if (!Number.isInteger(ao) || ao < 1) { pushErr("bad ARITY_OUT " + cur.ARITY_OUT); cur = null; continue; }
        const inAlts = parseAlts(cur.IN_TYPES), outRaw = (cur.OUT_TYPE || "").trim();
        const outAlts = outRaw ? outRaw.split(";").map((x) => parseTypeElem(x)) : [];
        for (const alt of inAlts) for (const t of alt) if (!DOMAINS[t.domain]) pushErr("bad IN domain " + t.domain + " (kept, checked at combine)");
        for (const t of outAlts) if (!DOMAINS[t.domain]) pushErr("bad OUT domain " + t.domain + " (kept, checked at combine)");
        if (inAlts.length && inAlts.some((a) => a.length !== ai)) pushErr("ARITY_IN " + ai + " vs IN_TYPES shape (kept, checked at combine)");
        defs.push({ TOKEN_ID: cur.TOKEN_ID.trim(), GLYPH: cur.GLYPH,
          ASCII_NAME: cur.ASCII_NAME.trim(), KIND: kind,
          ARITY_IN: ai, ARITY_OUT: ao, IN_ALTS: inAlts,
          OUT_ALTS: outAlts.length ? outAlts : [{ domain: "", conv: "ANY", scale: "ANY" }],
          IN_TYPES_RAW: cur.IN_TYPES.trim(), OUT_TYPE_RAW: cur.OUT_TYPE.trim(),
          MEANING_EQ: cur.MEANING_EQ, COMB_RULES: cur.COMB_RULES.trim(),
          COMB_LIST: cur.COMB_RULES.split(/[,;]/).map((x) => x.trim()).filter((x) => x.length) });
        cur = null; continue;
      }
      if (!cur) { pushErr("content outside @TOKEN_DEF..@END_TOKEN_DEF: " + ln.slice(0, 40)); continue; }
      const ci = raw.indexOf(":");
      if (ci < 0) { pushErr("no KEY: value in: " + ln.slice(0, 40)); continue; }
      const k = raw.slice(0, ci).trim(), v = raw.slice(ci + 1).trim();
      if (DEF_KEYS.indexOf(k) < 0) { pushErr("unknown key " + k + " (kept as raw)"); cur[k] = v; continue; }
      cur[k] = v;
    }
    if (cur) errors.push("eof: unclosed @TOKEN_DEF");
    return { defs, errors };
  }

  function serializeTokenDefs(defs) {
    return defs.map((d) => ["@TOKEN_DEF",
      "TOKEN_ID:     " + d.TOKEN_ID, "GLYPH:          " + d.GLYPH,
      "ASCII_NAME:   " + d.ASCII_NAME, "KIND:           " + d.KIND,
      "ARITY_IN:     " + d.ARITY_IN, "ARITY_OUT:    " + d.ARITY_OUT,
      "IN_TYPES:     " + d.IN_TYPES_RAW, "OUT_TYPE:     " + d.OUT_TYPE_RAW,
      "MEANING_EQ:   " + d.MEANING_EQ, "COMB_RULES:   " + d.COMB_RULES,
      "@END_TOKEN_DEF"].join("\n")).join("\n\n");
  }

  const DEFAULT_DEFS_TEXT = [
    "@TOKEN_DEF", "TOKEN_ID:     TOK-UNI-0001", "GLYPH:          ∆", "ASCII_NAME:   delta_step",
    "KIND:           BINARY_OP", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     VECTOR,VECTOR;SCALAR,SCALAR", "OUT_TYPE:     VECTOR;SCALAR",
    "MEANING_EQ:   delta(x_prev, x_curr) = x_curr - x_prev", "COMB_RULES:   elementwise_same_type", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-UNI-0002", "GLYPH:          ⊕", "ASCII_NAME:   convex_fuse",
    "KIND:           NARY_OP", "ARITY_IN:     3", "ARITY_OUT:    1",
    "IN_TYPES:     VECTOR,VECTOR,SCALAR;SCALAR,SCALAR,SCALAR;MATRIX,MATRIX,SCALAR",
    "OUT_TYPE:     VECTOR;SCALAR;MATRIX",
    "MEANING_EQ:   fuse(a, b, alpha) = (1.0 - alpha) * a + alpha * b", "COMB_RULES:   preserve_sum_1", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-UNI-0003", "GLYPH:          ∘", "ASCII_NAME:   compose",
    "KIND:           COMPOSITOR", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     FN,FN", "OUT_TYPE:     FN",
    "MEANING_EQ:   (f ∘ g)(x) = f(g(x))", "COMB_RULES:   out_type(g) == in_type(f)", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-UNI-0004", "GLYPH:          ⊗", "ASCII_NAME:   tprod",
    "KIND:           BINARY_OP", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     VECTOR,VECTOR;SCALAR,SCALAR;SCALAR,VECTOR;VECTOR,SCALAR", "OUT_TYPE:     MATRIX;SCALAR;VECTOR;VECTOR",
    "MEANING_EQ:   tprod(a, b) = outer(a, b)", "COMB_RULES:   dim_product", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-MERGE", "GLYPH:          merge", "ASCII_NAME:   merge",
    "KIND:           NARY_OP", "ARITY_IN:     5", "ARITY_OUT:    1",
    "IN_TYPES:     ANY,ANY,SCALAR,SCALAR,ANY", "OUT_TYPE:     ANY",
    "MEANING_EQ:   merge(b_A, b_B, k_A, k_B, target) = rescaled fusion at target_conv", "COMB_RULES:   target_conv_lock", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-UNI-0010", "GLYPH:          ∇", "ASCII_NAME:   nabla",
    "KIND:           UNARY_OP", "ARITY_IN:     1", "ARITY_OUT:    1",
    "IN_TYPES:     VECTOR", "OUT_TYPE:     VECTOR",
    "MEANING_EQ:   nabla(f) = gradient vector of f", "COMB_RULES:   none", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-UNI-0011", "GLYPH:          ∂", "ASCII_NAME:   partial",
    "KIND:           UNARY_OP", "ARITY_IN:     1", "ARITY_OUT:    1",
    "IN_TYPES:     SCALAR", "OUT_TYPE:     SCALAR",
    "MEANING_EQ:   partial(f, x) restricted: unary d(f)/d(x) along bound var", "COMB_RULES:   none", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-UNI-0012", "GLYPH:          Σ", "ASCII_NAME:   sum_reduce",
    "KIND:           UNARY_OP", "ARITY_IN:     1", "ARITY_OUT:    1",
    "IN_TYPES:     VECTOR", "OUT_TYPE:     SCALAR",
    "MEANING_EQ:   sum(x) = x_1 + ... + x_n", "COMB_RULES:   reduce_seq_to_scalar", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-UNI-0020", "GLYPH:          Φ", "ASCII_NAME:   Phi_state",
    "KIND:           STATE_SYM", "ARITY_IN:     0", "ARITY_OUT:    1",
    "IN_TYPES:     ", "OUT_TYPE:     VECTOR",
    "MEANING_EQ:   Phi = state atom (identity)", "COMB_RULES:   none", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-UNI-0021", "GLYPH:          Ψ", "ASCII_NAME:   Psi_state",
    "KIND:           STATE_SYM", "ARITY_IN:     0", "ARITY_OUT:    1",
    "IN_TYPES:     ", "OUT_TYPE:     DIST",
    "MEANING_EQ:   Psi = distribution state atom (identity)", "COMB_RULES:   none", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-UNI-0022", "GLYPH:          Ω", "ASCII_NAME:   Omega_state",
    "KIND:           STATE_SYM", "ARITY_IN:     0", "ARITY_OUT:    1",
    "IN_TYPES:     ", "OUT_TYPE:     LEDGER",
    "MEANING_EQ:   Omega = ledger state atom (identity)", "COMB_RULES:   none", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-UNI-0023", "GLYPH:          ⊥", "ASCII_NAME:   bottom",
    "KIND:           STATE_SYM", "ARITY_IN:     0", "ARITY_OUT:    1",
    "IN_TYPES:     ", "OUT_TYPE:     SCALAR",
    "MEANING_EQ:   bottom = 0 (falsum)", "COMB_RULES:   none", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-UNI-0024", "GLYPH:          ⊤", "ASCII_NAME:   top",
    "KIND:           STATE_SYM", "ARITY_IN:     0", "ARITY_OUT:    1",
    "IN_TYPES:     ", "OUT_TYPE:     SCALAR",
    "MEANING_EQ:   top = 1 (verum)", "COMB_RULES:   none", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-ADD", "GLYPH:          +", "ASCII_NAME:   add",
    "KIND:           BINARY_OP", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     SCALAR,SCALAR;VECTOR,VECTOR;MATRIX,MATRIX;TENSOR,TENSOR;GRAPH,GRAPH;DIST,DIST", "OUT_TYPE:     SCALAR;VECTOR;MATRIX;TENSOR;GRAPH;DIST",
    "MEANING_EQ:   add(a, b) = a + b", "COMB_RULES:   elementwise_same_type", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-SUB", "GLYPH:          -", "ASCII_NAME:   sub",
    "KIND:           BINARY_OP", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     SCALAR,SCALAR;VECTOR,VECTOR;MATRIX,MATRIX;TENSOR,TENSOR;GRAPH,GRAPH;DIST,DIST", "OUT_TYPE:     SCALAR;VECTOR;MATRIX;TENSOR;GRAPH;DIST",
    "MEANING_EQ:   sub(a, b) = a - b", "COMB_RULES:   elementwise_same_type", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-MUL", "GLYPH:          *", "ASCII_NAME:   mul",
    "KIND:           BINARY_OP", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     SCALAR,SCALAR;SCALAR,VECTOR;VECTOR,SCALAR;VECTOR,VECTOR;SCALAR,MATRIX;MATRIX,SCALAR", "OUT_TYPE:     SCALAR;VECTOR;VECTOR;VECTOR;MATRIX;MATRIX",
    "MEANING_EQ:   mul(a, b) = a * b (scalar broadcast or elementwise)", "COMB_RULES:   scalar_broadcast", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-DIV", "GLYPH:          /", "ASCII_NAME:   div",
    "KIND:           BINARY_OP", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     SCALAR,SCALAR;VECTOR,SCALAR;MATRIX,SCALAR;TENSOR,SCALAR;VECTOR,VECTOR;MATRIX,MATRIX;TENSOR,TENSOR", "OUT_TYPE:     SCALAR;VECTOR;MATRIX;TENSOR;VECTOR;MATRIX;TENSOR",
    "MEANING_EQ:   div(a, b) = a / b; scalar-by-scalar, tensor-by-scalar, or same-domain Hadamard; scalar-by-tensor quarantined (ERR_AMBIGUOUS_TENSOR_DIV); non-zero denominator guard", "COMB_RULES:   nonzero_denominator", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-DIVPW", "GLYPH:          div_pw", "ASCII_NAME:   div_pw",
    "KIND:           BINARY_OP", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     SCALAR,VECTOR;SCALAR,MATRIX;SCALAR,TENSOR;VECTOR,VECTOR;MATRIX,MATRIX;TENSOR,TENSOR", "OUT_TYPE:     VECTOR;MATRIX;TENSOR;VECTOR;MATRIX;TENSOR",
    "MEANING_EQ:   div_pw(c, T) = c /_pw T elementwise (same shape); div_pw(A, B) same domain+shape; T/B non_zero KNOWN_NONZERO or floor else ERR_ZERO_DIV_RISK; shape mismatch ERR_SHAPE_MISMATCH (aliases: T_pw_div)", "COMB_RULES:   nonzero_or_floor;same_shape", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-INVEC", "GLYPH:          inv_vec", "ASCII_NAME:   inv_vec",
    "KIND:           UNARY_OP", "ARITY_IN:     1", "ARITY_OUT:    1",
    "IN_TYPES:     VECTOR", "OUT_TYPE:     VECTOR",
    "MEANING_EQ:   inv_vec(v) = v / dot(v, v); requires non_zero KNOWN_NONZERO else ERR_NULL_VECTOR_INV", "COMB_RULES:   nonnull_vector", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-SINVEC", "GLYPH:          scale_inv_vec", "ASCII_NAME:   scale_inv_vec",
    "KIND:           BINARY_OP", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     SCALAR,VECTOR", "OUT_TYPE:     VECTOR",
    "MEANING_EQ:   scale_inv_vec(c, v) = c * inv_vec(v); requires non_zero KNOWN_NONZERO else ERR_NULL_VECTOR_INV (aliases: v_scale_inv)", "COMB_RULES:   nonnull_vector", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-INMAT", "GLYPH:          inv_mat", "ASCII_NAME:   inv_mat",
    "KIND:           UNARY_OP", "ARITY_IN:     1", "ARITY_OUT:    1",
    "IN_TYPES:     MATRIX", "OUT_TYPE:     MATRIX",
    "MEANING_EQ:   inv_mat(M): square (n, n) else ERR_NON_SQUARE_INV; invertible KNOWN_INV else ERR_SINGULAR_OR_UNVERIFIED_INV", "COMB_RULES:   square;known_inv", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-SINMAT", "GLYPH:          scale_inv_mat", "ASCII_NAME:   scale_inv_mat",
    "KIND:           BINARY_OP", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     SCALAR,MATRIX", "OUT_TYPE:     MATRIX",
    "MEANING_EQ:   scale_inv_mat(c, M) = c * inv_mat(M); square + KNOWN_INV (aliases: M_scale_inv)", "COMB_RULES:   square;known_inv", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-ROTF", "GLYPH:          rot_fwd", "ASCII_NAME:   rot_fwd",
    "KIND:           BINARY_OP", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     ROTOR,VECTOR;ROTOR,MATRIX;ROTOR,ROTOR", "OUT_TYPE:     VECTOR;MATRIX;ROTOR",
    "MEANING_EQ:   rot_fwd(R, x) = R * x * rev(R) (two-sided sandwich); R must be ROTOR else ERR_NOT_A_ROTOR; conv must match (aliases: rotor_fwd)", "COMB_RULES:   sandwich", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-ROTI", "GLYPH:          rot_inv", "ASCII_NAME:   rot_inv",
    "KIND:           BINARY_OP", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     ROTOR,VECTOR;ROTOR,MATRIX;ROTOR,ROTOR", "OUT_TYPE:     VECTOR;MATRIX;ROTOR",
    "MEANING_EQ:   rot_inv(R, x) = rev(R) * x * R (inverse rotation; undoing is rev, never c/R) (aliases: rotor_inv)", "COMB_RULES:   sandwich", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-POW", "GLYPH:          **", "ASCII_NAME:   pow",
    "KIND:           BINARY_OP", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     SCALAR,SCALAR;VECTOR,SCALAR;MATRIX,SCALAR", "OUT_TYPE:     SCALAR;VECTOR;MATRIX",
    "MEANING_EQ:   pow(base, exp) = base ** exp (scalar exponent)", "COMB_RULES:   none", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-ASSIGN", "GLYPH:          =", "ASCII_NAME:   assign",
    "KIND:           COMPOSITOR", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     ANY,ANY", "OUT_TYPE:     RHS",
    "MEANING_EQ:   assign(target, expr) = bind target to expr value", "COMB_RULES:   target_must_be_var", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-EQ", "GLYPH:          ==", "ASCII_NAME:   eq",
    "KIND:           BINARY_OP", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     SCALAR,SCALAR", "OUT_TYPE:     SCALAR",
    "MEANING_EQ:   eq(a, b) = (a == b) ? 1 : 0", "COMB_RULES:   none", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-NEQ", "GLYPH:          !=", "ASCII_NAME:   neq",
    "KIND:           BINARY_OP", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     SCALAR,SCALAR", "OUT_TYPE:     SCALAR",
    "MEANING_EQ:   neq(a, b) = (a != b) ? 1 : 0", "COMB_RULES:   none", "@END_TOKEN_DEF",
    "", "@TOKEN_DEF", "TOKEN_ID:     TOK-ASCII-CMP", "GLYPH:          cmp", "ASCII_NAME:   cmp",
    "KIND:           BINARY_OP", "ARITY_IN:     2", "ARITY_OUT:    1",
    "IN_TYPES:     SCALAR,SCALAR", "OUT_TYPE:     SCALAR",
    "MEANING_EQ:   cmp(a, b) in {<,<=,>,>=} mapped to 0/1", "COMB_RULES:   none", "@END_TOKEN_DEF",
  ].join("\n");

  function makeSymTable(defs) {
    const byGlyph = new Map(), byAlias = new Map(), byId = new Map();
    for (const d of defs) {
      if (d.GLYPH && !(d.GLYPH === "merge" || d.GLYPH === "cmp")) {
        if (!byGlyph.has(d.GLYPH)) byGlyph.set(d.GLYPH, d);
      }
      byAlias.set(d.ASCII_NAME, d);
      byAlias.set(d.ASCII_NAME.toLowerCase(), d);
      byId.set(d.TOKEN_ID, d);
    }
    const extra = [["delta", "delta_step"], ["fuse", "convex_fuse"], ["compose", "compose"],
      ["tprod", "tprod"], ["add", "add"], ["merge", "merge"]];
    for (const [a, full] of extra) if (byAlias.has(full) && !byAlias.has(a)) byAlias.set(a, byAlias.get(full));
    // Session-40 spellings are deprecated aliases of the canonical session-41
    // operators (one semantic core; old spellings lower canonically).
    const canon = [["T_pw_div", "div_pw"], ["M_scale_inv", "scale_inv_mat"],
      ["v_scale_inv", "scale_inv_vec"], ["rotor_fwd", "rot_fwd"], ["rotor_inv", "rot_inv"]];
    for (const [a, full] of canon) {
      if (byAlias.has(full)) {
        if (!byAlias.has(a)) byAlias.set(a, byAlias.get(full));
        const lo = a.toLowerCase();
        if (!byAlias.has(lo)) byAlias.set(lo, byAlias.get(full));
      }
    }
    const cmp = byId.get("TOK-ASCII-CMP");
    if (cmp) for (const o of ["<", ">", "<=", ">="]) if (!byGlyph.has(o)) byGlyph.set(o, cmp);
    const eq = byId.get("TOK-ASCII-EQ");
    if (eq && !byGlyph.has("==")) byGlyph.set("==", eq);
    const neq = byId.get("TOK-ASCII-NEQ");
    if (neq && !byGlyph.has("!=")) byGlyph.set("!=", neq);
    return { defs, byGlyph, byAlias, byId };
  }

  // ---- 3. Extended TYPE_REC + Bind -------------------------------------------
  // TYPE_REC(e) = {domain, shape, conv, scale, invertible, non_zero, rotor_unit, fn}
  //   domain: SCALAR|VECTOR|MATRIX|TENSOR|ROTOR|GRAPH|DIST|BOOL (+LEDGER ext)
  //   shape: null (unknown) or array of dims (numbers or symbolic names);
  //     SCALAR is always []. Unknown is a wildcard (passes shape gates).
  //   invertible: KNOWN_INV | KNOWN_SINGULAR | UNKNOWN
  //   non_zero: KNOWN_NONZERO | MAY_BE_ZERO | UNKNOWN
  //   rotor_unit: UNIT_NORM | UNNORMALIZED | NA
  //   fn: null for values; {in, out} for unary-function values.
  // String spec language (varTypes values), all parts optional after DOMAIN:
  //   "VECTOR" | "VECTOR(3)" | "MATRIX(2,2)@UNIT_1" | "VECTOR(3)@C/S!inv?nz"
  //   | "ROTOR|unit" | "A->B" | {domain, shape, conv, scale, invertible, non_zero, rotor_unit}
  // Unrecognized suffixes are ignored deterministically (never throw).
  function mkV(domain, conv, scale, shape, invertible, non_zero, rotor_unit) {
    return { domain, conv: conv || "ANY", scale: scale || "ANY",
      shape: shape === undefined ? null : shape,
      invertible: invertible || "UNKNOWN", non_zero: non_zero || "UNKNOWN",
      rotor_unit: rotor_unit || "NA", fn: null };
  }
  function mkFN(inR, outR, conv) {
    return { domain: "FN", conv: conv || "ANY", scale: "ANY", fn: { in: inR, out: outR } };
  }
  function fmtV(r) {
    let s = r.domain;
    if (r.shape && r.shape.length && r.domain !== "SCALAR") s += "(" + r.shape.join(",") + ")";
    if (r.conv && r.conv !== "ANY") s += "@" + r.conv;
    if (r.scale && r.scale !== "ANY") s += "/" + r.scale;
    if (r.invertible === "KNOWN_INV") s += "!inv";
    else if (r.invertible === "KNOWN_SINGULAR") s += "!sing";
    if (r.non_zero === "KNOWN_NONZERO") s += "?nz";
    else if (r.non_zero === "MAY_BE_ZERO") s += "?zero";
    if (r.rotor_unit === "UNIT_NORM") s += "|unit";
    else if (r.rotor_unit === "UNNORMALIZED") s += "|un";
    return s;
  }
  function fmtT(rec) {
    if (!rec) return "?";
    if (rec.domain === "FN" && rec.fn) return fmtV(rec.fn.in) + "->" + fmtV(rec.fn.out);
    return fmtV(rec);
  }
  function parseValueSpec(s) {
    s = String(s).trim();
    let rotor_unit = "NA", non_zero = "UNKNOWN", invertible = "UNKNOWN", m;
    if ((m = s.match(/\|(unit|un|na)$/))) { rotor_unit = m[1] === "unit" ? "UNIT_NORM" : m[1] === "un" ? "UNNORMALIZED" : "NA"; s = s.slice(0, -m[0].length); }
    if ((m = s.match(/\?(nz|zero|unk)$/))) { non_zero = m[1] === "nz" ? "KNOWN_NONZERO" : m[1] === "zero" ? "MAY_BE_ZERO" : "UNKNOWN"; s = s.slice(0, -m[0].length); }
    if ((m = s.match(/!(inv|sing|unk)$/))) { invertible = m[1] === "inv" ? "KNOWN_INV" : m[1] === "sing" ? "KNOWN_SINGULAR" : "UNKNOWN"; s = s.slice(0, -m[0].length); }
    let domain = s, shape = null, conv = "ANY", scale = "ANY";
    const sm = s.match(/^([A-Za-z_]+)\(([^)]*)\)(.*)$/);
    let rest = "";
    if (sm) {
      domain = sm[1]; rest = sm[3];
      const inner = sm[2].trim();
      shape = inner === "" ? [] : inner.split(",").map((x) => x.trim()).filter((x) => x.length).map((x) => (/^\d+$/.test(x) ? parseInt(x, 10) : x));
    } else {
      const dm = s.match(/^([A-Za-z_]+)(.*)$/);
      if (dm) { domain = dm[1]; rest = dm[2]; }
    }
    if (rest) {
      const cm = rest.match(/^@([^\/]+)(\/(.*))?$/);
      if (cm) { conv = (cm[1] || "").trim() || "ANY"; if (cm[3] !== undefined) scale = (cm[3] || "").trim() || "ANY"; }
    }
    if (domain === "SCALAR") shape = [];
    return { domain, shape, conv, scale, invertible, non_zero, rotor_unit };
  }
  function parseTypeSpec(v) {
    if (v && typeof v === "object") {
      if (v.fn) return v;
      return mkV(v.domain || "UNKNOWN", v.conv, v.scale, v.shape, v.invertible, v.non_zero, v.rotor_unit);
    }
    const s = String(v);
    const ar = s.match(/^\s*(.+?)\s*->\s*(.+?)\s*$/);
    if (ar) return mkFN(parseValueSpec(ar[1]), parseValueSpec(ar[2]), "ANY");
    const e = parseValueSpec(s);
    return mkV(e.domain, e.conv, e.scale, e.shape, e.invertible, e.non_zero, e.rotor_unit);
  }
  function shapeEqual(a, b) {
    return Array.isArray(a) && Array.isArray(b) && a.length === b.length && a.every((d, i) => d === b[i]);
  }
  function isSquareShape(sh) {
    return Array.isArray(sh) && sh.length === 2 && sh[0] === sh[1];
  }
  // Coarse scale combinators for the extended record (opaque audit tags; exact
  // unit algebra is runtime). Deterministic: same inputs -> same tag.
  function scaleRatio(sa, sb) {
    if (sb === "ANY") return sa;
    if (sa === "ANY") return "ANY";
    if (sa === sb) return sa;
    return sa + "/" + sb;
  }
  function scaleProdInv(sc, sv) {
    if (sc === "ANY") return sv;
    if (sv === "ANY") return sc;
    if (sc === sv) return sc;
    return sc + "*" + sv + "^-1";
  }
  function invScale(s) {
    return (!s || s === "ANY") ? "ANY" : "1/" + s;
  }
  function nzAnd(a, b) {
    if (a === "KNOWN_NONZERO" && b === "KNOWN_NONZERO") return "KNOWN_NONZERO";
    if (a === "MAY_BE_ZERO" || b === "MAY_BE_ZERO") return "MAY_BE_ZERO";
    return "UNKNOWN";
  }

  function compatible_domain(A, B) {
    if (A === "ANY") return B;
    if (B === "ANY") return A;
    if (A === B && ["SCALAR", "VECTOR", "MATRIX", "TENSOR", "GRAPH", "DIST", "LEDGER"].indexOf(A) >= 0) return A;
    return null;
  }
  function compatible_tag(a, b) {
    if (a === "ANY") return b;
    if (b === "ANY") return a;
    return a === b ? a : null;
  }
  function foldTags(list) {
    let acc = "ANY";
    for (const t of list) {
      const m = compatible_tag(acc, t || "ANY");
      if (m === null) return null;
      acc = m;
    }
    return acc;
  }

  // bind(tokens, {syms, varTypes}) — attaches @TOKEN_DEF records. Reserved
  // convention tags (UNIT_1/INV_2PI/SCALE_1/NORM_L2/ANY) bind as CONVTAG, usable
  // only as the merge target position. NUM_LIT -> SCALAR/ANY/ANY.
  function bind(tokens, opts) {
    opts = opts || {};
    const syms = opts.syms;
    const varTypes = opts.varTypes || {};
    const byGlyph = syms ? syms.byGlyph : new Map();
    const byAlias = syms ? syms.byAlias : new Map();
    return tokens.map((tk) => {
      if (tk.t === "NUM_LIT") return Object.assign({}, tk, { role: "LITERAL", dtype: mkV("SCALAR"), bound: true, def: null, meaning: null, cls: "NUM_LIT" });
      if (tk.t === "NEWLINE") return Object.assign({}, tk, { role: "NEWLINE", dtype: null, bound: true, def: null, meaning: null, cls: "NEWLINE" });
      if (tk.t === "OP_ASCII" || tk.t === "DELIM" || tk.t === "WS") {
        const d = tk.t === "OP_ASCII" ? (byGlyph.get(tk.s) || null) : null;
        return Object.assign({}, tk, { role: d ? d.KIND : tk.t, dtype: null, bound: true, def: d, meaning: d ? d.MEANING_EQ : null, cls: classOf(tk) });
      }
      if (tk.t === "SYM_UNI") {
        const d = byGlyph.get(tk.s) || null;
        if (!d) return Object.assign({}, tk, { role: "UNBOUND_SYM", dtype: null, bound: false, def: null, meaning: null, cls: "SYM_UNI" });
        let dtype = null;
        if (d.KIND === "STATE_SYM" || d.KIND === "SCALAR_PARAM") {
          const o = d.OUT_ALTS[0] || { domain: "UNKNOWN", conv: "ANY", scale: "ANY" };
          dtype = mkV(o.domain, o.conv, o.scale);
        }
        return Object.assign({}, tk, { role: d.KIND, dtype, bound: true, def: d, meaning: d.MEANING_EQ, cls: "SYM_UNI" });
      }
      if (tk.t === "IDENT_ASCII") {
        if (CONVS.indexOf(tk.s) >= 0)
          return Object.assign({}, tk, { role: "CONVTAG", dtype: mkV("CONVTAG"), bound: true, def: null, meaning: null, cls: "IDENT_ASCII" });
        if (byAlias.has(tk.s) || byAlias.has(tk.s.toLowerCase())) {
          const d = byAlias.get(tk.s) || byAlias.get(tk.s.toLowerCase());
          let dtype = null;
          if (d.KIND === "STATE_SYM" || d.KIND === "SCALAR_PARAM") {
            const o = d.OUT_ALTS[0] || { domain: "UNKNOWN", conv: "ANY", scale: "ANY" };
            dtype = mkV(o.domain, o.conv, o.scale);
          }
          return Object.assign({}, tk, { role: d.KIND, dtype, bound: true, def: d, meaning: d.MEANING_EQ, cls: "IDENT_ASCII", aliasOf: d.GLYPH });
        }
        if (Object.prototype.hasOwnProperty.call(varTypes, tk.s))
          return Object.assign({}, tk, { role: "VAR", dtype: parseTypeSpec(varTypes[tk.s]), bound: true, def: null, meaning: null, cls: "IDENT_ASCII" });
        return Object.assign({}, tk, { role: "UNBOUND_VAR", dtype: null, bound: false, def: null, meaning: null, cls: "IDENT_ASCII" });
      }
      return Object.assign({}, tk, { role: tk.t, dtype: null, bound: true, def: null, meaning: null, cls: classOf(tk) });
    });
  }

  // ---- 4. Combine: BNF parser + T-1..T-5 ------------------------------------
  // <program> ::= ( <stmt> (SEMI|NEWLINE)+ )* <stmt>?
  // <stmt> ::= bind | ASSERT(rel) | expr. Env threads through statements (T-ASSIGN).
  // First error halts the program (deterministic reject); codes: ERR_UNBOUND_SYMBOL,
  // ERR_ARITY_MISMATCH, ERR_DOMAIN_MISMATCH, ERR_CONV_CONFLICT, ERR_ASSERT_FAILED,
  // plus ERR_SYNTAX for BNF violations (comparisons outside ASSERT, stray tokens,
  // empty groups, `@`/`.`/uppercase misuse, `a**b**c` double power, etc).
  function parseProgram(boundToks, opts) {
    opts = opts || {};
    const syms = opts.syms;
    const byAlias = syms ? syms.byAlias : new Map();
    const sig = boundToks.filter((t) => t.t !== "WS");
    const env = new Map(); // name -> TYPE_REC (threaded by T-ASSIGN)
    for (const k of Object.keys(opts.varTypes || {})) env.set(k, parseTypeSpec(opts.varTypes[k]));
    const trace = [];
    // Sidelined shape conflicts (ruling h): every known-but-differing shape
    // pair that degrades to unknown appends one note here. VALID/INVALID is
    // unaffected; the notes wait for a later analysis pass.
    const shapeNotes = [];
    function noteShapeConflict(rule, op, A, B, pos) {
      shapeNotes.push({ rule, op,
        left: fmtT(A), right: fmtT(B),
        leftShape: A && A.shape ? A.shape.slice() : A ? A.shape : null,
        rightShape: B && B.shape ? B.shape.slice() : B ? B.shape : null,
        pos: (pos === undefined ? -1 : pos) });
    }
    let p = 0;
    const peek = (k) => sig[p + (k || 0)] || null;
    const next = () => sig[p++] || null;
    const at = (cls, s) => { const t = peek(); return !!t && t.cls === cls && (s === undefined || t.s === s); };
    function fail(code, msg, pos) { throw { code, msg, pos: (pos === undefined ? -1 : pos) }; }
    function emit(node) {
      const e = { rule: node.rule, op: node.op, dtype: fmtT(node.dtype) };
      if (node.scaleKind) e.scaleKind = node.scaleKind;
      trace.push(e); return node;
    }
    function isValueRec(r) {
      return r && ["SCALAR", "VECTOR", "MATRIX", "TENSOR", "GRAPH", "DIST", "LEDGER"].indexOf(r.domain) >= 0;
    }

    // T-CALL core: arity + per-arg domain/conv against first matching overload.
    function checkCall(def, argNodes, tok) {
      if (argNodes.length !== def.ARITY_IN)
        fail("ERR_ARITY_MISMATCH", def.ASCII_NAME + " wants " + def.ARITY_IN + " args, got " + argNodes.length, tok.pos);
      for (let k = 0; k < def.IN_ALTS.length; k++) {
        const alt = def.IN_ALTS[k];
        if (alt.length !== argNodes.length) continue;
        let domOk = true;
        for (let i = 0; i < alt.length; i++) {
          const exp = alt[i].domain, act = argNodes[i].dtype ? argNodes[i].dtype.domain : "UNKNOWN";
          if (exp === "ANY") continue;
          if (exp === "FN") { if (act !== "FN") { domOk = false; break; } continue; }
          if (act !== exp) { domOk = false; break; }
        }
        if (!domOk) continue;
        const reqConv = alt.map((e) => e.conv || "ANY");
        const gotConv = argNodes.map((a) => (a.dtype ? a.dtype.conv : "ANY") || "ANY");
        const cOut = foldTags(reqConv.concat(gotConv));
        if (cOut === null)
          fail("ERR_CONV_CONFLICT", def.ASCII_NAME + " conv conflict (needs " + reqConv.join(",") + ", got " + gotConv.join(",") + ")", tok.pos);
        const reqScale = alt.map((e) => e.scale || "ANY");
        const gotScale = argNodes.map((a) => (a.dtype ? a.dtype.scale : "ANY") || "ANY");
        const sOut = foldTags(reqScale.concat(gotScale));
        if (sOut === null)
          fail("ERR_CONV_CONFLICT", def.ASCII_NAME + " scale conflict", tok.pos);
        const o = def.OUT_ALTS[Math.min(k, def.OUT_ALTS.length - 1)];
        // Shape/nz propagation for elementwise table calls (delta/fuse: shared
        // shape when inputs agree, else unknown; tprod: outer concat when known;
        // eq/neq/cmp: BOOL). Conservative: never invents, only forwards agreement.
        let shape = null, nz = "UNKNOWN";
        if (def.ASCII_NAME === "delta_step" || def.ASCII_NAME === "convex_fuse") {
          const shapes = argNodes.map((a) => (a.dtype ? a.dtype.shape : null));
          if (shapes.every((s) => s && shapes[0] && shapeEqual(s, shapes[0]))) {
            shape = shapes[0];
          } else {
            shape = null;
            // Sideline the first known-but-differing pair (ruling h).
            const known = shapes.map((s, i) => ({ s, i })).filter((e) => e.s);
            if (known.length >= 2 && known.every((e) => true)) {
              const first = known[0];
              const other = known.filter((e) => !shapeEqual(e.s, first.s))[0];
              if (other) noteShapeConflict("call-" + def.ASCII_NAME, def.ASCII_NAME,
                argNodes[first.i].dtype, argNodes[other.i].dtype, tok.pos);
            }
          }
        } else if (def.ASCII_NAME === "tprod" && argNodes.length === 2) {
          const sa = argNodes[0].dtype ? argNodes[0].dtype.shape : null;
          const sb = argNodes[1].dtype ? argNodes[1].dtype.shape : null;
          shape = (sa && sb) ? sa.concat(sb) : null;
          nz = nzAnd(argNodes[0].dtype ? argNodes[0].dtype.non_zero : "UNKNOWN", argNodes[1].dtype ? argNodes[1].dtype.non_zero : "UNKNOWN");
        } else if (o.domain === "SCALAR" && (def.ASCII_NAME === "eq" || def.ASCII_NAME === "neq" || def.ASCII_NAME === "cmp")) {
          shape = [];
        }
        return mkV(o.domain, o.conv !== "ANY" ? o.conv : cOut, o.scale !== "ANY" ? o.scale : sOut, shape, "UNKNOWN", nz, "NA");
      }
      fail("ERR_DOMAIN_MISMATCH", def.ASCII_NAME + "(" + argNodes.map((a) => fmtT(a.dtype)).join(", ") + ") incompatible with " + def.IN_TYPES_RAW, tok.pos);
      return null;
    }

    // T-COMPOSE: compose(f, g), both unary fns, out(g)==in(f), conv compatible.
    function specialCompose(argNodes, tok) {
      if (argNodes.length !== 2) fail("ERR_ARITY_MISMATCH", "compose wants 2 args, got " + argNodes.length, tok.pos);
      const f = argNodes[0].dtype, g = argNodes[1].dtype;
      if (!f || f.domain !== "FN" || !f.fn || !g || g.domain !== "FN" || !g.fn)
        fail("ERR_ARITY_MISMATCH", "compose needs two unary-function operands (got " + fmtT(f) + ", " + fmtT(g) + ")", tok.pos);
      if (g.fn.out.domain !== f.fn.in.domain)
        fail("ERR_DOMAIN_MISMATCH", "compose mismatch: out(g)=" + fmtV(g.fn.out) + " vs in(f)=" + fmtV(f.fn.in), tok.pos);
      const c = compatible_tag(g.fn.out.conv, f.fn.in.conv);
      if (c === null) fail("ERR_CONV_CONFLICT", "compose conv conflict: " + g.fn.out.conv + " vs " + f.fn.in.conv, tok.pos);
      const cf = compatible_tag(g.conv, f.conv);
      if (cf === null) fail("ERR_CONV_CONFLICT", "compose fn-conv conflict", tok.pos);
      return mkFN({ domain: g.fn.in.domain, conv: g.fn.in.conv }, { domain: f.fn.out.domain, conv: f.fn.out.conv }, cf);
    }

    // T-MERGE: merge(b_A, b_B, k_A, k_B, target_conv); 5th arg is a conv-tag leaf.
    function specialMerge(argNodes, tok) {
      if (argNodes.length !== 5) fail("ERR_ARITY_MISMATCH", "merge wants 5 args (b_A, b_B, k_A, k_B, target_conv), got " + argNodes.length, tok.pos);
      const A = argNodes[0].dtype, B = argNodes[1].dtype;
      if (!isValueRec(A) || !isValueRec(B) || A.domain !== B.domain)
        fail("ERR_DOMAIN_MISMATCH", "merge branches share one domain (got " + fmtT(A) + ", " + fmtT(B) + ")", tok.pos);
      for (const i of [2, 3]) {
        if (!argNodes[i].dtype || argNodes[i].dtype.domain !== "SCALAR")
          fail("ERR_DOMAIN_MISMATCH", "merge rescaling k_" + (i === 2 ? "A" : "B") + " must be SCALAR (got " + fmtT(argNodes[i].dtype) + ")", tok.pos);
      }
      const tgt = argNodes[4];
      if (tgt.op !== "TAG") fail("ERR_CONV_CONFLICT", "merge target must be a convention tag (UNIT_1/INV_2PI/SCALE_1/NORM_L2/ANY)", tok.pos);
      return mkV(A.domain, tgt.text, A.scale);
    }

    // Canonical explicit operators (session-41 split: imaginary/rotor semantics
    // do NOT extend to general tensors, so each rule is explicit and separate).
    // Until a zero-floor-guard production exists, the static requirement is
    // absolute: non-KNOWN_NONZERO with no guard fails (documented, no invention).
    function constElements(n) {
      if (!n) return null;
      if (n.op === "LIT") { const v = parseFloat(n.text); return Number.isFinite(v) ? [v] : null; }
      if (n.op === "NEG" || n.op === "POS") { const k = constElements(n.kids[0]); return k ? k.map((v) => (n.op === "NEG" ? -v : v)) : null; }
      if (n.op === "VEC") { const out = []; for (const k of n.kids) { const e = constElements(k); if (!e) return null; out.push.apply(out, e); } return out; }
      return null;
    }
    // T-PW-DIV-SCALAR-TENSOR + T-PW-DIV-SAME.
    function specialDivPw(args, tok) {
      if (args.length !== 2) fail("ERR_ARITY_MISMATCH", "div_pw wants 2 args, got " + args.length, tok.pos);
      const A = args[0].dtype, B = args[1].dtype;
      const VMT = ["VECTOR", "MATRIX", "TENSOR"];
      if (A && A.domain === "SCALAR" && B && VMT.indexOf(B.domain) >= 0) {
        if (B.non_zero !== "KNOWN_NONZERO")
          fail("ERR_ZERO_DIV_RISK", "div_pw(c,T) needs T.non_zero == KNOWN_NONZERO or an explicit zero-floor guard (got " + B.non_zero + ")", tok.pos);
        const c = foldTags([A.conv, B.conv]);
        if (c === null) fail("ERR_CONV_CONFLICT", "div_pw conv conflict", tok.pos);
        return mkV(B.domain, c, scaleRatio(A.scale, B.scale), B.shape, "UNKNOWN", "UNKNOWN", "NA");
      }
      if (A && B && A.domain === B.domain && VMT.indexOf(A.domain) >= 0) {
        if (A.shape && B.shape && !shapeEqual(A.shape, B.shape))
          fail("ERR_SHAPE_MISMATCH", "div_pw needs matching shapes (got " + fmtV(A) + " vs " + fmtV(B) + ")", tok.pos);
        if (B.non_zero !== "KNOWN_NONZERO")
          fail("ERR_ZERO_DIV_RISK", "div_pw(A,B) needs B.non_zero == KNOWN_NONZERO or an explicit zero-floor guard (got " + B.non_zero + ")", tok.pos);
        const c = foldTags([A.conv, B.conv]);
        if (c === null) fail("ERR_CONV_CONFLICT", "div_pw conv conflict", tok.pos);
        return mkV(A.domain, c, scaleRatio(A.scale, B.scale), A.shape || B.shape, "UNKNOWN", "UNKNOWN", "NA");
      }
      fail("ERR_DOMAIN_MISMATCH", "div_pw needs (SCALAR, tensor) or same-domain tensor pair (got " + fmtT(A) + ", " + fmtT(B) + ")", tok.pos);
      return null;
    }
    // T-INV-VEC: non-zero vector inverse.
    function specialInvVec(args, tok) {
      if (args.length !== 1) fail("ERR_ARITY_MISMATCH", "inv_vec wants 1 arg, got " + args.length, tok.pos);
      const V = args[0].dtype;
      if (!V || V.domain !== "VECTOR")
        fail("ERR_DOMAIN_MISMATCH", "inv_vec needs a VECTOR (got " + fmtT(V) + ")", tok.pos);
      if (V.non_zero !== "KNOWN_NONZERO")
        fail("ERR_NULL_VECTOR_INV", "inv_vec needs v.non_zero == KNOWN_NONZERO (got " + V.non_zero + ")", tok.pos);
      return mkV("VECTOR", V.conv, invScale(V.scale), V.shape, "KNOWN_INV", "KNOWN_NONZERO", "NA");
    }
    // T-SCALE-INV-VEC: scaled non-zero vector inverse (spec: output nz UNKNOWN).
    function specialScaleInvVec(args, tok) {
      if (args.length !== 2) fail("ERR_ARITY_MISMATCH", "scale_inv_vec wants 2 args, got " + args.length, tok.pos);
      const c = args[0].dtype, V = args[1].dtype;
      if (!c || c.domain !== "SCALAR")
        fail("ERR_DOMAIN_MISMATCH", "scale_inv_vec first arg must be SCALAR (got " + fmtT(c) + ")", tok.pos);
      if (!V || V.domain !== "VECTOR")
        fail("ERR_DOMAIN_MISMATCH", "scale_inv_vec needs a VECTOR target (got " + fmtT(V) + ")", tok.pos);
      if (V.non_zero !== "KNOWN_NONZERO")
        fail("ERR_NULL_VECTOR_INV", "scale_inv_vec needs v.non_zero == KNOWN_NONZERO (got " + V.non_zero + ")", tok.pos);
      const cf = foldTags([c.conv, V.conv]);
      if (cf === null) fail("ERR_CONV_CONFLICT", "scale_inv_vec conv conflict", tok.pos);
      return mkV("VECTOR", cf, scaleProdInv(c.scale, V.scale), V.shape, "KNOWN_INV", "UNKNOWN", "NA");
    }
    // T-INV-MAT: square non-singular matrix inverse (fail closed on shape).
    function specialInvMat(args, tok) {
      if (args.length !== 1) fail("ERR_ARITY_MISMATCH", "inv_mat wants 1 arg, got " + args.length, tok.pos);
      const M = args[0].dtype;
      if (!M || M.domain !== "MATRIX")
        fail("ERR_DOMAIN_MISMATCH", "inv_mat needs a MATRIX (got " + fmtT(M) + ")", tok.pos);
      if (!isSquareShape(M.shape))
        fail("ERR_NON_SQUARE_INV", "inv_mat needs a provably square shape (n, n) (got " + fmtV(M) + ")", tok.pos);
      if (M.invertible !== "KNOWN_INV")
        fail("ERR_SINGULAR_OR_UNVERIFIED_INV", "inv_mat needs M.invertible == KNOWN_INV (got " + M.invertible + ")", tok.pos);
      return mkV("MATRIX", M.conv, invScale(M.scale), M.shape, "KNOWN_INV", "KNOWN_NONZERO", "NA");
    }
    // T-SCALE-INV-MAT: scaled square non-singular matrix inverse.
    function specialScaleInvMat(args, tok) {
      if (args.length !== 2) fail("ERR_ARITY_MISMATCH", "scale_inv_mat wants 2 args, got " + args.length, tok.pos);
      const c = args[0].dtype, M = args[1].dtype;
      if (!c || c.domain !== "SCALAR")
        fail("ERR_DOMAIN_MISMATCH", "scale_inv_mat first arg must be SCALAR (got " + fmtT(c) + ")", tok.pos);
      if (!M || M.domain !== "MATRIX")
        fail("ERR_DOMAIN_MISMATCH", "scale_inv_mat needs a MATRIX target (got " + fmtT(M) + ")", tok.pos);
      if (!isSquareShape(M.shape))
        fail("ERR_NON_SQUARE_INV", "scale_inv_mat needs a provably square shape (n, n) (got " + fmtV(M) + ")", tok.pos);
      if (M.invertible !== "KNOWN_INV")
        fail("ERR_SINGULAR_OR_UNVERIFIED_INV", "scale_inv_mat needs M.invertible == KNOWN_INV (got " + M.invertible + ")", tok.pos);
      const cf = foldTags([c.conv, M.conv]);
      if (cf === null) fail("ERR_CONV_CONFLICT", "scale_inv_mat conv conflict", tok.pos);
      return mkV("MATRIX", cf, scaleProdInv(c.scale, M.scale), M.shape, "KNOWN_INV", "KNOWN_NONZERO", "NA");
    }
    // T-ROT-FWD / T-ROT-INV: R must be ROTOR; x in VECTOR/MATRIX/ROTOR; conv match.
    function specialRot(kind, args, tok) {
      if (args.length !== 2) fail("ERR_ARITY_MISMATCH", kind + " wants 2 args, got " + args.length, tok.pos);
      const R = args[0].dtype, X = args[1].dtype;
      if (!R || R.domain !== "ROTOR")
        fail("ERR_NOT_A_ROTOR", kind + " needs a ROTOR operator (got " + fmtT(R) + "); rotors act by conjugation, never bare /", tok.pos);
      if (!X || ["VECTOR", "MATRIX", "ROTOR"].indexOf(X.domain) < 0)
        fail("ERR_DOMAIN_MISMATCH", kind + " acts on VECTOR/MATRIX/ROTOR (got " + fmtT(X) + ")", tok.pos);
      const c = compatible_tag(R.conv, X.conv);
      if (c === null) fail("ERR_CONV_CONFLICT", kind + " conv mismatch: " + R.conv + " vs " + X.conv, tok.pos);
      return { domain: X.domain, shape: X.shape, conv: c, scale: X.scale,
        invertible: X.invertible, non_zero: X.non_zero, rotor_unit: X.rotor_unit, fn: null };
    }

    function parseProgramGo() {
      const stmts = [];
      while (at("SEMI") || at("NEWLINE")) next(); // leading separators
      if (!peek()) return stmts; // empty program is VALID
      for (;;) {
        stmts.push(parseStmt());
        if (!peek()) break;
        if (at("SEMI") || at("NEWLINE")) { while (at("SEMI") || at("NEWLINE")) next(); if (!peek()) break; continue; }
        const bad = peek();
        if (bad.cls === "COLON")
          fail("ERR_RESERVED_TOKEN_COLON", "':' is RESERVED_UNUSED (no production yet — future: type/conv ascription, labeled args)", bad.pos);
        if (bad.cls === "OTHER" && bad.s === ".")
          fail("ERR_UNEXPECTED_CHAR_DOT", "'.' has no production — write compose(f, g) or ∘(f, g), never f . g", bad.pos);
        fail("ERR_SYNTAX", "expected statement separator (SEMI/NEWLINE), got '" + bad.s + "'", bad.pos);
      }
      return stmts;
    }

    function parseStmt() {
      const t = peek();
      if (t && t.cls === "IDENT_ASCII" && t.s === "ASSERT" && peek(1) && peek(1).cls === "LPAREN") return parseAssert();
      if (t && t.cls === "IDENT_ASCII" && peek(1) && peek(1).cls === "OP_ASSIGN") return parseBind();
      return parseExprAsStmt();
    }

    function parseExprAsStmt() {
      const e = parseExpr();
      return { node: e, kind: "expr" };
    }

    // T-ASSIGN: fresh bind, or same domain+conv rebinding.
    function parseBind() {
      const name = next();
      if (name.s === "ASSERT") fail("ERR_SYNTAX", "ASSERT is reserved (assert statement keyword)", name.pos);
      if (name.role === "CONVTAG") fail("ERR_SYNTAX", "'" + name.s + "' is a convention tag and cannot be bound", name.pos);
      if (byAlias.has(name.s) || byAlias.has(name.s.toLowerCase()))
        fail("ERR_DOMAIN_MISMATCH", "cannot bind a value over operator '" + name.s + "'", name.pos);
      next(); // OP_ASSIGN
      const rhs = parseExpr();
      if ((!rhs.dtype || (!isValueRec(rhs.dtype) && rhs.dtype.domain !== "FN" && rhs.dtype.domain !== "ROTOR")))
        fail("ERR_DOMAIN_MISMATCH", "right-hand side has no storable type", name.pos);
      if (env.has(name.s)) {
        const old = env.get(name.s);
        if (old.domain !== rhs.dtype.domain)
          fail("ERR_DOMAIN_MISMATCH", "rebind '" + name.s + "': " + old.domain + " vs " + rhs.dtype.domain, name.pos);
        if (compatible_tag(old.conv, rhs.dtype.conv) === null)
          fail("ERR_CONV_CONFLICT", "rebind '" + name.s + "' conv conflict: " + old.conv + " vs " + rhs.dtype.conv, name.pos);
      }
      env.set(name.s, rhs.dtype);
      return { node: emit({ op: "ASSIGN", rule: "assign", dtype: rhs.dtype, kids: [{ op: "VAR", rule: "var", dtype: rhs.dtype, kids: [], tok: name, text: name.s }, rhs], tok: name }), kind: "bind", name: name.s };
    }

    // ASSERT(rel_expr): T-REL (both SCALAR) then constant decision / deferral.
    function parseAssert() {
      const kw = next(); // ASSERT
      next(); // LPAREN
      const left = parseExpr();
      const rop = peek();
      if (!rop || rop.cls !== "OP_REL") fail("ERR_SYNTAX", "ASSERT wants a relational invariant (expr OP_REL expr)", rop ? rop.pos : kw.pos);
      next();
      const right = parseExpr();
      const close = peek();
      if (!close || close.cls !== "RPAREN") fail("ERR_SYNTAX", "ASSERT wants ')'", close ? close.pos : kw.pos);
      next();
      if (!left.dtype || left.dtype.domain !== "SCALAR" || !right.dtype || right.dtype.domain !== "SCALAR")
        fail("ERR_DOMAIN_MISMATCH", "relational invariant needs SCALAR vs SCALAR (got " + fmtT(left.dtype) + " vs " + fmtT(right.dtype) + ")", rop.pos);
      const node = emit({ op: "REL", rule: "rel-assert", dtype: mkV("BOOL"), kids: [left, right], tok: rop, rel: rop.s });
      const a = constFold(left), b = constFold(right);
      let decided = null;
      if (a !== null && b !== null) {
        decided = applyRel(rop.s, a, b);
        if (!decided) fail("ERR_ASSERT_FAILED", "invariant " + lower(node) + " evaluates to FALSE", rop.pos);
      }
      const anode = emit({ op: "ASSERT", rule: "assert", dtype: mkV("BOOL"), kids: [node], tok: kw });
      return { node: anode, kind: "assert", decided, deferred: decided === null };
    }

    function applyRel(op, a, b) {
      if (op === "==") return a === b;
      if (op === "!=") return a !== b;
      if (op === "<") return a < b;
      if (op === "<=") return a <= b;
      if (op === ">") return a > b;
      if (op === ">=") return a >= b;
      return false;
    }

    // Pure-ASCII-arithmetic constant folding (literals only; else null).
    function constFold(n) {
      if (!n) return null;
      if (n.op === "LIT") return parseFloat(n.text);
      if (n.op === "NEG" || n.op === "POS") { const v = constFold(n.kids[0]); return v === null ? null : (n.op === "NEG" ? -v : v); }
      if (["ADD", "SUB", "MUL", "DIV", "POW"].indexOf(n.op) >= 0) {
        const a = constFold(n.kids[0]), b = constFold(n.kids[1]);
        if (a === null || b === null) return null;
        if (n.op === "ADD") return a + b;
        if (n.op === "SUB") return a - b;
        if (n.op === "MUL") return a * b;
        if (n.op === "DIV") return a / b;
        return Math.pow(a, b);
      }
      return null;
    }

    // <expr> ::= <add_expr>; left-assoc chains.
    function parseExpr() { return parseAdd(); }

    function parseAdd() {
      let left = parseMul();
      for (;;) {
        const t = peek();
        if (!(t && t.cls === "OP_ARITH" && (t.s === "+" || t.s === "-"))) return left;
        next();
        const right = parseMul();
        const out = arithOut(t.s === "+" ? "add" : "sub", left, right, t);
        left = emit({ op: t.s === "+" ? "ADD" : "SUB", rule: t.s === "+" ? "add" : "sub", dtype: out, kids: [left, right], tok: t });
      }
    }

    // Holder ruling (b): both k*x and x*k typecheck (domain = x.domain), but the
    // node is tagged for audit — "numeric" (NUM_LIT), "convention-factor"
    // (k_-prefixed rescaling factor), "scalar-param" (other scalar vars) — so
    // amplitude scaling stays distinguishable from convention alignment.
    function scalarKind(n) {
      if (!n) return "scalar-param";
      if (n.op === "LIT") return "numeric";
      if ((n.op === "VAR" || n.op === "OPREF") && n.tok && /^k_/.test(n.tok.s)) return "convention-factor";
      return "scalar-param";
    }
    function parseMul() {
      let left = parsePow();
      for (;;) {
        const t = peek();
        if (!(t && t.cls === "OP_ARITH" && (t.s === "*" || t.s === "/"))) return left;
        next();
        const right = parsePow();
        const out = t.s === "*" ? mulOut(left, right, t) : divOut(left, right, t);
        const node = { op: t.s === "*" ? "MUL" : "DIV", rule: t.s === "*" ? "mul" : "div", dtype: out, kids: [left, right], tok: t };
        if (t.s === "*") {
          if (left.dtype && left.dtype.domain === "SCALAR" && right.dtype && isValueRec(right.dtype)) node.scaleKind = scalarKind(left);
          else if (right.dtype && right.dtype.domain === "SCALAR" && left.dtype && isValueRec(left.dtype)) node.scaleKind = scalarKind(right);
        }
        left = emit(node);
      }
    }

    // Shared-shape helper: known-and-equal propagates, else unknown (null).
    // ADD/SUB/MUL stay shape-lenient (no ERR_SHAPE_MISMATCH outside div_pw —
    // the spec assigns that code to div_pw only); conflicts degrade to null
    // AND are sidelined into shapeNotes (ruling h) for later analysis.
    function sameShapeOrNull(A, B, ctx) {
      if (A && B && A.shape && B.shape) {
        if (shapeEqual(A.shape, B.shape)) return A.shape;
        if (ctx) noteShapeConflict(ctx.rule, ctx.op, A, B, ctx.pos);
        else noteShapeConflict("add", "?", A, B, -1);
        return null;
      }
      return null;
    }

    // T-ADD-SUB: same domain + conv/scale fold; BOOL/FN/CONVTAG never add.
    function arithOut(nm, l, r, t) {
      const A = l.dtype, B = r.dtype;
      const D = (!A || !B) ? null : compatible_domain(A.domain, B.domain);
      if (D === null || D === "BOOL" || D === "FN" || D === "CONVTAG" || D === "UNKNOWN" || D === "ANY" || D === "TUPLE")
        fail("ERR_DOMAIN_MISMATCH", nm + " needs one shared value domain (got " + fmtT(A) + ", " + fmtT(B) + ")", t.pos);
      const c = foldTags([A.conv, B.conv]);
      if (c === null) fail("ERR_CONV_CONFLICT", nm + " conv conflict: " + A.conv + " vs " + B.conv, t.pos);
      const s = foldTags([A.scale, B.scale]);
      if (s === null) fail("ERR_CONV_CONFLICT", nm + " scale conflict", t.pos);
      return mkV(D, c, s, sameShapeOrNull(A, B, { rule: nm, op: t.s, pos: t.pos }), "UNKNOWN", "UNKNOWN", "NA");
    }

    // T-SCALE-L/R + T-MUL-PW (same domain, conv fold).
    function mulOut(l, r, t) {
      const A = l.dtype, B = r.dtype;
      if (A && A.domain === "SCALAR" && isValueRec(B)) return mkV(B.domain, B.conv, B.scale, B.shape, "UNKNOWN", nzAnd(A.non_zero, B.non_zero), "NA"); // T-SCALE-L
      if (B && B.domain === "SCALAR" && isValueRec(A)) return mkV(A.domain, A.conv, A.scale, A.shape, "UNKNOWN", nzAnd(A.non_zero, B.non_zero), "NA"); // T-SCALE-R (symmetric closure)
      const D = (!A || !B) ? null : compatible_domain(A.domain, B.domain);
      if (D === null || !isValueRec(mkV(D))) fail("ERR_DOMAIN_MISMATCH", "mul needs scalar-scaling or one shared domain (got " + fmtT(A) + ", " + fmtT(B) + ")", t.pos);
      const c = foldTags([A.conv, B.conv]);
      if (c === null) fail("ERR_CONV_CONFLICT", "mul conv conflict: " + A.conv + " vs " + B.conv, t.pos);
      const s = foldTags([A.scale, B.scale]);
      if (s === null) fail("ERR_CONV_CONFLICT", "mul scale conflict", t.pos);
      return mkV(D, c, s, sameShapeOrNull(A, B, { rule: "mul", op: "*", pos: t.pos }), "UNKNOWN", nzAnd(A.non_zero, B.non_zero), "NA");
    }

    // T-DIV (holder ruling (a): NOT a mirror of MUL — non-commutative, with
    // denominator domain/zero-guard constraints). Scalar-by-scalar preserves
    // conv (fold) and keeps the numerator scale tag (unit ratio tracked coarsely;
    // exact cancellation is runtime). Tensor-by-scalar valid for the numeric
    // containers (keeps domain/conv/scale; 1/scale_scalar applied at runtime).
    // Scalar-by-tensor rejected (reciprocal vs inverse vs Hadamard ambiguous).
    // Same-domain Hadamard kept distinct from T-MUL-PW, numeric containers only.
    // Static non-zero guard: a constant zero denominator (literal 0, or a
    // constant vector containing 0) fails with ERR_ASSERT_FAILED; non-constant
    // denominators are VALID with the dynamic abs(b) > eps guard noted.
    function denomIsZero(n) {
      if (!n) return false;
      if (n.op === "LIT") return parseFloat(n.text) === 0;
      if (n.op === "NEG" || n.op === "POS") return denomIsZero(n.kids[0]);
      if (n.op === "VEC") {
        const vs = n.kids.map(constFold);
        if (vs.every((v) => typeof v === "number")) return vs.some((v) => v === 0);
        return false;
      }
      return false;
    }
    function divOut(l, r, t) {
      const A = l.dtype, B = r.dtype;
      const D = (!A || !B) ? null : compatible_domain(A.domain, B.domain);
      if (A && A.domain === "SCALAR" && B && B.domain === "SCALAR") {
        if (denomIsZero(r)) fail("ERR_ASSERT_FAILED", "division requires a non-zero denominator (static guard: constant zero)", t.pos);
        const c = foldTags([A.conv, B.conv]);
        if (c === null) fail("ERR_CONV_CONFLICT", "div conv conflict: " + A.conv + " vs " + B.conv, t.pos);
        return mkV("SCALAR", c, A.scale, [], "UNKNOWN", A.non_zero === "KNOWN_NONZERO" ? "KNOWN_NONZERO" : "UNKNOWN", "NA");
      }
      if (B && B.domain === "SCALAR" && A && ["VECTOR", "MATRIX", "TENSOR"].indexOf(A.domain) >= 0) {
        if (denomIsZero(r)) fail("ERR_ASSERT_FAILED", "division requires a non-zero denominator (static guard: constant zero)", t.pos);
        const c = foldTags([A.conv, B.conv]);
        if (c === null) fail("ERR_CONV_CONFLICT", "div conv conflict", t.pos);
        return mkV(A.domain, c, A.scale, A.shape, "UNKNOWN", A.non_zero, "NA");
      }
      if (A && A.domain === "SCALAR" && B && isValueRec(B))
        fail("ERR_AMBIGUOUS_TENSOR_DIV", "c/T has no canonical meaning for general T (tensors are not a division algebra; rotors undo by rev, not c/R) — use explicit div_pw(c,T) elementwise (non-zero entries), scale_inv_mat(c,M) for square non-singular matrices, or scale_inv_vec(c,v) for non-null vectors (got SCALAR / " + B.domain + ")", t.pos);
      if (D !== null && ["VECTOR", "MATRIX", "TENSOR"].indexOf(D) >= 0) {
        if (denomIsZero(r)) fail("ERR_ASSERT_FAILED", "Hadamard division requires a non-zero denominator (static guard: constant zero present)", t.pos);
        const c = foldTags([A.conv, B.conv]);
        if (c === null) fail("ERR_CONV_CONFLICT", "div conv conflict", t.pos);
        const s = foldTags([A.scale, B.scale]);
        if (s === null) fail("ERR_CONV_CONFLICT", "div scale conflict", t.pos);
        return mkV(D, c, s, sameShapeOrNull(A, B, { rule: "div", op: "/", pos: t.pos }), "UNKNOWN", A.non_zero === "KNOWN_NONZERO" ? "KNOWN_NONZERO" : "UNKNOWN", "NA");
      }
      fail("ERR_DOMAIN_MISMATCH", "div needs scalar-by-scalar, tensor-by-scalar, or same-domain Hadamard (got " + fmtT(A) + ", " + fmtT(B) + ")", t.pos);
      return null;
    }

    // <pow_expr> ::= unary ("**" unary)? — at most one power (non-associative).
    function parsePow() {
      const base = parseUnary();
      const t = peek();
      if (!(t && t.cls === "OP_ARITH" && t.s === "**")) return base;
      next();
      const exp = parseUnary();
      if (!exp.dtype || exp.dtype.domain !== "SCALAR")
        fail("ERR_DOMAIN_MISMATCH", "exponent must be SCALAR (got " + fmtT(exp.dtype) + ")", t.pos);
      if (!base.dtype || !isValueRec(base.dtype))
        fail("ERR_DOMAIN_MISMATCH", "power base must be a value domain (got " + fmtT(base.dtype) + ")", t.pos);
      return emit({ op: "POW", rule: "pow", dtype: mkV(base.dtype.domain, base.dtype.conv, base.dtype.scale, base.dtype.shape, "UNKNOWN", base.dtype.non_zero, "NA"), kids: [base, exp], tok: t });
    }

    function parseUnary() {
      const t = peek();
      if (t && t.cls === "OP_ARITH" && (t.s === "-" || t.s === "+")) {
        next();
        const v = parseUnary();
        if (!v.dtype || !isValueRec(v.dtype))
          fail("ERR_DOMAIN_MISMATCH", "unary " + t.s + " needs a value operand (got " + fmtT(v.dtype) + ")", t.pos);
        return emit({ op: t.s === "-" ? "NEG" : "POS", rule: "unary", dtype: v.dtype, kids: [v], tok: t });
      }
      return parseCallOrPrimary();
    }

    function parseCallOrPrimary() {
      const t = peek();
      if (!t) fail("ERR_SYNTAX", "unexpected end of input", -1);
      if (t.cls === "NUM_LIT") {
        next();
        const nz = parseFloat(t.s) === 0 ? "MAY_BE_ZERO" : "KNOWN_NONZERO";
        return emit({ op: "LIT", rule: "literal", dtype: mkV("SCALAR", "ANY", "ANY", [], "UNKNOWN", nz, "NA"), kids: [], tok: t, text: t.s });
      }
      if (t.cls === "IDENT_ASCII" || t.cls === "SYM_UNI") {
        if (peek(1) && peek(1).cls === "LPAREN") return parseCall();
        return parseLeaf(t);
      }
      if (t.cls === "LPAREN") {
        next();
        const e = parseExpr();
        const c = peek();
        if (!c || c.cls !== "RPAREN") {
          const hint = (c && c.s === "∘") ? " — write ∘(f, g) or compose(f, g), never (f ∘ g)" : "";
          fail("ERR_SYNTAX", "unclosed group, want ')' got " + (c ? "'" + c.s + "'" : "end of input") + hint, c ? c.pos : t.pos);
        }
        next();
        return e; // grouping is transparent
      }
      if (t.cls === "LBRACK") return parseBracket();
      // Holder ruling (d): COLON stays lexed but RESERVED_UNUSED — reject stray
      // `:` as ERR_RESERVED_TOKEN_COLON (future: type/conv ascription, labeled
      // args), never silently ignore it.
      if (t.cls === "COLON")
        fail("ERR_RESERVED_TOKEN_COLON", "':' is RESERVED_UNUSED (no production yet — future: type/conv ascription, labeled args)", t.pos);
      if (t.cls === "OTHER" && t.s === ".")
        fail("ERR_UNEXPECTED_CHAR_DOT", "'.' has no production — write compose(f, g) or ∘(f, g), never f . g", t.pos);
      if (t.cls === "OTHER" || t.cls === "COMMA" || t.cls === "SEMI" || t.cls === "RPAREN" || t.cls === "RBRACK")
        fail("ERR_SYNTAX", "unexpected '" + t.s + "' (" + t.cls + ")", t.pos);
      fail("ERR_SYNTAX", "unexpected " + t.t + " '" + t.s + "'", t.pos);
      return null;
    }

    // Bare primary leaf: value / fn-ref / conv-tag; operators need call parens.
    function parseLeaf(t) {
      next();
      if (t.cls === "SYM_UNI") {
        if (!t.bound) fail("ERR_UNBOUND_SYMBOL", "unknown symbol '" + t.s + "'", t.pos);
        const d = t.def;
        if (d.KIND === "STATE_SYM" || d.KIND === "SCALAR_PARAM")
          return emit({ op: "SYM_STATE", rule: "var", dtype: t.dtype, kids: [], tok: t });
        if (d.KIND === "UNARY_OP" && d.ARITY_IN === 1 && d.IN_ALTS.length && d.IN_ALTS[0].length === 1) {
          const e = d.IN_ALTS[0][0], o = d.OUT_ALTS[0];
          return emit({ op: "OPREF", rule: "operator-ref", dtype: mkFN({ domain: e.domain, conv: e.conv }, { domain: o.domain, conv: o.conv }, "ANY"), kids: [], tok: t, def: d });
        }
        const hint = d.ASCII_NAME === "convex_fuse" ? "write fuse(a, b, alpha)"
          : d.ASCII_NAME === "compose" ? "write compose(f, g)"
          : d.ASCII_NAME === "tprod" ? "write tprod(a, b)"
          : d.ASCII_NAME === "delta_step" ? "write delta(a, b)"
          : d.ASCII_NAME === "merge" ? "write merge(b_A, b_B, k_A, k_B, target)"
          : "call it with (...)";
        fail("ERR_ARITY_MISMATCH", "bare operator '" + t.s + "' is not a value — " + hint, t.pos);
      }
      // IDENT_ASCII leaf. Env (threaded T-ASSIGN) is the source of truth; operator
      // aliases are reserved and take precedence; conv tags are TAG leaves.
      const alias = byAlias.get(t.s) || byAlias.get(t.s.toLowerCase());
      if (alias) {
        if (alias.KIND === "STATE_SYM" || alias.KIND === "SCALAR_PARAM") {
          const o = alias.OUT_ALTS[0];
          return emit({ op: "SYM_STATE", rule: "var", dtype: mkV(o.domain, o.conv, o.scale), kids: [], tok: t });
        }
        if (alias.KIND === "UNARY_OP" && alias.ARITY_IN === 1 && alias.IN_ALTS.length && alias.IN_ALTS[0].length === 1) {
          const e = alias.IN_ALTS[0][0], o = alias.OUT_ALTS[0];
          return emit({ op: "OPREF", rule: "operator-ref", dtype: mkFN({ domain: e.domain, conv: e.conv }, { domain: o.domain, conv: o.conv }, "ANY"), kids: [], tok: t, def: alias });
        }
        fail("ERR_ARITY_MISMATCH", "bare operator '" + t.s + "' is not a value — call it with (...)", t.pos);
      }
      if (t.role === "CONVTAG" || CONVS.indexOf(t.s) >= 0)
        return emit({ op: "TAG", rule: "conv-tag", dtype: mkV("CONVTAG"), kids: [], tok: t, text: t.s });
      if (env.has(t.s)) {
        const rec = env.get(t.s);
        if (rec.domain === "FN" && rec.fn)
          return emit({ op: "OPREF", rule: "operator-ref", dtype: rec, kids: [], tok: t });
        // ROTOR values are first-class leaves (usable only as rot_fwd/rot_inv
        // operators; arithmetic on rotors is rejected by the domain gates).
        if (rec.domain !== "ROTOR" && !isValueRec(rec)) fail("ERR_DOMAIN_MISMATCH", "'" + t.s + "' has no value type here (" + fmtT(rec) + ")", t.pos);
        return emit({ op: "VAR", rule: "var", dtype: rec, kids: [], tok: t });
      }
      fail("ERR_UNBOUND_SYMBOL", "unknown identifier '" + t.s + "'", t.pos);
      return null;
    }

    // <sym_call> ::= (SYM_UNI | IDENT_ASCII) LPAREN (expr (COMMA expr)*)? RPAREN
    function parseCall() {
      const callee = next();
      next(); // LPAREN
      const args = [];
      if (!(peek() && peek().cls === "RPAREN")) {
        for (;;) {
          args.push(parseExpr());
          if (peek() && peek().cls === "COMMA") { next(); continue; }
          break;
        }
      }
      const close = peek();
      if (!close || close.cls !== "RPAREN") {
        if (close && close.cls === "COLON")
          fail("ERR_RESERVED_TOKEN_COLON", "':' is RESERVED_UNUSED (no production yet — future: type/conv ascription, labeled args)", close.pos);
        fail("ERR_SYNTAX", "call to '" + callee.s + "' wants ')' (args separate with COMMA only)", close ? close.pos : callee.pos);
      }
      next();
      const alias = callee.cls === "SYM_UNI" ? callee.def : (byAlias.get(callee.s) || byAlias.get(callee.s.toLowerCase()) || null);
      if (alias) {
        if (alias.ASCII_NAME === "compose") {
          const out = specialCompose(args, callee);
          return emit({ op: "COMPOSE", rule: "compose", dtype: out, kids: args, tok: callee, def: alias });
        }
        if (alias.ASCII_NAME === "merge") {
          const out = specialMerge(args, callee);
          return emit({ op: "MERGE", rule: "merge", dtype: out, kids: args, tok: callee, def: alias });
        }
        if (alias.ASCII_NAME === "div_pw") {
          const out = specialDivPw(args, callee);
          return emit({ op: "DIVPW", rule: "div-pw", dtype: out, kids: args, tok: callee, def: alias });
        }
        if (alias.ASCII_NAME === "inv_vec") {
          const out = specialInvVec(args, callee);
          return emit({ op: "INVEC", rule: "inv-vec", dtype: out, kids: args, tok: callee, def: alias });
        }
        if (alias.ASCII_NAME === "scale_inv_vec") {
          const out = specialScaleInvVec(args, callee);
          return emit({ op: "SINVVEC", rule: "scale-inv-vec", dtype: out, kids: args, tok: callee, def: alias });
        }
        if (alias.ASCII_NAME === "inv_mat") {
          const out = specialInvMat(args, callee);
          return emit({ op: "INVMAT", rule: "inv-mat", dtype: out, kids: args, tok: callee, def: alias });
        }
        if (alias.ASCII_NAME === "scale_inv_mat") {
          const out = specialScaleInvMat(args, callee);
          return emit({ op: "SINVMAT", rule: "scale-inv-mat", dtype: out, kids: args, tok: callee, def: alias });
        }
        if (alias.ASCII_NAME === "rot_fwd" || alias.ASCII_NAME === "rot_inv") {
          const out = specialRot(alias.ASCII_NAME, args, callee);
          const op = alias.ASCII_NAME === "rot_fwd" ? "ROTFWD" : "ROTINV";
          const rule = alias.ASCII_NAME === "rot_fwd" ? "rot-fwd" : "rot-inv";
          return emit({ op, rule, dtype: out, kids: args, tok: callee, def: alias });
        }
        const out = checkCall(alias, args, callee);
        const op = alias.ASCII_NAME === "delta_step" ? "DELTA" : alias.ASCII_NAME === "convex_fuse" ? "FUSE" : alias.ASCII_NAME === "tprod" ? "TPROD" : "CALL";
        return emit({ op, rule: op === "CALL" ? "call" : "call-" + op.toLowerCase(), dtype: out, kids: args, tok: callee, def: alias });
      }
      if (callee.role === "CONVTAG" || CONVS.indexOf(callee.s) >= 0)
        fail("ERR_DOMAIN_MISMATCH", "convention tag '" + callee.s + "' is not callable", callee.pos);
      if (env.has(callee.s)) {
        const rec = env.get(callee.s);
        if (!rec || rec.domain !== "FN" || !rec.fn)
          fail("ERR_DOMAIN_MISMATCH", "'" + callee.s + "' is a " + fmtT(rec) + " value, not callable", callee.pos);
        if (args.length !== 1) fail("ERR_ARITY_MISMATCH", "unary function '" + callee.s + "' wants 1 arg, got " + args.length, callee.pos);
        const a = args[0].dtype;
        if (!a || a.domain !== rec.fn.in.domain)
          fail("ERR_DOMAIN_MISMATCH", "'" + callee.s + "' wants " + fmtV(rec.fn.in) + ", got " + fmtT(a), callee.pos);
        const c = compatible_tag(rec.fn.in.conv, a.conv || "ANY");
        if (c === null) fail("ERR_CONV_CONFLICT", "'" + callee.s + "' conv conflict", callee.pos);
        return emit({ op: "CALL", rule: "call", dtype: mkV(rec.fn.out.domain, rec.fn.out.conv, "ANY"), kids: args, tok: callee });
      }
      fail("ERR_UNBOUND_SYMBOL", "unknown function '" + callee.s + "'", callee.pos);
      return null;
    }

    // <LBRACK> <arg_list> <RBRACK>: all-SCALAR -> VECTOR; all-VECTOR -> TENSOR.
    function parseBracket() {
      const open = next();
      const items = [];
      for (;;) {
        items.push(parseExpr());
        if (peek() && peek().cls === "COMMA") { next(); continue; }
        break;
      }
      const close = peek();
      if (!close || close.cls !== "RBRACK") fail("ERR_SYNTAX", "bracket vector wants ']'", close ? close.pos : open.pos);
      next();
      if (!items.length) fail("ERR_SYNTAX", "empty [] vector", open.pos);
      const ds = items.map((n) => (n.dtype ? n.dtype.domain : "UNKNOWN"));
      const nzs = items.map((n) => (n.dtype ? n.dtype.non_zero : "UNKNOWN"));
      const itemNZ = nzs.every((z) => z === "KNOWN_NONZERO") ? "KNOWN_NONZERO"
        : nzs.some((z) => z === "MAY_BE_ZERO") ? "MAY_BE_ZERO" : "UNKNOWN";
      if (ds.every((d) => d === "SCALAR")) {
        const c = foldTags(items.map((n) => n.dtype.conv));
        if (c === null) fail("ERR_CONV_CONFLICT", "[...] conv conflict", open.pos);
        return emit({ op: "VEC", rule: "bracket-vector", dtype: mkV("VECTOR", c, "ANY", [items.length], "UNKNOWN", itemNZ, "NA"), kids: items, tok: open });
      }
      if (ds.every((d) => d === "VECTOR")) {
        const c = foldTags(items.map((n) => n.dtype.conv));
        if (c === null) fail("ERR_CONV_CONFLICT", "nested [...] conv conflict", open.pos);
        const rows = items.map((n) => n.dtype.shape);
        const uniform = rows.every((s) => s && shapeEqual(s, rows[0]));
        let shape;
        if (uniform && rows[0]) {
          shape = [items.length].concat(rows[0]);
        } else {
          shape = [items.length];
          // Sideline ragged rows (ruling h): outer dim known, row conflict kept.
          const firstBad = rows.map((s, i) => ({ s, i })).filter((e) => e.s && !shapeEqual(e.s, rows[0]))[0];
          if (rows[0] && firstBad)
            noteShapeConflict("bracket-tensor", "[]", items[0].dtype, items[firstBad.i].dtype, open.pos);
        }
        return emit({ op: "VEC", rule: "bracket-tensor", dtype: mkV("TENSOR", c, "ANY", shape, "UNKNOWN", itemNZ, "NA"), kids: items, tok: open });
      }
      fail("ERR_DOMAIN_MISMATCH", "[...] needs all-SCALAR (VECTOR) or all-VECTOR (TENSOR), got " + ds.join(", "), open.pos);
      return null;
    }

    let stmts = null;
    const errors = [];
    try {
      stmts = parseProgramGo();
    } catch (e) {
      if (e && e.code) errors.push(e);
      else throw e;
    }
    return { stmts, errors, trace, env, shapeNotes };
  }

  // Session-34 fork/merge helpers (domain-string level; kept for the walks).
  function validFork(aT, r1T, r2T) {
    return aT !== "UNKNOWN" && aT === r1T && aT === r2T;
  }
  function validMerge(b1T, b2T, targetT, convOf) {
    const c = convOf || ((x) => x);
    return c(b1T) === c(b2T) && c(b1T) === targetT;
  }

  // ---- 5. Emit ------------------------------------------------------------
  function formatTokens(bound) {
    return bound.filter((t) => t.t !== "WS").map((t, i) => {
      const nn = String(i).padStart(2, "0");
      let s = "[" + nn + "] " + t.t + " : " + t.s + "  (" + (t.cls || classOf(t)) + ")";
      if (t.t === "IDENT_ASCII" || t.t === "NUM_LIT") s += "  (type: " + (t.dtype ? fmtT(t.dtype) : "?") + ")";
      else if (t.t === "SYM_UNI") s += t.def ? "  (arity: " + t.def.ARITY_IN + "->" + t.def.ARITY_OUT + ", meaning: " + t.def.MEANING_EQ + ")" : "  (unbound)";
      return s;
    });
  }

  function fmtLeaf(n) {
    if (n.op === "LIT") return n.text + " [SCALAR]";
    if (n.op === "VAR" || n.op === "SYM_STATE") return n.tok.s + " [" + fmtT(n.dtype) + "]";
    if (n.op === "TAG") return n.text + " [conv-tag]";
    if (n.op === "OPREF") return (n.tok ? n.tok.s : "?") + " [" + fmtT(n.dtype) + "]";
    return null;
  }
  function kidBlock(label, k, ind) {
    if (k.op === "LIT" || k.op === "VAR" || k.op === "SYM_STATE" || k.op === "TAG" || k.op === "OPREF")
      return ind + "  " + label + " = " + fmtLeaf(k);
    return ind + "  " + label + " =\n" + formatTree(k, ind + "    ");
  }
  function formatTree(n, ind) {
    ind = ind || "";
    const leaf = fmtLeaf(n);
    if (leaf) return ind + leaf;
    if (n.op === "ASSIGN") return ind + "ASSIGN(\n" + kidBlock("target", n.kids[0], ind) + ",\n" + kidBlock("expr", n.kids[1], ind) + "\n" + ind + ")";
    if (n.op === "ASSERT") return ind + "ASSERT(\n" + kidBlock("invariant", n.kids[0], ind) + "\n" + ind + ")";
    if (n.op === "REL") return ind + "REL_" + ({ "==": "EQ", "!=": "NEQ", "<": "LT", "<=": "LE", ">": "GT", ">=": "GE" }[n.rel] || "?") + " [BOOL](\n" + kidBlock("left", n.kids[0], ind) + ",\n" + kidBlock("right", n.kids[1], ind) + "\n" + ind + ")";
    if (["ADD", "SUB", "MUL", "DIV", "POW"].indexOf(n.op) >= 0)
      return ind + n.op + " [" + fmtT(n.dtype) + "](\n" + kidBlock("left", n.kids[0], ind) + ",\n" + kidBlock("right", n.kids[1], ind) + "\n" + ind + ")";
    if (n.op === "DELTA") return ind + "DELTA [" + fmtT(n.dtype) + "](\n" + kidBlock("x_prev", n.kids[0], ind) + ",\n" + kidBlock("x_curr", n.kids[1], ind) + "\n" + ind + ")";
    if (n.op === "FUSE") return ind + "FUSE [" + fmtT(n.dtype) + "](\n" + kidBlock("a", n.kids[0], ind) + ",\n" + kidBlock("b", n.kids[1], ind) + ",\n" + kidBlock("alpha", n.kids[2], ind) + "\n" + ind + ")";
    if (n.op === "COMPOSE") return ind + "COMPOSE [" + fmtT(n.dtype) + "](\n" + kidBlock("f", n.kids[0], ind) + ",\n" + kidBlock("g", n.kids[1], ind) + "\n" + ind + ")";
    if (n.op === "MERGE") return ind + "MERGE [" + fmtT(n.dtype) + "](\n" + n.kids.map((k, i) => kidBlock(["b_A", "b_B", "k_A", "k_B", "target"][i] || ("arg" + i), k, ind)).join(",\n") + "\n" + ind + ")";
    if (n.op === "DIVPW" || n.op === "SINVVEC" || n.op === "SINVMAT" || n.op === "INVEC" || n.op === "INVMAT") {
      const nm = n.op === "DIVPW" ? "DIV_PW" : n.op === "SINVVEC" ? "SCALE_INV_VEC" : n.op === "SINVMAT" ? "SCALE_INV_MAT" : n.op === "INVEC" ? "INV_VEC" : "INV_MAT";
      const labs = (n.op === "DIVPW" || n.op === "SINVVEC" || n.op === "SINVMAT") ? ["c", "target"] : ["target"];
      return ind + nm + " [" + fmtT(n.dtype) + "](" + n.kids.map((k, i) => "\n" + kidBlock(labs[i] || ("arg" + i), k, ind)).join(",") + "\n" + ind + ")";
    }
    if (n.op === "ROTFWD" || n.op === "ROTINV") {
      const nm = n.op === "ROTFWD" ? "ROT_FWD" : "ROT_INV";
      return ind + nm + " [" + fmtT(n.dtype) + "](" + n.kids.map((k, i) => "\n" + kidBlock(["R", "x"][i] || ("arg" + i), k, ind)).join(",") + "\n" + ind + ")";
    }
    if (n.op === "NEG" || n.op === "POS" || n.op === "CALL" || n.op === "TPROD") {
      const nm = n.op === "TPROD" ? "TPROD" : n.op === "CALL" ? (n.def ? n.def.ASCII_NAME.toUpperCase() : "CALL") : n.op;
      return ind + nm + " [" + fmtT(n.dtype) + "](" + n.kids.map((k) => "\n" + ((fmtLeaf(k)) ? ind + "  " + fmtLeaf(k) : formatTree(k, ind + "  "))).join(",") + "\n" + ind + ")";
    }
    if (n.op === "VEC") return ind + "VEC [" + fmtT(n.dtype) + "](" + n.kids.map((k) => "\n" + (fmtLeaf(k) ? ind + "  " + fmtLeaf(k) : formatTree(k, ind + "  "))).join(",") + "\n" + ind + ")";
    return ind + n.op + " [" + fmtT(n.dtype) + "]";
  }

  // Canonical ASCII lowering: fully parenthesized, pure ASCII.
  function lower(n) {
    if (!n) return "";
    if (n.op === "LIT") return n.text;
    if (n.op === "VAR" || n.op === "SYM_STATE" || n.op === "OPREF") return n.tok.s;
    if (n.op === "TAG") return n.text;
    if (n.op === "ASSIGN") return n.kids[0].tok.s + " = " + lower(n.kids[1]);
    if (n.op === "ASSERT") return "ASSERT(" + lower(n.kids[0]) + ")";
    if (n.op === "REL") return "(" + lower(n.kids[0]) + " " + n.rel + " " + lower(n.kids[1]) + ")";
    if (n.op === "ADD") return "(" + lower(n.kids[0]) + " + " + lower(n.kids[1]) + ")";
    if (n.op === "SUB") return "(" + lower(n.kids[0]) + " - " + lower(n.kids[1]) + ")";
    if (n.op === "MUL") return "(" + lower(n.kids[0]) + " * " + lower(n.kids[1]) + ")";
    if (n.op === "DIV") return "(" + lower(n.kids[0]) + " / " + lower(n.kids[1]) + ")";
    if (n.op === "POW") return "(" + lower(n.kids[0]) + " ** " + lower(n.kids[1]) + ")";
    if (n.op === "NEG") return "(-" + lower(n.kids[0]) + ")";
    if (n.op === "POS") return "(+" + lower(n.kids[0]) + ")";
    if (n.op === "DELTA") return "delta(" + n.kids.map(lower).join(", ") + ")";
    if (n.op === "FUSE") return "fuse(" + n.kids.map(lower).join(", ") + ")";
    if (n.op === "TPROD") return "tprod(" + n.kids.map(lower).join(", ") + ")";
    if (n.op === "COMPOSE") return "compose(" + n.kids.map(lower).join(", ") + ")";
    if (n.op === "MERGE") return "merge(" + n.kids.map(lower).join(", ") + ")";
    if (n.op === "DIVPW") return "div_pw(" + n.kids.map(lower).join(", ") + ")";
    if (n.op === "SINVVEC") return "scale_inv_vec(" + n.kids.map(lower).join(", ") + ")";
    if (n.op === "SINVMAT") return "scale_inv_mat(" + n.kids.map(lower).join(", ") + ")";
    if (n.op === "INVEC") return "inv_vec(" + n.kids.map(lower).join(", ") + ")";
    if (n.op === "INVMAT") return "inv_mat(" + n.kids.map(lower).join(", ") + ")";
    if (n.op === "ROTFWD") return "rot_fwd(" + n.kids.map(lower).join(", ") + ")";
    if (n.op === "ROTINV") return "rot_inv(" + n.kids.map(lower).join(", ") + ")";
    if (n.op === "VEC") return "[" + n.kids.map(lower).join(", ") + "]";
    if (n.op === "CALL") {
      const nm = n.def ? n.def.ASCII_NAME : (n.tok ? n.tok.s : "call");
      return nm + "(" + n.kids.map(lower).join(", ") + ")";
    }
    return "?";
  }

  // Full pipeline: Lex -> Bind -> Combine -> Emit (program level).
  function tokenize(src, opts) {
    opts = opts || {};
    const syms = opts.syms || defaultSyms;
    const toks = lex(src, { keepWS: !!opts.keepWS });
    const bound = bind(toks, { syms, varTypes: opts.varTypes || {} });
    const c = parseProgram(bound, { syms, varTypes: opts.varTypes || {} });
    const valid = c.errors.length === 0;
    const stmts = (c.stmts || []).map((s) => ({
      kind: s.kind, name: s.name || null,
      decided: s.decided === undefined ? null : s.decided,
      deferred: !!s.deferred,
      root: s.node, type: s.node ? fmtT(s.node.dtype) : null,
      treeText: s.node ? formatTree(s.node) : "(no tree)",
      ascii: s.node ? lower(s.node) : ""
    }));
    return { tokens: toks, bound, stmts, trace: c.trace,
      root: stmts.length ? stmts[0].root : null,
      type: stmts.length ? stmts[0].type : null,
      status: valid ? "VALID" : "INVALID", errors: c.errors,
      shapeNotes: c.shapeNotes || [],
      tokenLines: formatTokens(bound),
      treeText: stmts.map((s, i) => "STMT[" + i + "] " + s.kind.toUpperCase() + " :: " + s.type + "\n" + s.treeText).join("\n"),
      ascii: stmts.map((s) => s.ascii).join("; ") };
  }

  const _defParse = parseTokenDefs(DEFAULT_DEFS_TEXT);
  const defaultSyms = makeSymTable(_defParse.defs);

  const DEMO_ENV = { w_base: "VECTOR", w_A: "VECTOR", w_B: "VECTOR",
    k_A: "SCALAR", k_B: "SCALAR", alpha: "SCALAR" };
  const DEMO_PROGRAM = "w_next = w_base + fuse(k_A * delta(w_base, w_A), k_B * delta(w_base, w_B), alpha)\nASSERT(2 * 3 == 6)";

  // ---- locks (BNF conformance) ---------------------------------------------
  function selfTest() {
    const checks = [];
    const ok = (c, m) => checks.push((c ? "ok" : "FAIL") + " " + m);
    // 1: terminal classes for every BNF operator/delimiter.
    const lc = lex("a + b == c = (d, e; f) [g] : h\n!=", {});
    ok(lc.map((t) => classOf(t)).join(",") === "IDENT_ASCII,OP_ARITH,IDENT_ASCII,OP_REL,IDENT_ASCII,OP_ASSIGN,LPAREN,IDENT_ASCII,COMMA,IDENT_ASCII,SEMI,IDENT_ASCII,RPAREN,LBRACK,IDENT_ASCII,RBRACK,COLON,IDENT_ASCII,NEWLINE,OP_REL",
      "terminal classes map to BNF (got " + lc.map((t) => t.s + ":" + classOf(t)).join(" ") + ")");
    // 2: IDENT allows leading underscore (BNF [A-Za-z_][A-Za-z0-9_]*).
    const li = lex("_ai + _1");
    ok(li.length === 3 && li[0].t === "IDENT_ASCII" && li[0].s === "_ai" && li[2].s === "_1", "leading-underscore idents (got " + JSON.stringify(li.map((t) => t.s)) + ")");
    // 3: strict NUM_LIT ("3." splits; ".5" splits; "1e-12" whole).
    const l3 = lex("3.", {}), ld = lex(".5", {}), le = lex("1e-12", {});
    ok(l3.length === 2 && l3[0].t === "NUM_LIT" && l3[1].s === ".", "'3.' splits NUM 3 + DELIM . (got " + JSON.stringify(l3.map((t) => t.s)) + ")");
    ok(ld.length === 2 && ld[0].s === "." && ld[1].t === "NUM_LIT", "'.5' splits . + NUM 5 (got " + JSON.stringify(ld.map((t) => t.s)) + ")");
    ok(le.length === 1 && le[0].t === "NUM_LIT" && le[0].s === "1e-12", "'1e-12' single NUM_LIT");
    // 4: NEWLINE significant, WS skipped by default.
    const lw = lex("a b\nc", {});
    ok(lw.some((t) => t.t === "NEWLINE") && !lw.some((t) => t.t === "WS") && lex("a b", { keepWS: true }).some((t) => t.t === "WS"), "NEWLINE always emitted; WS only with keepWS");
    // 5: table parses clean and round-trips (now 29 rows: +merge, +neq, +7 canonical div/inv/rotor ops; session-40 spellings are aliases).
    ok(_defParse.errors.length === 0 && _defParse.defs.length === 29, "default table: " + _defParse.defs.length + " defs, errors [" + _defParse.errors.join("; ") + "]");
    const rt = parseTokenDefs(serializeTokenDefs(_defParse.defs));
    ok(rt.errors.length === 0 && rt.defs.length === _defParse.defs.length, "table serialize->parse round-trip " + rt.defs.length + "/" + _defParse.defs.length);
    // 6: bind ∆.
    const b = bind(lex("∆", {}), { syms: defaultSyms, varTypes: {} })[0];
    ok(b.bound && b.def && b.def.ASCII_NAME === "delta_step" && b.cls === "SYM_UNI", "bind ∆ -> delta_step (" + (b.def ? b.def.ASCII_NAME : "unbound") + ")");
    // 7: precedence 2 + 3 * 4 ** 2 parses as 2+(3*(4**2)); const value 38.
    const rp = tokenize("r = 2 + 3 * 4 ** 2", { varTypes: {} });
    const shape7 = rp.status === "VALID" && rp.stmts[0].root.op === "ASSIGN" &&
      rp.stmts[0].root.kids[1].op === "ADD" && rp.stmts[0].root.kids[1].kids[1].op === "MUL" &&
      rp.stmts[0].root.kids[1].kids[1].kids[1].op === "POW";
    ok(shape7, "precedence add<mul<pow (got " + rp.status + " " + (rp.stmts[0] ? rp.stmts[0].ascii : "none") + (rp.errors[0] ? " " + rp.errors[0].code : "") + ")");
    // 8: pow is non-associative: a**b**c rejects.
    const r8 = tokenize("r = 2 ** 3 ** 2", { varTypes: {} });
    ok(r8.status === "INVALID" && r8.errors[0] && r8.errors[0].code === "ERR_SYNTAX", "double ** rejects ERR_SYNTAX (got " + r8.status + " " + (r8.errors[0] ? r8.errors[0].code : "") + ")");
    // 9: holder demo program VALID (2 stmts), exact lowering.
    const r = tokenize(DEMO_PROGRAM, { varTypes: DEMO_ENV });
    ok(r.status === "VALID" && r.stmts.length === 2 && r.stmts[0].root.op === "ASSIGN" && r.stmts[0].type === "VECTOR" &&
      r.stmts[1].kind === "assert" && r.stmts[1].decided === true,
      "demo program VALID bind+assert (got " + r.status + " " + r.stmts.length + " stmts" + (r.errors[0] ? " " + r.errors[0].code + " " + r.errors[0].msg : "") + ")");
    ok(r.ascii === "w_next = (w_base + fuse((k_A * delta(w_base, w_A)), (k_B * delta(w_base, w_B)), alpha)); ASSERT(((2 * 3) == 6))",
      "demo lowering exact (got " + r.ascii + ")");
    // 10: unbound.
    const r10 = tokenize("zzz + 1", { varTypes: {} });
    ok(r10.status === "INVALID" && r10.errors[0] && r10.errors[0].code === "ERR_UNBOUND_SYMBOL", "unbound -> ERR_UNBOUND_SYMBOL (got " + r10.status + " " + (r10.errors[0] ? r10.errors[0].code : "") + ")");
    // 11: arity.
    const r11 = tokenize("delta(w_base)", { varTypes: DEMO_ENV });
    ok(r11.status === "INVALID" && r11.errors[0] && r11.errors[0].code === "ERR_ARITY_MISMATCH", "delta/1 -> ERR_ARITY_MISMATCH (got " + r11.status + " " + (r11.errors[0] ? r11.errors[0].code : "") + ")");
    // 12: domain.
    const r12 = tokenize("w_base + k_A", { varTypes: DEMO_ENV });
    ok(r12.status === "INVALID" && r12.errors[0] && r12.errors[0].code === "ERR_DOMAIN_MISMATCH", "VECTOR+SCALAR -> ERR_DOMAIN_MISMATCH (got " + r12.status + " " + (r12.errors[0] ? r12.errors[0].code : "") + ")");
    // 13: conv conflict + merge lock.
    const envC = { x: "VECTOR@UNIT_1", y: "VECTOR@INV_2PI", k: "SCALAR" };
    const r13 = tokenize("x + y", { varTypes: envC });
    ok(r13.status === "INVALID" && r13.errors[0] && r13.errors[0].code === "ERR_CONV_CONFLICT", "conv clash -> ERR_CONV_CONFLICT (got " + r13.status + " " + (r13.errors[0] ? r13.errors[0].code : "") + ")");
    const r13b = tokenize("merge(x, y, k, k, UNIT_1)", { varTypes: envC });
    ok(r13b.status === "VALID" && r13b.stmts[0].type === "VECTOR@UNIT_1", "merge locks target conv (got " + r13b.status + " " + (r13b.stmts[0] ? r13b.stmts[0].type : "") + (r13b.errors[0] ? " " + r13b.errors[0].code : "") + ")");
    // 14: compose rule T-3.
    const envF = { f: "VECTOR->VECTOR", g: "SCALAR->VECTOR", h: "SCALAR->SCALAR" };
    const rc = tokenize("compose(f, g)", { varTypes: envF });
    ok(rc.status === "VALID" && rc.stmts[0].type === "SCALAR->VECTOR", "compose(f,g) VALID (got " + rc.status + " " + (rc.stmts[0] ? rc.stmts[0].type : "") + (rc.errors[0] ? " " + rc.errors[0].code : "") + ")");
    const rc2 = tokenize("compose(f, h)", { varTypes: envF });
    ok(rc2.status === "INVALID" && rc2.errors[0] && rc2.errors[0].code === "ERR_DOMAIN_MISMATCH", "compose mismatch -> ERR_DOMAIN_MISMATCH (got " + rc2.status + " " + (rc2.errors[0] ? rc2.errors[0].code : "") + ")");
    // 15: ASSERT true/false + bare comparison rejected.
    const ra = tokenize("ASSERT(2 * 3 == 6)", { varTypes: {} });
    ok(ra.status === "VALID" && ra.stmts[0].decided === true, "ASSERT true VALID");
    const ra2 = tokenize("ASSERT(1 == 2)", { varTypes: {} });
    ok(ra2.status === "INVALID" && ra2.errors[0] && ra2.errors[0].code === "ERR_ASSERT_FAILED", "ASSERT false -> ERR_ASSERT_FAILED (got " + ra2.status + " " + (ra2.errors[0] ? ra2.errors[0].code : "") + ")");
    const ra3 = tokenize("1 < 2", { varTypes: {} });
    ok(ra3.status === "INVALID", "bare comparison outside ASSERT rejects (got " + ra3.status + ")");
    // 16: brackets VECTOR(3) / nested TENSOR(2,2) / mixed rejects.
    const rb = tokenize("v = [1, 2, 3]", { varTypes: {} });
    ok(rb.status === "VALID" && rb.stmts[0].type === "VECTOR(3)?nz", "[1,2,3] VECTOR(3)?nz (got " + rb.status + " " + (rb.stmts[0] ? rb.stmts[0].type : "") + ")");
    const rb2 = tokenize("m = [[1, 2], [3, 4]]", { varTypes: {} });
    ok(rb2.status === "VALID" && rb2.stmts[0].type === "TENSOR(2,2)?nz", "nested TENSOR(2,2)?nz (got " + rb2.status + " " + (rb2.stmts[0] ? rb2.stmts[0].type : "") + (rb2.errors[0] ? " " + rb2.errors[0].code : "") + ")");
    const rb3 = tokenize("v = [1, w_base]", { varTypes: DEMO_ENV });
    ok(rb3.status === "INVALID" && rb3.errors[0] && rb3.errors[0].code === "ERR_DOMAIN_MISMATCH", "mixed bracket rejects (got " + rb3.status + " " + (rb3.errors[0] ? rb3.errors[0].code : "") + ")");
    // 17: T-REL non-scalar rejects.
    const rr = tokenize("ASSERT(w_base == w_base)", { varTypes: DEMO_ENV });
    ok(rr.status === "INVALID" && rr.errors[0] && rr.errors[0].code === "ERR_DOMAIN_MISMATCH", "vector rel -> ERR_DOMAIN_MISMATCH (got " + rr.status + " " + (rr.errors[0] ? rr.errors[0].code : "") + ")");
    // 18: env threading + rebinding lock.
    const re = tokenize("q = k_A * 2; q + 1", { varTypes: DEMO_ENV });
    ok(re.status === "VALID" && re.stmts.length === 2 && re.stmts[1].type === "SCALAR", "bind threads to later stmts (got " + re.status + ")");
    const re2 = tokenize("q = k_A; q = w_base", { varTypes: DEMO_ENV });
    ok(re2.status === "INVALID" && re2.errors[0] && re2.errors[0].code === "ERR_DOMAIN_MISMATCH", "cross-domain rebind rejects (got " + re2.status + " " + (re2.errors[0] ? re2.errors[0].code : "") + ")");
    // 19: retired session-37 forms reject deterministically (@, infix ⊕).
    const ro = tokenize("delta(w_base @ w_A)", { varTypes: DEMO_ENV });
    ok(ro.status === "INVALID", "@ separator has no production (got " + ro.status + ")");
    const ro2 = tokenize("a = w_base ⊕ w_A", { varTypes: Object.assign({ a: "VECTOR" }, DEMO_ENV) });
    ok(ro2.status === "INVALID", "infix ⊕ has no production (got " + ro2.status + " " + (ro2.errors[0] ? ro2.errors[0].code : "") + ")");
    // 20: T-DIV refined per ruling (a) — not a mirror of MUL.
    const dv1 = tokenize("q = k_A / 2", { varTypes: DEMO_ENV });
    ok(dv1.status === "VALID" && dv1.stmts[0].type === "SCALAR", "SCALAR/SCALAR VALID (got " + dv1.status + " " + (dv1.stmts[0] ? dv1.stmts[0].type : "") + ")");
    const dv2 = tokenize("v = w_base / k_A", { varTypes: DEMO_ENV });
    ok(dv2.status === "VALID" && dv2.stmts[0].type === "VECTOR", "VECTOR/SCALAR VALID (got " + dv2.status + " " + (dv2.stmts[0] ? dv2.stmts[0].type : "") + ")");
    const dv3 = tokenize("q = k_A / w_base", { varTypes: DEMO_ENV });
    ok(dv3.status === "INVALID" && dv3.errors[0] && dv3.errors[0].code === "ERR_AMBIGUOUS_TENSOR_DIV" && /div_pw/.test(dv3.errors[0].msg), "SCALAR/VECTOR -> ERR_AMBIGUOUS_TENSOR_DIV naming explicit ops (got " + dv3.status + " " + (dv3.errors[0] ? dv3.errors[0].code : "") + ")");
    const dv4 = tokenize("v = w_base / w_A", { varTypes: DEMO_ENV });
    ok(dv4.status === "VALID" && dv4.stmts[0].type === "VECTOR", "VECTOR/VECTOR Hadamard VALID (got " + dv4.status + " " + (dv4.stmts[0] ? dv4.stmts[0].type : "") + (dv4.errors[0] ? " " + dv4.errors[0].code : "") + ")");
    const dv5 = tokenize("v = w_base / 0", { varTypes: DEMO_ENV });
    ok(dv5.status === "INVALID" && dv5.errors[0] && dv5.errors[0].code === "ERR_ASSERT_FAILED", "literal-zero denominator -> ERR_ASSERT_FAILED (got " + dv5.status + " " + (dv5.errors[0] ? dv5.errors[0].code : "") + ")");
    const dv6 = tokenize("v = [1, 2] / [1, 0]", { varTypes: DEMO_ENV });
    ok(dv6.status === "INVALID" && dv6.errors[0] && dv6.errors[0].code === "ERR_ASSERT_FAILED", "zero-containing const vector denom -> ERR_ASSERT_FAILED (got " + dv6.status + " " + (dv6.errors[0] ? dv6.errors[0].code : "") + ")");
    // 21: ruling (b) — both orderings typecheck, audit tag distinguishes intent.
    const sk1 = tokenize("v = k_A * w_base", { varTypes: DEMO_ENV });
    const sk2 = tokenize("v = 2 * w_base", { varTypes: DEMO_ENV });
    const sk3 = tokenize("v = w_base * alpha", { varTypes: DEMO_ENV });
    const skind = (r) => (r.status === "VALID" && r.stmts[0].root.kids[1].scaleKind) || ("!" + r.status);
    ok(skind(sk1) === "convention-factor" && skind(sk2) === "numeric" && skind(sk3) === "scalar-param",
      "scaleKind audit: k_*=convention-factor, lit=numeric, var=scalar-param (got " + skind(sk1) + "/" + skind(sk2) + "/" + skind(sk3) + ")");
    // 22: ruling (c) — ∘(f, g) functional form accepted, canonical compose kept.
    const co = tokenize("h = ∘(f, g)", { varTypes: Object.assign({ h: "SCALAR->VECTOR" }, envF) });
    ok(co.status === "VALID" && co.stmts[0].type === "SCALAR->VECTOR", "∘(f, g) functional VALID (got " + co.status + " " + (co.stmts[0] ? co.stmts[0].type : "") + (co.errors[0] ? " " + co.errors[0].code : "") + ")");
    // 23: ruling (d) — COLON stays lexed but RESERVED_UNUSED.
    const cn = tokenize("q = fuse(k_A, w_base, alpha : 0.4)", { varTypes: DEMO_ENV });
    ok(cn.status === "INVALID" && cn.errors[0] && cn.errors[0].code === "ERR_RESERVED_TOKEN_COLON",
      "annotated arg rejected as ERR_RESERVED_TOKEN_COLON (got " + cn.status + " " + (cn.errors[0] ? cn.errors[0].code + ": " + cn.errors[0].msg.slice(0, 60) : "") + ")");
    const cn2 = tokenize("q = (: 1)", { varTypes: DEMO_ENV });
    ok(cn2.status === "INVALID" && cn2.errors[0] && cn2.errors[0].code === "ERR_RESERVED_TOKEN_COLON" && /RESERVED_UNUSED/.test(cn2.errors[0].msg),
      "stray : pinned RESERVED_UNUSED (got " + cn2.status + " " + (cn2.errors[0] ? cn2.errors[0].code : "") + ")");
    // 23b: stray dot + statement-level colon carry their own codes.
    const dn = tokenize("bad_comp = fixate_op . distill_op", { varTypes: { fixate_op: "VECTOR->VECTOR", distill_op: "VECTOR->VECTOR" } });
    ok(dn.status === "INVALID" && dn.errors[0] && dn.errors[0].code === "ERR_UNEXPECTED_CHAR_DOT",
      "stray . -> ERR_UNEXPECTED_CHAR_DOT (got " + dn.status + " " + (dn.errors[0] ? dn.errors[0].code : "") + ")");
    const dn2 = tokenize("bad_colon = w_A : w_A", { varTypes: DEMO_ENV });
    ok(dn2.status === "INVALID" && dn2.errors[0] && dn2.errors[0].code === "ERR_RESERVED_TOKEN_COLON",
      "statement-level : -> ERR_RESERVED_TOKEN_COLON (got " + dn2.status + " " + (dn2.errors[0] ? dn2.errors[0].code : "") + ")");
    // 24: canonical explicit operators (session-41 split). Metadata-annotated env:
    // v3 proven non-zero shaped vector, m22 square verified matrix, r1 unit rotor.
    const envT = Object.assign({ m: "MATRIX", v3: "VECTOR(3)?nz", m22: "MATRIX(2,2)!inv",
      m23: "MATRIX(2,3)", m22u: "MATRIX(2,2)", r1: "ROTOR|unit", w: "VECTOR" }, DEMO_ENV);
    const e1 = tokenize("q = div_pw(2, v3)", { varTypes: envT });
    ok(e1.status === "VALID" && e1.stmts[0].type === "VECTOR(3)" && e1.stmts[0].root.kids[1].op === "DIVPW" && e1.stmts[0].ascii === "q = div_pw(2, v3)",
      "div_pw scalar-over-tensor VALID (got " + e1.status + " " + (e1.stmts[0] ? e1.stmts[0].type + " " + e1.stmts[0].ascii : "") + (e1.errors[0] ? " " + e1.errors[0].code : "") + ")");
    const e1b = tokenize("q = div_pw(v3, v3)", { varTypes: envT });
    ok(e1b.status === "VALID" && e1b.stmts[0].type === "VECTOR(3)", "div_pw same-domain VALID (got " + e1b.status + " " + (e1b.stmts[0] ? e1b.stmts[0].type : "") + (e1b.errors[0] ? " " + e1b.errors[0].code : "") + ")");
    const e1c = tokenize("q = div_pw(2, w)", { varTypes: envT });
    ok(e1c.status === "INVALID" && e1c.errors[0] && e1c.errors[0].code === "ERR_ZERO_DIV_RISK",
      "unverified denominator -> ERR_ZERO_DIV_RISK (got " + e1c.status + " " + (e1c.errors[0] ? e1c.errors[0].code : "") + ")");
    const e1d = tokenize("q = div_pw(v3, [1, 2, 3, 4])", { varTypes: envT });
    ok(e1d.status === "INVALID" && e1d.errors[0] && e1d.errors[0].code === "ERR_SHAPE_MISMATCH",
      "shape mismatch -> ERR_SHAPE_MISMATCH (got " + e1d.status + " " + (e1d.errors[0] ? e1d.errors[0].code : "") + ")");
    const e2 = tokenize("q = inv_vec(v3)", { varTypes: envT });
    ok(e2.status === "VALID" && e2.stmts[0].type === "VECTOR(3)!inv?nz" && e2.stmts[0].root.kids[1].op === "INVEC",
      "inv_vec VALID (got " + e2.status + " " + (e2.stmts[0] ? e2.stmts[0].type : "") + (e2.errors[0] ? " " + e2.errors[0].code : "") + ")");
    const e2b = tokenize("q = inv_vec(w)", { varTypes: envT });
    ok(e2b.status === "INVALID" && e2b.errors[0] && e2b.errors[0].code === "ERR_NULL_VECTOR_INV",
      "possibly-null vector -> ERR_NULL_VECTOR_INV (got " + e2b.status + " " + (e2b.errors[0] ? e2b.errors[0].code : "") + ")");
    const e3 = tokenize("q = scale_inv_vec(2, v3)", { varTypes: envT });
    ok(e3.status === "VALID" && e3.stmts[0].type === "VECTOR(3)!inv" && e3.stmts[0].root.kids[1].op === "SINVVEC",
      "scale_inv_vec VALID (got " + e3.status + " " + (e3.stmts[0] ? e3.stmts[0].type : "") + (e3.errors[0] ? " " + e3.errors[0].code : "") + ")");
    const e4 = tokenize("q = inv_mat(m22)", { varTypes: envT });
    ok(e4.status === "VALID" && e4.stmts[0].type === "MATRIX(2,2)!inv?nz",
      "inv_mat square+verified VALID (got " + e4.status + " " + (e4.stmts[0] ? e4.stmts[0].type : "") + (e4.errors[0] ? " " + e4.errors[0].code : "") + ")");
    const e4b = tokenize("q = inv_mat(m23)", { varTypes: envT });
    ok(e4b.status === "INVALID" && e4b.errors[0] && e4b.errors[0].code === "ERR_NON_SQUARE_INV",
      "non-square -> ERR_NON_SQUARE_INV (got " + e4b.status + " " + (e4b.errors[0] ? e4b.errors[0].code : "") + ")");
    const e4c = tokenize("q = inv_mat(m22u)", { varTypes: envT });
    ok(e4c.status === "INVALID" && e4c.errors[0] && e4c.errors[0].code === "ERR_SINGULAR_OR_UNVERIFIED_INV",
      "unverified invertible -> ERR_SINGULAR_OR_UNVERIFIED_INV (got " + e4c.status + " " + (e4c.errors[0] ? e4c.errors[0].code : "") + ")");
    const e4d = tokenize("q = inv_mat(m)", { varTypes: envT });
    ok(e4d.status === "INVALID" && e4d.errors[0] && e4d.errors[0].code === "ERR_NON_SQUARE_INV",
      "unknown shape fails closed at square gate (got " + e4d.status + " " + (e4d.errors[0] ? e4d.errors[0].code : "") + ")");
    const e5 = tokenize("q = scale_inv_mat(2, m22)", { varTypes: envT });
    ok(e5.status === "VALID" && e5.stmts[0].type === "MATRIX(2,2)!inv?nz",
      "scale_inv_mat VALID (got " + e5.status + " " + (e5.stmts[0] ? e5.stmts[0].type : "") + (e5.errors[0] ? " " + e5.errors[0].code : "") + ")");
    const e6 = tokenize("q = rot_fwd(r1, v3)", { varTypes: envT });
    const e7 = tokenize("q = rot_inv(r1, v3)", { varTypes: envT });
    ok(e6.status === "VALID" && e6.stmts[0].type === "VECTOR(3)?nz" && e7.status === "VALID" && e7.stmts[0].type === "VECTOR(3)?nz",
      "rot_fwd/rot_inv sandwich VALID with passthrough (got " + e6.status + "/" + e7.status + " " + (e6.stmts[0] ? e6.stmts[0].type : "") + ")");
    const e8 = tokenize("q = rot_fwd(w, v3)", { varTypes: envT });
    ok(e8.status === "INVALID" && e8.errors[0] && e8.errors[0].code === "ERR_NOT_A_ROTOR",
      "non-rotor operator -> ERR_NOT_A_ROTOR (got " + e8.status + " " + (e8.errors[0] ? e8.errors[0].code : "") + ")");
    const e9 = tokenize("q = rot_fwd(r1, k_A)", { varTypes: envT });
    ok(e9.status === "INVALID" && e9.errors[0] && e9.errors[0].code === "ERR_DOMAIN_MISMATCH",
      "rotor over SCALAR rejected (got " + e9.status + " " + (e9.errors[0] ? e9.errors[0].code : "") + ")");
    // Deprecated session-40 spellings alias the canonical core (lower canonically).
    const eA = tokenize("q = T_pw_div(2, v3)", { varTypes: envT });
    ok(eA.status === "VALID" && eA.stmts[0].ascii === "q = div_pw(2, v3)",
      "T_pw_div aliases div_pw (got " + eA.status + " " + (eA.stmts[0] ? eA.stmts[0].ascii : "") + ")");
    const eB = tokenize("q = rotor_fwd(r1, v3)", { varTypes: envT });
    ok(eB.status === "VALID" && eB.stmts[0].ascii === "q = rot_fwd(r1, v3)",
      "rotor_fwd aliases rot_fwd (got " + eB.status + " " + (eB.stmts[0] ? eB.stmts[0].ascii : "") + ")");
    // 25: shape conflicts degrade to unknown + sideline a note (ruling h) —
    // still VALID, shapes kept aside for a later analysis pass.
    const envS = { v3: "VECTOR(3)", v4: "VECTOR(4)" };
    const s1 = tokenize("q = v3 + v4", { varTypes: envS });
    ok(s1.status === "VALID" && s1.stmts[0].type === "VECTOR" && s1.shapeNotes.length === 1 &&
      s1.shapeNotes[0].rule === "add" && s1.shapeNotes[0].leftShape.join(",") === "3" &&
      s1.shapeNotes[0].rightShape.join(",") === "4",
      "VECTOR(3)+VECTOR(4) VALID unknown-shape + 1 sidelined note (got " + s1.status + " " + (s1.stmts[0] ? s1.stmts[0].type : "") + " notes=" + s1.shapeNotes.length + ")");
    const s2 = tokenize("q = v3 * v4", { varTypes: envS });
    ok(s2.status === "VALID" && s2.stmts[0].type === "VECTOR" && s2.shapeNotes.length === 1 &&
      s2.shapeNotes[0].rule === "mul",
      "VECTOR(3)*VECTOR(4) VALID unknown-shape + 1 sidelined note (got " + s2.status + " notes=" + s2.shapeNotes.length + ")");
    const s3 = tokenize("q = v3 + v3", { varTypes: envS });
    ok(s3.status === "VALID" && s3.stmts[0].type === "VECTOR(3)" && s3.shapeNotes.length === 0,
      "VECTOR(3)+VECTOR(3) keeps shape, no note (got " + s3.status + " " + (s3.stmts[0] ? s3.stmts[0].type : "") + " notes=" + s3.shapeNotes.length + ")");
    // 24: determinism bit-identical.
    const d1 = JSON.stringify(tokenize(DEMO_PROGRAM, { varTypes: DEMO_ENV }));
    const d2 = JSON.stringify(tokenize(DEMO_PROGRAM, { varTypes: DEMO_ENV }));
    ok(d1 === d2, "pipeline determinism bit-identical (" + d1.length + " chars)");
    return { pass: checks.every((c) => c.slice(0, 2) === "ok"), checks };
  }

  const CODES = ["ERR_UNBOUND_SYMBOL", "ERR_ARITY_MISMATCH", "ERR_DOMAIN_MISMATCH",
    "ERR_CONV_CONFLICT", "ERR_ASSERT_FAILED", "ERR_AMBIGUOUS_TENSOR_DIV",
    "ERR_ZERO_DIV_RISK", "ERR_SHAPE_MISMATCH", "ERR_NULL_VECTOR_INV",
    "ERR_NON_SQUARE_INV", "ERR_SINGULAR_OR_UNVERIFIED_INV", "ERR_NOT_A_ROTOR",
    "ERR_SYNTAX", "ERR_UNEXPECTED_CHAR_DOT", "ERR_RESERVED_TOKEN_COLON"];
  window.FirstAI = window.FirstAI || {};
  window.FirstAI.dettok = { lex, classOf, parseTokenDefs, serializeTokenDefs, makeSymTable,
    bind, parseProgram, tokenize, formatTokens, formatTree, lower,
    validFork, validMerge, selfTest, DEFAULT_DEFS_TEXT, defaultSyms,
    DEMO_ENV, DEMO_PROGRAM, CONVS, CODES,
    TYPES: ["SCALAR", "VECTOR", "MATRIX", "TENSOR", "ROTOR", "GRAPH", "DIST", "BOOL"] };
})();
