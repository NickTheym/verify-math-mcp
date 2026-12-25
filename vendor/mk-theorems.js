// mk-theorems.js — extracted from mk-colony.js (E502 split for headroom): the equational theorem lab
// (term/axiom primitives, rewrite search, scout sampling/mutation, lemma rules, relational queries).
// mk-colony.js imports and re-exports these names, so mk-colony-panel.js and window.stringColony are unchanged.

// ==== inlined from src/tools/equational-kernel.js (E357 consolidation; imports resolved to locals/imports above) ====
// Equational logic: instantiate an axiom, in either direction, under a term context.
// A chain composes these equalities; the empty chain is reflexivity.
export const symbol = /^[A-Za-z][A-Za-z0-9_]{0,31}$/;
export const variable = /^\?[A-Za-z][A-Za-z0-9_]{0,31}$/;
export const termKey = JSON.stringify;
export const isVar = (t) => typeof t === 'string' && variable.test(t);
export const termSize = (t) => Array.isArray(t) ? 1 + t.slice(1).reduce((n, a) => n + termSize(a), 0) : 1;
export const record = (x) => x && (Object.getPrototypeOf(x) === Object.prototype || Object.getPrototypeOf(x) === null);
export const need = (condition, message) => { if (!condition) throw new Error(message); };

export function readTerm(t, signature) {
  let nodes = 0;
  const walk = (a, depth) => {
    need(++nodes <= 96 && depth <= 20, 'Term exceeds size or depth limit');
    if (isVar(a)) return a;
    if (typeof a === 'string') {
      need(Object.hasOwn(signature, a) && signature[a] === 0, 'Undeclared constant: ' + a);
      return a;
    }
    need(Array.isArray(a) && typeof a[0] === 'string' && Object.hasOwn(signature, a[0]) &&
      signature[a[0]] > 0 && a.length === 1 + signature[a[0]], 'Unknown operator or wrong arity');
    return [a[0], ...Array.from(a.slice(1), (child) => walk(child, depth + 1))];
  };
  return walk(t, 0);
}

export function readEquation(eq, signature) {
  need(Array.isArray(eq) && eq.length === 2, 'An equation must contain exactly two terms');
  return [readTerm(eq[0], signature), readTerm(eq[1], signature)];
}

export function readTheory(raw) {
  need(record(raw) && typeof raw.name === 'string' && symbol.test(raw.name), 'Theory needs a short identifier as its name');
  need(record(raw.signature), 'Theory needs a signature mapping symbol names to arities');
  const names = Object.keys(raw.signature).sort();
  need(names.length <= 48, 'At most 48 symbols per theory'); // E668: raised 24->48 so the expanded Elements lab theory (46 species keys; E668) can intern — validation only, every pre-existing theory reads byte-identically
  const signature = Object.fromEntries(names.map((k) => {
    const n = raw.signature[k];
    need(symbol.test(k) && Number.isInteger(n) && n >= 0 && n <= 4, 'Invalid symbol or arity: ' + k);
    return [k, n];
  }));
  need(Array.isArray(raw.axioms) && raw.axioms.length <= 32, 'Theory needs an axiom array (up to 32 equations)'); // E668: raised 24->32 for the same reason (Elements carries 27 axioms)
  return { name: raw.name, signature, axioms: Array.from(raw.axioms, (a) => readEquation(a, signature)) };
}

export function canonicalKey(v) { // E642 canonical identity: object key order irrelevant; array order (axiom indices, term structure) preserved
  if (Array.isArray(v)) return '[' + v.map(canonicalKey).join(',') + ']';
  if (v && typeof v === 'object') return '{' + Object.keys(v).sort().map((k) => JSON.stringify(k) + ':' + canonicalKey(v[k])).join(',') + '}';
  return JSON.stringify(v);
}
export function theoryKey(t) { // E642: identity of the normalized theory (readTheory sorts the signature); raw-canonical fallback for legacy/malformed stored theories
  try { return canonicalKey(readTheory(t)); } catch (e) { return canonicalKey(t); }
}

export function variables(t, out = new Set()) {
  if (isVar(t)) out.add(t);
  if (Array.isArray(t)) for (const a of t.slice(1)) variables(a, out);
  return out;
}

export function match(pattern, term, env) {
  if (isVar(pattern)) {
    if (!Object.hasOwn(env, pattern)) { env[pattern] = term; return true; }
    return termKey(env[pattern]) === termKey(term);
  }
  if (!Array.isArray(pattern)) return pattern === term;
  if (!Array.isArray(term) || pattern[0] !== term[0] || pattern.length !== term.length) return false;
  for (let i = 1; i < pattern.length; i++) if (!match(pattern[i], term[i], env)) return false;
  return true;
}

export function substitute(t, env) {
  return isVar(t) ? env[t] : Array.isArray(t) ? [t[0], ...t.slice(1).map((a) => substitute(a, env))] : t;
}

export function subterm(t, path) {
  for (const i of path) {
    need(Array.isArray(t) && Number.isInteger(i) && i >= 0 && i < t.length - 1, 'Invalid rewrite path');
    t = t[i + 1];
  }
  return t;
}

export function replaceAt(t, path, value, depth = 0) {
  if (depth === path.length) return value;
  const copy = t.slice(), i = path[depth] + 1;
  copy[i] = replaceAt(t[i], path, value, depth + 1);
  return copy;
}

// Only the caller's goal and theory define the statement. The certificate supplies moves, not premises.
export function checkEquationProof(theory, goal, certificate) {
  try {
    const ctx = readTheory(theory), [left, right] = readEquation(goal, ctx.signature);
    need(record(certificate) && certificate.rule === 'equational/v1' &&
      Array.isArray(certificate.steps) && certificate.steps.length <= 128, 'Missing or malformed equational certificate');
    let current = left;
    for (const step of certificate.steps) {
      need(record(step) && Number.isInteger(step.axiom) && Object.hasOwn(ctx.axioms, step.axiom) &&
        typeof step.reverse === 'boolean' && Array.isArray(step.path) && step.path.length <= 20 && record(step.subst), 'Malformed rewrite step');
      const pair = ctx.axioms[step.axiom], from = pair[+step.reverse], to = pair[1 - +step.reverse];
      const vars = variables(from, variables(to)), keys = Object.keys(step.subst);
      need(keys.length === vars.size && keys.every((v) => vars.has(v)), 'Substitution does not match axiom variables');
      const env = Object.fromEntries(keys.map((k) => [k, readTerm(step.subst[k], ctx.signature)]));
      need(termKey(subterm(current, step.path)) === termKey(substitute(from, env)), 'Axiom instance does not match the selected subterm');
      current = readTerm(replaceAt(current, step.path, substitute(to, env)), ctx.signature);
    }
    need(termKey(current) === termKey(right), 'Certificate ends at the wrong term');
    return { confirm: true, detail: certificate.steps.length + ' axiom rewrites replayed' };
  } catch (e) { return { confirm: false, detail: e.message }; }
}

export function equationKey(eq) {
  const normalize = (pair) => {
    const vars = new Map();
    const rename = (t) => {
      if (!isVar(t)) return Array.isArray(t) ? [t[0], ...t.slice(1).map(rename)] : t;
      if (!vars.has(t)) vars.set(t, '?' + vars.size);
      return vars.get(t);
    };
    return termKey(pair.map(rename));
  };
  return [normalize(eq), normalize([eq[1], eq[0]])].sort()[0];
}

export function formatTerm(t) {
  return Array.isArray(t) ? t[0] + '(' + t.slice(1).map(formatTerm).join(', ') + ')' : t;
}

export function formatEquation([a, b]) { return formatTerm(a) + ' = ' + formatTerm(b); }

// ==== inlined from src/tools/theorem-search.js (E357 consolidation; imports resolved to locals/imports above) ====
export const MAX_NODES = 512, MAX_DEPTH = 16, MAX_JOBS = 64; // E498: cap stays 64 (suite drain semantics rely on it); relational-similarity jobs queue cap-exempt to +16 instead (see enqueue) — full archival/pruning of terminal jobs remains future work

export function* positions(t, path = []) {
  yield [t, path];
  if (Array.isArray(t)) for (let i = 1; i < t.length; i++) yield* positions(t[i], [...path, i - 1]);
}

export function rulesFor(theory) {
  return theory.axioms.flatMap((pair, axiom) => [false, true].map((reverse) => {
    const [from, to] = reverse ? [pair[1], pair[0]] : pair;
    return { from, to, axiom, reverse, vars: [...variables(from, variables(to))] };
  }));
}

export function* bindings(env, missing, pool, i = 0) {
  if (i === missing.length) { yield { ...env }; return; }
  for (const t of pool) { env[missing[i]] = t; yield* bindings(env, missing, pool, i + 1); }
  delete env[missing[i]];
}

export function* moves(theory, nodes, current, pool, reducing = false) {
  const oldKey = termKey(current), oldSize = termSize(current);
  const seen = new Set([oldKey]);
  let considered = 0;
  for (const [sub, path] of positions(current)) for (const { from, to, axiom, reverse, vars } of nodes) {
    const env = Object.create(null);
    if ((reducing && isVar(from)) || !match(from, sub, env)) continue;
    const missing = vars.filter((v) => !Object.hasOwn(env, v));
    if (missing.length && (reducing || !pool.length)) continue;
    for (const subst of bindings(env, missing, pool)) {
      if (++considered > 768) return;
      const t = replaceAt(current, path, substitute(to, subst));
      const size = termSize(t);
      if (size > 96 || reducing && size > oldSize) continue;
      const key = termKey(t);
      if (seen.has(key) || reducing && size === oldSize && key >= oldKey) continue;
      try { readTerm(t, theory.signature); } catch { continue; }
      seen.add(key);
      yield { t, key, step: { axiom, reverse, path, subst } };
    }
  }
}

export function distance(a, b) {
  if (!Array.isArray(a) || !Array.isArray(b) || a[0] !== b[0]) return a === b ? 0 : Math.max(termSize(a), termSize(b));
  return a.slice(1).reduce((sum, t, i) => sum + distance(t, b[i + 1]), 0);
}

export function frontierDistance(job) { // E646 frontier-distance meter: minimum distance() from any pending frontier node to the opposite goal side (both directions). Derived on demand from live search state (node priority is not snapshot-persisted, so never read it back); null when the job has no search/frontier
  if (!job || !Array.isArray(job.goal) || !job.search || !Array.isArray(job.search.sides)) return null;
  let best = Infinity;
  for (let s = 0; s < 2; s++) {
    const side = job.search.sides[s];
    if (!side || !Array.isArray(side.nodes)) continue;
    const opp = job.goal[1 - s];
    const idxs = (side.pending && side.pending.length) ? side.pending : side.nodes.map((_, i) => i);
    for (const ix of idxs) { const nd = side.nodes[ix]; if (!nd) continue; const d = distance(nd.t, opp); if (d < best) best = d; if (best === 0) return 0; }
  }
  return Number.isFinite(best) ? best : null;
}

export function start(goal) {
  return { sides: goal.map((t) => ({ nodes: [{ t, parent: -1, depth: 0, priority: 0 }], pending: [0], index: { [termKey(t)]: 0 } })), count: 0 };
}

export function chain(side, i) {
  const steps = [];
  for (; i > 0; i = side.nodes[i].parent) steps.push(side.nodes[i].step);
  return steps.reverse();
}

export function packSearch(sr) { // E510 snapshot-only frontier packing v1 (nodes [term,parent,step?]); E644 hash-consing v2 (p:2): every distinct subterm stored once in a shared table (leaf string | [head,...childRefs]); node terms and subst terms become table refs, so replaceAt-shared subtrees across the whole frontier collapse to single entries. Depth/priority/index rebuilt exactly on decode (as v1); live state never packed or mutated.
  if (!sr || !Array.isArray(sr.sides)) return sr;
  const table = [], byKey = new Map(), byObj = new Map();
  const intern = (t) => {
    if (t && typeof t === 'object' && byObj.has(t)) return byObj.get(t);
    let ref, key;
    if (Array.isArray(t)) {
      const childRefs = t.slice(1).map(intern);
      key = JSON.stringify([t[0], childRefs]);
      if (byKey.has(key)) ref = byKey.get(key); else { ref = table.length; table.push([t[0], ...childRefs]); byKey.set(key, ref); }
    } else {
      key = JSON.stringify(t);
      if (byKey.has(key)) ref = byKey.get(key); else { ref = table.length; table.push(t); byKey.set(key, ref); }
    }
    if (t && typeof t === 'object') byObj.set(t, ref);
    return ref;
  };
  const packSide = (side) => [(side.nodes || []).map((nd) => [intern(nd.t), nd.parent, nd.step ? [nd.step.axiom, nd.step.reverse ? 1 : 0, nd.step.path, Object.entries(nd.step.subst || {}).map(([v, tv]) => [v, intern(tv)])] : null]), (side.pending || []).slice()];
  return { p: 2, c: sr.count, s: [packSide(sr.sides[0]), packSide(sr.sides[1])], t: table };
}
export function unpackSearch(pk, goal) { // E510 exact inverse of packSearch v1; E644 also decodes v2 (p:2) hash-consed tables with memoized decode (shared refs share term objects — kernel terms are immutable, replaceAt/substitute copy on write): root priority 0, other priorities recomputed by the advance() formula, index rebuilt from node terms in push order
  const table = pk.p === 2 && Array.isArray(pk.t) ? pk.t : null;
  const memo = new Map();
  const decode = (ref) => {
    if (memo.has(ref)) return memo.get(ref);
    const e = table[ref];
    const term = typeof e === 'string' ? e : [e[0], ...e.slice(1).map(decode)];
    memo.set(ref, term);
    return term;
  };
  const unSide = (packed, sIdx) => {
    const nodes = [], index = {};
    packed[0].forEach(([tRef, parent, step], i) => {
      const t = table ? decode(tRef) : tRef;
      const nd = { t, parent };
      if (step) nd.step = { axiom: step[0], reverse: !!step[1], path: step[2], subst: Object.fromEntries(table ? step[3].map(([v, r]) => [v, decode(r)]) : step[3]) };
      nd.depth = parent < 0 ? 0 : nodes[parent].depth + 1;
      nd.priority = parent < 0 ? 0 : nd.depth * 2 + distance(t, goal[1 - sIdx]) + termSize(t) * 0.25;
      nodes.push(nd); index[termKey(t)] = i;
    });
    return { nodes, pending: packed[1].slice(), index };
  };
  return { sides: [unSide(pk.s[0], 0), unSide(pk.s[1], 1)], count: pk.c };
}
export function snapshotTheorems(state) { // E510 snapshot copy of theorem state with packed searches (v2 hash-consed since E644; v1-packed inputs pass through); live state is never packed or mutated
  if (!state || !Array.isArray(state.jobs)) return state;
  const pj = (j) => (j && j.search && j.search.p !== 1 && j.search.p !== 2 ? { ...j, search: packSearch(j.search) } : j);
  const out = { ...state, jobs: state.jobs.map(pj) }; delete out._bndCache; delete out._lemmaUtilCache; /* E657 transient citation-component cache never rides snapshots (recomputed on demand; a sig collision after restore would misclassify boundaries); E736 transient utility cache stripped the same way */
  if (Array.isArray(state.archive)) out.archive = state.archive.map(pj);
  return out;
}
export function restoreSnapshotTheorems(state) { // E510 unpack packed searches in place after snapshot restore (v1 and E644 v2; legacy plain searches untouched)
  if (!state) return state;
  const uj = (j) => { if (j && j.search && (j.search.p === 1 || j.search.p === 2) && Array.isArray(j.goal)) j.search = unpackSearch(j.search, j.goal); };
  (state.jobs || []).forEach(uj); (state.archive || []).forEach(uj);
  return state;
}
export function advance(theory, job, rules = rulesFor(theory), accept = () => true) {
  const { goal, search } = job;
  if (termKey(goal[0]) === termKey(goal[1])) return [];
  const [a, b] = search.sides;
  const startingSide = search.count++ % 2;
  const dir = search.sides[startingSide].pending.length ? startingSide : 1 - startingSide;
  const side = search.sides[dir], opposite = search.sides[1 - dir];
  if (!side.pending.length) { job.status = 'unproved'; return; }
  let best = 0;
  for (let i = 1; i < side.pending.length; i++) if (side.nodes[side.pending[i]].priority < side.nodes[side.pending[best]].priority) best = i;
  const [parent] = side.pending.splice(best, 1), item = side.nodes[parent];
  const pool = [...new Map([...positions(goal[0]), ...positions(goal[1]), ...positions(item.t)]
    .sort(([x], [y]) => termSize(x) - termSize(y)).map(([t]) => [termKey(t), t])).values()].slice(0, 6);
  for (const { t, key, step } of moves(theory, rules, item.t, pool)) {
    if (Object.hasOwn(side.index, key)) continue;
    const meeting = opposite.index[key], depth = item.depth + 1;
    if (meeting !== undefined) {
      const own = [...chain(side, parent), step], other = chain(opposite, meeting);
      const [left, right] = dir === 0 ? [own, other] : [other, own];
      const candidate = [...left, ...right.reverse().map((s) => ({ ...s, reverse: !s.reverse }))];
      if (accept(candidate)) return candidate;
    }
    if (side.nodes.length >= MAX_NODES || depth >= MAX_DEPTH) continue;
    const i = side.nodes.length;
    side.index[key] = i;
    side.nodes.push({ t, parent, step, depth, priority: depth * 2 + distance(t, goal[1 - dir]) + termSize(t) * 0.25 });
    side.pending.push(i);
  }
  if (!a.pending.length && !b.pending.length) job.status = 'unproved';
}

export const THEOREM_EXAMPLES = {
  monoid: { name: 'Monoid', signature: { mul: 2, e: 0 }, axioms: [
    [['mul', ['mul', '?x', '?y'], '?z'], ['mul', '?x', ['mul', '?y', '?z']]],
    [['mul', 'e', '?x'], '?x'], [['mul', '?x', 'e'], '?x'],
  ] },
  unary: { name: 'UnaryArithmetic', signature: { add: 2, succ: 1, zero: 0 }, axioms: [
    [['add', 'zero', '?y'], '?y'], [['add', ['succ', '?x'], '?y'], ['succ', ['add', '?x', '?y']]],
  ] },
  group: { name: 'Group', signature: { mul: 2, inv: 1, e: 0 }, axioms: [
    [['mul', ['mul', '?x', '?y'], '?z'], ['mul', '?x', ['mul', '?y', '?z']]],
    [['mul', 'e', '?x'], '?x'], [['mul', '?x', 'e'], '?x'],
    [['mul', ['inv', '?x'], '?x'], 'e'], [['mul', '?x', ['inv', '?x']], 'e'],
  ] },
  clifford: { name: 'Clifford', signature: { gp: 2, rev: 1, neg: 1, gr2: 1, e: 0 }, axioms: [ // E527 native Clifford theory: free geometric-product algebra with reversion anti-automorphism (rev is NOT an inverse here — E527 item 3 separation), grade negation, and grade-2 projection (E528 grade axioms included from inception so snapshots intern one stable theory). Kernel numeric checks (grade-rotor/spacetime) verify the intended Cl semantics independently
    [['gp', ['gp', '?x', '?y'], '?z'], ['gp', '?x', ['gp', '?y', '?z']]],
    [['gp', 'e', '?x'], '?x'], [['gp', '?x', 'e'], '?x'],
    [['rev', ['rev', '?x']], '?x'],
    [['rev', ['gp', '?x', '?y']], ['gp', ['rev', '?y'], ['rev', '?x']]],
    [['neg', ['neg', '?x']], '?x'],
    [['gp', ['neg', '?x'], '?y'], ['neg', ['gp', '?x', '?y']]],
    [['gp', '?x', ['neg', '?y']], ['neg', ['gp', '?x', '?y']]],
    [['rev', ['neg', '?x']], ['neg', ['rev', '?x']]],
    [['gr2', ['gr2', '?x']], ['gr2', '?x']],
    [['gr2', ['rev', '?x']], ['rev', ['gr2', '?x']]],
    [['gr2', ['gp', ['gp', '?x', '?y'], ['gp', ['rev', '?y'], ['rev', '?x']]]], ['gp', ['gp', '?x', '?y'], ['gp', ['rev', '?y'], ['rev', '?x']]]],
  ] },
  spacetime: { name: 'SpacetimeWords', signature: { gp: 2, rev: 1, neg: 1, du: 1, e: 0 }, axioms: [ // E530 split-signature (Cl(1,3)-flavoured) words: Clifford core plus Hodge-style dual operator du with du(du(x)) = neg(x) and du commuting with rev (intended-model identities in single-sort form — Clifford-algebra Hodge/rev laws, witnessed by kernel Cl(1,3) numeric checks on grade-dependent signs (shadow role pricing them, E698/E701))
    [['gp', ['gp', '?x', '?y'], '?z'], ['gp', '?x', ['gp', '?y', '?z']]],
    [['gp', 'e', '?x'], '?x'], [['gp', '?x', 'e'], '?x'],
    [['rev', ['rev', '?x']], '?x'],
    [['rev', ['gp', '?x', '?y']], ['gp', ['rev', '?y'], ['rev', '?x']]],
    [['neg', ['neg', '?x']], '?x'],
    [['gp', ['neg', '?x'], '?y'], ['neg', ['gp', '?x', '?y']]],
    [['gp', '?x', ['neg', '?y']], ['neg', ['gp', '?x', '?y']]],
    [['rev', ['neg', '?x']], ['neg', ['rev', '?x']]],
    [['du', ['du', '?x']], ['neg', '?x']],
    [['du', ['rev', '?x']], ['rev', ['du', '?x']]],
  ] },
  parity: { name: 'Parity', signature: { add: 2, neg: 1, diff: 2, zero: 0 }, axioms: [ // E570 characteristic-2 shadow of RelationalDifferences: RD's nine axioms plus neg(x)=x — in char 2, -x=x so neg collapses to identity and diff=add. Sign-blind goals false over Z (the E569 mul->diff torque class, e.g. the live #1030 shape) prove here by plain search (probe: 20 expansions/5 steps; RD exhausts @180 on the same goals); the unquotiented genuine-inverse route remains RD under mul->add. Registers past the bend alongside Clifford/SpacetimeWords (mk-colony cadence builtins).
    [['diff', '?x', '?y'], ['add', '?x', ['neg', '?y']]],
    [['neg', ['add', '?x', '?y']], ['add', ['neg', '?y'], ['neg', '?x']]],
    [['add', ['add', '?x', '?y'], '?z'], ['add', '?x', ['add', '?y', '?z']]],
    [['add', '?x', '?y'], ['add', '?y', '?x']],
    [['add', '?x', 'zero'], '?x'],
    [['add', 'zero', '?x'], '?x'],
    [['add', '?x', ['neg', '?x']], 'zero'],
    [['add', ['diff', '?x', '?y'], ['diff', '?y', '?z']], ['diff', '?x', '?z']],
    [['add', '?x', ['add', ['neg', '?x'], '?y']], '?y'],
    [['neg', '?x'], '?x'],
  ] },
  reactions: { name: 'Reactions', signature: { mix: 2, nil: 0, ch4: 0, o2: 0, co2: 0, h2o: 0, co: 0, h2: 0, n2: 0, nh3: 0, ch3oh: 0, hcl: 0, cl2: 0 }, axioms: [ // E577 presented-monoid reaction theory (user-approved chemistry-in-the-theorem-lane): species are constants, mix is multiset union (assoc/comm/nil), and each balanced reaction is a ground equation — provable goals are exactly the equational consequences (rearrangements and multi-reaction chains like Hess bookkeeping); atom-unbalanced goals are false here by the same invariant the E576 stoich cell checks. Cross-reaction chains search-hard at plain budgets (probe: reforming+methanol chain exhausts @180) — ladder/lemma routes are the colony's to find. Registers past the bend alongside Parity (mk-colony cadence builtins); fresh colonies byte-identical pre-bend.
    [['mix', ['mix', '?x', '?y'], '?z'], ['mix', '?x', ['mix', '?y', '?z']]],
    [['mix', '?x', '?y'], ['mix', '?y', '?x']],
    [['mix', 'nil', '?x'], '?x'],
    [['mix', '?x', 'nil'], '?x'],
    [['mix', 'ch4', ['mix', 'o2', 'o2']], ['mix', 'co2', ['mix', 'h2o', 'h2o']]],
    [['mix', 'n2', ['mix', 'h2', ['mix', 'h2', 'h2']]], ['mix', 'nh3', 'nh3']],
    [['mix', 'ch4', 'h2o'], ['mix', 'co', ['mix', 'h2', ['mix', 'h2', 'h2']]]],
    [['mix', 'co', ['mix', 'h2', 'h2']], 'ch3oh'],
    [['mix', 'h2', 'cl2'], ['mix', 'hcl', 'hcl']],
  ] },
  pathway: { name: 'Pathway', signature: { mix: 2, nil: 0, ch4: 0, o2: 0, co2: 0, h2o: 0, co: 0, h2: 0, n2: 0, nh3: 0, ch3oh: 0, hcl: 0, cl2: 0 }, axioms: [ // E594 non-commutative pathway theory (deferred item #3 from the E584 shortlist, built after live chain verdicts landed via E587 construction): identical signature and ground reactions to Reactions, minus the comm axiom — an ordered presented monoid where sequence order is load-bearing. Consolidation shapes that need a shuffle first do not exist here: contexts are left/right distinct, pairs compose in fixed order, and only ordered-valid chains (shared intermediate contiguous in sequence) emit (pathwayGoals). pth-swap mix(x,y)=mix(y,x) emits once as the false order-witness. Registers past the bend after Reactions; Reactions itself is untouched.
    [['mix', ['mix', '?x', '?y'], '?z'], ['mix', '?x', ['mix', '?y', '?z']]],
    [['mix', 'nil', '?x'], '?x'],
    [['mix', '?x', 'nil'], '?x'],
    [['mix', 'ch4', ['mix', 'o2', 'o2']], ['mix', 'co2', ['mix', 'h2o', 'h2o']]],
    [['mix', 'n2', ['mix', 'h2', ['mix', 'h2', 'h2']]], ['mix', 'nh3', 'nh3']],
    [['mix', 'ch4', 'h2o'], ['mix', 'co', ['mix', 'h2', ['mix', 'h2', 'h2']]]],
    [['mix', 'co', ['mix', 'h2', 'h2']], 'ch3oh'], // E640 fix: was co+3h2 (H-unbalanced typo since E594, caught by net-count atom audit); now identical to Reactions methanol
    [['mix', 'h2', 'cl2'], ['mix', 'hcl', 'hcl']],
  ] },
  grassmann: { name: 'Grassmann', signature: { wd: 2, neg: 1, zero: 0, g1: 0, g2: 0, g3: 0 }, axioms: [ // E693 monomial wedge algebra (exteriorQ bridge): wedge products of monomials over basis gens g1..g3 with generator anticommutation + self-wedge zero as ground axioms, neg distributing over wd. Scope is the monomial fragment only (no addition op — inhomogeneous Q sums stay corpus-numeric; kernel exterior checks witness the graded signs (shadow role, E698)). Registers past the bend after Pathway.
    [['wd', ['wd', '?x', '?y'], '?z'], ['wd', '?x', ['wd', '?y', '?z']]],
    [['wd', ['neg', '?x'], '?y'], ['neg', ['wd', '?x', '?y']]],
    [['wd', '?x', ['neg', '?y']], ['neg', ['wd', '?x', '?y']]],
    [['neg', ['neg', '?x']], '?x'],
    [['wd', 'g1', 'g1'], 'zero'], [['wd', 'g2', 'g2'], 'zero'], [['wd', 'g3', 'g3'], 'zero'],
    [['wd', 'g1', 'g2'], ['neg', ['wd', 'g2', 'g1']]],
    [['wd', 'g1', 'g3'], ['neg', ['wd', 'g3', 'g1']]],
    [['wd', 'g2', 'g3'], ['neg', ['wd', 'g3', 'g2']]],
    [['wd', 'zero', '?x'], 'zero'], [['wd', '?x', 'zero'], 'zero'], [['neg', 'zero'], 'zero'],
  ] },
  golden: { name: 'Golden', signature: { add: 2, mul: 2, neg: 1, zero: 0, one: 0, phi: 0 }, axioms: [ // E699 lab ring fragment (user: irrationality is equational — x^2=p unsolvable in rationals; phi^2=phi+1 stated axiom-class here): commutative ring core + the golden equation mul(phi,phi)=add(phi,one) as a ground axiom. Lab-loaded like Elements (E652/E694 pattern): deliberately NOT cadence-interned — the bridge lane never interns it (derived targets mint:false); panel bridgeReport passes the def for axiom classification. Rotor tie: golden-angle non-closure is rotor iteration rot(theta)^k, an infinite-order element (conceptMap goldenCheck computes the iterates) — that iteration datum stays numeric/order-theoretic, while the algebraic core stated here is equational. Entered only via lab exploreTheorems/queueTheorem.
    [['add', ['add', '?x', '?y'], '?z'], ['add', '?x', ['add', '?y', '?z']]],
    [['add', '?x', '?y'], ['add', '?y', '?x']],
    [['add', '?x', 'zero'], '?x'],
    [['add', '?x', ['neg', '?x']], 'zero'],
    [['mul', ['mul', '?x', '?y'], '?z'], ['mul', '?x', ['mul', '?y', '?z']]],
    [['mul', '?x', '?y'], ['mul', '?y', '?x']],
    [['mul', '?x', 'one'], '?x'],
    [['mul', '?x', 'zero'], 'zero'],
    [['mul', '?x', ['add', '?y', '?z']], ['add', ['mul', '?x', '?y'], ['mul', '?x', '?z']]],
    [['mul', 'phi', 'phi'], ['add', 'phi', 'one']],
  ] },
  scalars: { name: 'Scalars', signature: { add: 2, mul: 2, neg: 1, inv: 1, sb: 1, wn: 1, zero: 0, one: 0 }, axioms: [ // E708 lab scalar fragment (user canon decision: the scalar sort as a one-sorted equational theory — sorts in this engine are signature discipline, variables range over scalar terms): commutative-ring core with totalized inv (mul(x,inv(x))=one; inv(0) is a junk value, stated scope — reciprocal identities are priced for nonzero scalars by the intended model) + boost sb with composition law mul(sb(x),sb(y))=sb(add(x,y)) (the flowCompose parameterised core, formerly UNBRIDGED) + winding wn additive over products with wn(inv(x))=neg(wn(x)) (laps add under composition, orientation reversal negates). Lab-loaded like Golden (E699 pattern): deliberately NOT cadence-interned — bridge lane never interns it, derived targets mint:false, panel bridgeReport passes the def for axiom classification. Gauss-Bonnet stays kernel-numeric (E700: its sum needs a list/census sort, a different datum) and betti ranks stay census counts (UNBRIDGED).
    [['add', ['add', '?x', '?y'], '?z'], ['add', '?x', ['add', '?y', '?z']]],
    [['add', '?x', '?y'], ['add', '?y', '?x']],
    [['add', '?x', 'zero'], '?x'],
    [['add', '?x', ['neg', '?x']], 'zero'],
    [['mul', ['mul', '?x', '?y'], '?z'], ['mul', '?x', ['mul', '?y', '?z']]],
    [['mul', '?x', '?y'], ['mul', '?y', '?x']],
    [['mul', '?x', 'one'], '?x'],
    [['mul', '?x', 'zero'], 'zero'],
    [['mul', '?x', ['add', '?y', '?z']], ['add', ['mul', '?x', '?y'], ['mul', '?x', '?z']]],
    [['mul', '?x', ['inv', '?x']], 'one'],
    [['mul', ['sb', '?x'], ['sb', '?y']], ['sb', ['add', '?x', '?y']]],
    [['sb', 'zero'], 'one'],
    [['wn', ['mul', '?x', '?y']], ['add', ['wn', '?x'], ['wn', '?y']]],
    [['wn', 'one'], 'zero'],
    [['wn', ['inv', '?x']], ['neg', ['wn', '?x']]],
  ] },
  oddgrade: { name: 'OddGrade', signature: { wd: 2, neg: 1, zero: 0, o1: 0, o2: 0, o3: 0 }, axioms: [ // E708 lab odd-grade fragment (user canon decision: variables range over ODD elements by declaration, so nilpotence wd(?x,?x)=zero and anticommutativity wd(?x,?y)=neg(wd(?y,?x)) are universal axioms HERE — the gr-self-var universal form in its correct sort. Scope honesty: inhomogeneous elements (1+v) are not in this sort and do not self-wedge to zero; the Grassmann monomial fragment (E693) keeps ground-only axioms so its 86 register entries keep their canon — this sibling theory changes no Grassmann axiom. Lab-loaded like Golden: NOT cadence-interned, derived targets mint:false, panel passes the def for axiom classification.
    [['wd', ['wd', '?x', '?y'], '?z'], ['wd', '?x', ['wd', '?y', '?z']]],
    [['wd', '?x', '?x'], 'zero'],
    [['wd', '?x', '?y'], ['neg', ['wd', '?y', '?x']]],
    [['wd', 'zero', '?x'], 'zero'],
    [['wd', '?x', 'zero'], 'zero'],
    [['neg', ['neg', '?x']], '?x'],
    [['wd', ['neg', '?x'], '?y'], ['neg', ['wd', '?x', '?y']]],
    [['wd', '?x', ['neg', '?y']], ['neg', ['wd', '?x', '?y']]],
    [['neg', 'zero'], 'zero'],
  ] },
  boundary: { name: 'Boundary', signature: { add: 2, neg: 1, bd: 1, zero: 0 }, axioms: [ // E714 lab chain fragment (corpus identity tied in as an ordinary colony theorem): variables range over CHAINS by declaration, so boundary-of-boundary bd(bd(?x))=zero is an axiom HERE — the boundarySquared incidence identity (conceptMap checks.boundarySquared: tetrahedron B2·B1=0 exact) in its correct sort, parallel to OddGrade nilpotence (E708). bd linear over chain addition/negation and bd(zero)=zero are definitional of the boundary operator on chains. Scope honesty: specific incidence matrices (which faces bound which edges) are finite configurations priced by the corpus exact checks (homology/brst/boundarySquared cells); this theory states the operator identity they all price. Lab-loaded like Golden: NOT cadence-interned, derived targets mint:false, panel passes the def for axiom classification. Semicircle kinship: endpoint cancellation at the joins is bd-square geometrically; the Spin refinement (two half-turns = neg at 2π) needs a spinor half-angle constant no signature carries — signature gap, priced by the semicircle check.
    [['add', ['add', '?x', '?y'], '?z'], ['add', '?x', ['add', '?y', '?z']]],
    [['add', '?x', '?y'], ['add', '?y', '?x']],
    [['add', '?x', 'zero'], '?x'],
    [['add', '?x', ['neg', '?x']], 'zero'],
    [['neg', ['neg', '?x']], '?x'],
    [['neg', 'zero'], 'zero'],
    [['bd', ['add', '?x', '?y']], ['add', ['bd', '?x'], ['bd', '?y']]],
    [['bd', ['neg', '?x']], ['neg', ['bd', '?x']]],
    [['bd', 'zero'], 'zero'],
    [['bd', ['bd', '?x']], 'zero'],
  ] },
  silt: { name: 'Silt', signature: { mix: 2, add: 2, neg: 1, par: 1, nil: 0, zero: 0, r1: 0, r2: 0 }, axioms: [ // E717 lab syntax theory (user: use silt as a syntax, rhyming with the library): mix is the silt-accumulation syntax (Pathway core: ordered routes deposit, no cancellation), add/neg the toggle algebra (Parity core: neg collapses to identity, toggles cancel in pairs), and par the toggle map pi stated as a homomorphism axiom par(mix(?x,?y)) = add(par(?x),par(?y)) with par(nil)=zero. Variables range over routes-and-toggles in one sort by declaration (the E708 lab pattern). Scope honesty: sigma itself (integer deposit counts) is not equational — mix terms ARE the deposits (accumulation is the syntax), par is their mod-2 shadow (conceptMap parityRoute checks sigma/pi over all 255 route words E715/E716); the universal backtrack-deletion form par(mix(x,mix(x,y)))=par(y) exhausts plain @400 in-lab (probe E717) and is NOT filed — needs a ladder/assist, future work. Lab-loaded like Boundary/Golden: NOT cadence-interned, derived targets mint:false, panel passes the def for axiom classification. Silt kinship: E020 capture is mix-side accumulation skew, E021 ratchet is deposits persisting where par reads zero (silentVar below); colony cond deposits (E446) are the same integer-lift mechanic in the body.
    [['mix', ['mix', '?x', '?y'], '?z'], ['mix', '?x', ['mix', '?y', '?z']]],
    [['mix', '?x', 'nil'], '?x'],
    [['mix', 'nil', '?x'], '?x'],
    [['add', ['add', '?x', '?y'], '?z'], ['add', '?x', ['add', '?y', '?z']]],
    [['add', '?x', '?y'], ['add', '?y', '?x']],
    [['add', '?x', 'zero'], '?x'],
    [['add', '?x', ['neg', '?x']], 'zero'],
    [['neg', '?x'], '?x'],
    [['par', ['mix', '?x', '?y']], ['add', ['par', '?x'], ['par', '?y']]],
    [['par', 'nil'], 'zero'],
  ] },
  wordparity: { name: 'WordParity', signature: { mul: 2, inv: 1, add: 2, neg: 1, par: 1, e: 0, zero: 0, r1: 0, r2: 0 }, axioms: [ // E722 lab syntax theory (user: bridge the gap between Parity and GroupWords, given E720 — Parity +152 fresh vs GroupWords +5): mul/inv/e is the GroupWords core (free-word moves, order kept, inverses genuine), add/neg the Parity toggle algebra (neg collapses to identity, toggles cancel in pairs), and par the word-parity map stated as homomorphism axioms par(mul(?x,?y)) = add(par(?x),par(?y)), par(inv(?x)) = neg(par(?x)), par(e) = zero. Variables range over words-and-toggles in one sort by declaration (the E708 lab pattern; Silt E717 sibling for Pathway). Scope honesty: the finite content is priced by conceptMap checks.parityWords (all 1365 words over {a,a^-1,b,b^-1} of length <=5: pi = exponent sums mod 2 is a homomorphism, inverse-invisible in char 2, squares and commutators silent, there-and-back reduces to empty); this theory states the map equationally. The gap it names: GroupWords remembers order, inverses and doubling; Parity forgets all three — wp-square, wp-inv and wp-order are the three forgettings as ordinary lab theorems. Lab-loaded like Silt: NOT cadence-interned, derived targets mint:false. Colony lane kinship: gwParityConjectures translates GroupWords proves into Parity goals by this same mul->add / inv->neg / e->zero renaming, sound because every GroupWords axiom translates to a Parity-provable form.
    [['mul', ['mul', '?x', '?y'], '?z'], ['mul', '?x', ['mul', '?y', '?z']]],
    [['mul', '?x', ['inv', '?x']], 'e'], [['mul', ['inv', '?x'], '?x'], 'e'],
    [['mul', '?x', 'e'], '?x'], [['mul', 'e', '?x'], '?x'],
    [['add', ['add', '?x', '?y'], '?z'], ['add', '?x', ['add', '?y', '?z']]],
    [['add', '?x', '?y'], ['add', '?y', '?x']],
    [['add', '?x', 'zero'], '?x'],
    [['add', '?x', ['neg', '?x']], 'zero'],
    [['neg', '?x'], '?x'],
    [['par', ['mul', '?x', '?y']], ['add', ['par', '?x'], ['par', '?y']]],
    [['par', ['inv', '?x']], ['neg', ['par', '?x']]],
    [['par', 'e'], 'zero'],
  ] },
  catalysis: { name: 'Catalysis', signature: { mix: 2, nil: 0, a: 0, c: 0, ac: 0, p: 0 }, axioms: [ // E732 lab cycle theory (user: build the heartbeat catalyst bridge named at E731): presented monoid of mixtures over substrate/catalyst/bound-complex/product constants with the two cycle reactions as defining relations — bind mix(a,c)=ac (in: substrate meets free catalyst and the bound intermediate forms) and release ac=mix(p,c) (out: product leaves, catalyst regenerated). The net mix(a,c)=mix(p,c) is the regeneration theorem (probe E731: 2 steps using BOTH legs; either leg removed exhausts plain @180 — load-bearing regeneration, the structural opposite of a Reactions spectator which proves with the species deleted, E640/E731). Scope honesty: catalyst-total invariance (free+bound counts) is a counting shadow priced by the chemistryBridge catalysis cell, not an equational statement here; no kinetics, no barrier lowering, no rate claim (the filed limits of the E578 cell carry over). Lab-loaded like Silt/Elements: NOT cadence-interned (bend builtins untouched), derived target mint:false, panel passes the def for axiom classification; scouted exploration offers the cores (E711 pattern).
    [['mix', ['mix', '?x', '?y'], '?z'], ['mix', '?x', ['mix', '?y', '?z']]],
    [['mix', '?x', '?y'], ['mix', '?y', '?x']],
    [['mix', 'nil', '?x'], '?x'],
    [['mix', '?x', 'nil'], '?x'],
    [['mix', 'a', 'c'], 'ac'],
    ['ac', ['mix', 'p', 'c']]] },
  steps: { name: 'Steps', signature: { mul: 2, sw: 1, e: 0, up: 0, dn: 0 }, axioms: [ // E740 lab walk theory (user E739 idea: inversion in Monoid as swapping of peaks and valleys): words over the step constants up/dn read as walks; sw swaps every step in place — the homomorphic candidate (sw(mul(x,y)) = mul(sw(x),sw(y)) is definitional axiom 7) needing no inverses and no subtraction, fitting Monoid's irreversible ethos where reversal/inverse are antihomomorphic and stay out (E739 census). Scope honesty: heights, peaks/valleys at positions, the reflection chain map and winding are positional/numeric shadows priced by conceptMap checks.stepSwap (the homology link: sigma is the reflection phi(h)=-h inducing the chain map phi#, so [sigma w] = -[w] in H1 — signs live in chain coefficients, boundarySquared/bettiToy precedent); this theory states the swap operator equationally over step words. Lab-loaded like Silt/Boundary: NOT cadence-interned, derived target mint:false, panel passes the def for axiom classification; scouted exploration offers the cores (E711 pattern).
    [['mul', ['mul', '?x', '?y'], '?z'], ['mul', '?x', ['mul', '?y', '?z']]],
    [['mul', 'e', '?x'], '?x'],
    [['mul', '?x', 'e'], '?x'],
    [['sw', ['sw', '?x']], '?x'],
    [['sw', 'e'], 'e'],
    [['sw', 'up'], 'dn'],
    [['sw', 'dn'], 'up'],
    [['sw', ['mul', '?x', '?y']], ['mul', ['sw', '?x'], ['sw', '?y']]]]},
  walkchain: { name: 'WalkChain', signature: { mul: 2, sw: 1, ch: 1, add: 2, neg: 1, bd: 1, e: 0, up: 0, dn: 0, zero: 0, a: 0 }, axioms: [ // E742 merged lab (E741 follow-up 2, user-approved: the Steps->Boundary reading): Steps word sort (mul/sw/e/up/dn ax0-7, E740) + Boundary chain sort (add/neg/bd/zero ax8-17, E714) in one signature, read across by ch (WordParity par precedent E722: parityRoute prices positions finitely while par states the operator; here checks.zeroChain/stepSwap price heights/winding while ch states the coefficient reading). ch(mul(x,y))=add(ch x, ch y) ax18 (concatenation maps to chain addition), ch(e)=zero ax19, ch(up)=a ax20 (a = the unit edge chain), ch(dn)=neg(a) ax21, ch(sw(x))=neg(ch(x)) ax22 (reflection phi# coefficient negation). Scope honesty: ch is a HEIGHT-FORGETTING coefficient shadow — a is one undirected unit edge regardless of height (full phi# maps edge h to -edge at -h-1; heights, peaks/valleys and winding stay census in checks.stepSwap/zeroChain, multi-edge incidence stays boundarySquared/bettiToy). Derived wc-backtrack ch(mul(up,dn))=zero: the backtrack word PERSISTS at word level (no mul(up,dn)=e axiom here or in Steps; Silt mix keeps both deposits, E717) while its chain is the Boundary zero object add(a,neg(a)) — E741 mechanism B stated equationally. Toggle-level sibling already filed as silt-silent-var (par(mix(x,x))=zero, E717); this is the integer chain-level form. Lab-loaded like WordParity: NOT cadence-interned, derived targets mint:false, panel passes the def for axiom classification; scouted exploration offers wc-hom (E711 pattern).
    [['mul', ['mul', '?x', '?y'], '?z'], ['mul', '?x', ['mul', '?y', '?z']]],
    [['mul', 'e', '?x'], '?x'],
    [['mul', '?x', 'e'], '?x'],
    [['sw', ['sw', '?x']], '?x'],
    [['sw', 'e'], 'e'],
    [['sw', 'up'], 'dn'],
    [['sw', 'dn'], 'up'],
    [['sw', ['mul', '?x', '?y']], ['mul', ['sw', '?x'], ['sw', '?y']]],
    [['add', ['add', '?x', '?y'], '?z'], ['add', '?x', ['add', '?y', '?z']]],
    [['add', '?x', '?y'], ['add', '?y', '?x']],
    [['add', '?x', 'zero'], '?x'],
    [['add', '?x', ['neg', '?x']], 'zero'],
    [['neg', ['neg', '?x']], '?x'],
    [['neg', 'zero'], 'zero'],
    [['bd', ['add', '?x', '?y']], ['add', ['bd', '?x'], ['bd', '?y']]],
    [['bd', ['neg', '?x']], ['neg', ['bd', '?x']]],
    [['bd', 'zero'], 'zero'],
    [['bd', ['bd', '?x']], 'zero'],
    [['ch', ['mul', '?x', '?y']], ['add', ['ch', '?x'], ['ch', '?y']]],
    [['ch', 'e'], 'zero'],
    [['ch', 'up'], 'a'],
    [['ch', 'dn'], ['neg', 'a']],
    [['ch', ['sw', '?x']], ['neg', ['ch', '?x']]] ]},
  elements: { name: 'Elements', signature: { mix: 2, nil: 0, ch4: 0, o2: 0, co2: 0, h2o: 0, co: 0, h2: 0, n2: 0, nh3: 0, ch3oh: 0, hcl: 0, cl2: 0, fe: 0, fe2o3: 0, c6h12o6: 0, s: 0, so2: 0, h2so4: 0, na: 0, k: 0, ca: 0, mg: 0, zn: 0, cu: 0, al: 0, na1: 0, k1: 0, ca2: 0, mg2: 0, zn2: 0, cu2: 0, al3: 0, fe2: 0, h1: 0, oh: 0, cl1: 0, so4: 0, em: 0, nacl: 0, naoh: 0, cuso4: 0, cao: 0, caoh2: 0, mgo: 0, al2o3: 0 }, axioms: [ // E652 expanded-elements presented monoid (pattern-session follow-up: more elements/chemistry in the reaction lane): Reactions signature plus Fe/S species (7 elements C,H,O,N,Cl,Fe,S), the 5 original ground reactions, and 3 more balanced ones — rust 4Fe+3O2=2Fe2O3, photosynthesis 6CO2+6H2O=C6H12O6+6O2, contact 2SO2+O2+2H2O=2H2SO4 (atom balance checked in clifford-patterns extendedElements). reactionGoals (generic over mix theories) prices it when loaded in the lab; NOT auto-registered in the colony cadence builtins (saved colonies keep their theory library untouched; load it from Theorem Lab examples to use the lane on it). E668: 14 elements (species Z-ordered with the periodic organization in clifford-patterns periodicTable), 15 more ground reactions incl electrochemistry — Daniell cell Zn+Cu2+=Zn2++Cu with Zn/Cu half-reactions through the electron species em, Mg/Cu and Fe/Zn galvanic displacements, Na/K+water, H+/Cl- half-reactions, water electrolysis, chlor-alkali net, CuSO4 electrolysis, MgO/Al2O3 formation, lime hydration (atom+charge balance in clifford-patterns extendedElements; charge is the Q ledger)
    [['mix', ['mix', '?x', '?y'], '?z'], ['mix', '?x', ['mix', '?y', '?z']]],
    [['mix', '?x', '?y'], ['mix', '?y', '?x']],
    [['mix', 'nil', '?x'], '?x'],
    [['mix', '?x', 'nil'], '?x'],
    [['mix', 'ch4', ['mix', 'o2', 'o2']], ['mix', 'co2', ['mix', 'h2o', 'h2o']]],
    [['mix', 'n2', ['mix', 'h2', ['mix', 'h2', 'h2']]], ['mix', 'nh3', 'nh3']],
    [['mix', 'ch4', 'h2o'], ['mix', 'co', ['mix', 'h2', ['mix', 'h2', 'h2']]]],
    [['mix', 'co', ['mix', 'h2', 'h2']], 'ch3oh'],
    [['mix', 'h2', 'cl2'], ['mix', 'hcl', 'hcl']],
    [['mix', ['mix', ['mix', 'fe', 'fe'], 'fe'], ['mix', 'fe', ['mix', 'o2', ['mix', 'o2', 'o2']]]], ['mix', 'fe2o3', 'fe2o3']],
    [["mix","co2",["mix","co2",["mix","co2",["mix","co2",["mix","co2",["mix","co2",["mix","h2o",["mix","h2o",["mix","h2o",["mix","h2o",["mix","h2o","h2o"]]]]]]]]]]],["mix","c6h12o6",["mix","o2",["mix","o2",["mix","o2",["mix","o2",["mix","o2","o2"]]]]]]],
    [['mix', ['mix', 'so2', 'so2'], ['mix', 'o2', ['mix', 'h2o', 'h2o']]], ['mix', 'h2so4', 'h2so4']],
    [['mix','zn','cu2'],['mix','zn2','cu']], // E668 electrochemical + metal reactions (atom+charge balanced; charge ledger Q, electron species em at Q-1)
    ['zn',['mix','zn2',['mix','em','em']]],
    [['mix','cu2',['mix','em','em']],'cu'],
    [['mix','mg','cu2'],['mix','mg2','cu']],
    [['mix','fe2','zn'],['mix','zn2','fe']],
    [['mix','na',['mix','na',['mix','h2o','h2o']]],['mix','na1',['mix','na1',['mix','oh',['mix','oh','h2']]]]],
    [['mix','k',['mix','k',['mix','h2o','h2o']]],['mix','k1',['mix','k1',['mix','oh',['mix','oh','h2']]]]],
    [['mix','h1',['mix','h1',['mix','em','em']]],'h2'],
    [['mix','cl1','cl1'],['mix','cl2',['mix','em','em']]],
    [['mix','h2o','h2o'],['mix','h2',['mix','h2','o2']]],
    [['mix','nacl',['mix','nacl',['mix','h2o','h2o']]],['mix','naoh',['mix','naoh',['mix','h2','cl2']]]],
    [['mix','cuso4',['mix','cuso4',['mix','h2o','h2o']]],['mix','cu',['mix','cu',['mix','h2so4',['mix','h2so4','o2']]]]],
    [['mix','mg',['mix','mg','o2']],['mix','mgo','mgo']],
    [['mix','al',['mix','al',['mix','al',['mix','al',['mix','o2',['mix','o2','o2']]]]]],['mix','al2o3','al2o3']],
    [['mix','cao','h2o'],'caoh2'],
  ] },
};

export const newTheoremState = () => ({ theories: [], jobs: [], archive: [], scouts: [], cursor: 0, nextJobId: 1 }); // E504: archive holds terminal jobs boosted out of the capped working library; nextJobId keeps ids unique across jobs+archive

export function intern(state, raw) {
  const theory = readTheory(raw), key = theoryKey(theory); // E642: canonical identity — register-seeded raw defs and normalized builtins of the same theory intern once (raw JSON.stringify split them on signature key order, phantom duplicates ate the 12-theory limit)
  let index = state.theories.findIndex((t) => theoryKey(t) === key);
  if (index < 0) {
    if (state.theories.length >= 12) throw new Error('Theory limit reached; reset the colony to start a fresh library');
    index = state.theories.push(theory) - 1;
  }
  return index;
}

export function archiveTerminalJobs(state) { // E504: move terminal jobs out of the capped working library into state.archive (nothing is deleted: proved archive jobs remain lemma rules, scout parents, and claims exports). Unproved first (oldest), then proved by lowest lemma utility / longest certificate / oldest, until the library drops to MAX_JOBS-8 or only pending/candidates remain.
  if (!Array.isArray(state.archive)) state.archive = [];
  if (!Array.isArray(state.jobs)) state.jobs = [];
  let moved = 0;
  const terminal = (j) => j.status === 'proved' || j.status === 'unproved' || j.status === 'rejected';
  const unproved = state.jobs.filter((j) => j.status === 'unproved' || j.status === 'rejected').sort((a, b) => a.id - b.id);
  for (const j of unproved) { state.jobs.splice(state.jobs.indexOf(j), 1); state.archive.push(j); moved++; }
  if (state.jobs.length >= MAX_JOBS) {
    const util = lemmaUtility(state);
    const proved = state.jobs.filter((j) => j.status === 'proved').sort((a, b) => {
      const ua = util[a.id] ? (util[a.id].successes * 1000 + util[a.id].uses * 10 + util[a.id].childrenProved * 100) : 0;
      const ub = util[b.id] ? (util[b.id].successes * 1000 + util[b.id].uses * 10 + util[b.id].childrenProved * 100) : 0;
      return ua - ub || ((b.certificate?.steps?.length || 0) - (a.certificate?.steps?.length || 0)) || a.id - b.id;
    });
    for (const j of proved) { if (state.jobs.length < MAX_JOBS - 8) break; state.jobs.splice(state.jobs.indexOf(j), 1); state.archive.push(j); moved++; }
  }
  return moved;
}
export function lemmaUtility(state) { // E505 lineage credit, derived on demand from recorded lineage (no persisted counters to drift): per lemma id {uses, successes, children, childrenProved}. E736 transient sig cache (state._lemmaUtilCache, stripped by snapshotTheorems like _bndCache): utility inputs mutate only when a job queues (total+1), a lemma-candidate stamps lemmaSources (candidate+1, assigned in the same breath), or a job proves (proved+1); retire/archive moves preserve all three counts and every field, so (total|proved|candidate) is an exact signature — and every caller reads the result (only entry() below writes), so sharing the cached object is safe
  let tot736 = 0, proved736 = 0, cand736 = 0;
  const probe736 = (arr) => { for (const j of arr) { tot736++; if (j.status === 'proved') proved736++; else if (j.status === 'candidate') cand736++; } };
  probe736(state.jobs || []); probe736(state.archive || []);
  const sig736 = tot736 + '|' + proved736 + '|' + cand736;
  const cache736 = state._lemmaUtilCache;
  if (cache736 && cache736.sig === sig736 && cache736.u) return cache736.u;
  const util = {};
  const entry = (id) => util[id] || (util[id] = { uses: 0, successes: 0, children: 0, childrenProved: 0 });
  const scan736 = (arr) => { for (const j of arr) {
    if (Array.isArray(j.lemmaSources)) for (const s of j.lemmaSources) { const e = entry(s); e.uses++; if (j.status === 'proved') e.successes++; }
    const p = j.origin && j.origin.parent;
    if (p != null) { const e = entry(p); e.children++; if (j.status === 'proved') e.childrenProved++; }
    if (j.origin && Array.isArray(j.origin.parents)) for (const pp of j.origin.parents) { const e = entry(pp); e.children++; if (j.status === 'proved') e.childrenProved++; } // E507 composed goals credit both parents
    const p2 = j.origin && j.origin.parent2;
    if (p2 != null) { const e = entry(p2); e.children++; if (j.status === 'proved') e.childrenProved++; } // E532 two-hole second parent credited (stamped E516, preserved by the colony queue step, but never read until now)
  } };
  scan736(state.jobs || []); scan736(state.archive || []);
  try { state._lemmaUtilCache = { sig: sig736, u: util }; } catch (e) { }
  return util;
}
export function bndRec(state, cls) { const s2 = stratOf(state); if (!s2.bnd || typeof s2.bnd !== "object") s2.bnd = {}; const k = String(cls || "root"); if (!s2.bnd[k] || typeof s2.bnd[k] !== "object") s2.bnd[k] = { queued: 0, proved: 0 }; return s2.bnd[k]; } // E657 per-boundary-class evidence {queued, proved} in strat (rides snapshots; absent until first marked mint)
function citationComponents(state) { // E657 citation-web components over proved jobs (lemmaSources + origin parent/parents/parent2 edges, same-theory ids — the E634 homologyStats web, localized per job): cached on state._bndCache keyed by proved count (edges change only when a job proves; archive moves do not), transient (stripped by snapshotTheorems)
  const proved = [...state.jobs, ...(state.archive || [])].filter((j) => j.status === 'proved');
  const cache = state._bndCache;
  if (cache && cache.sig === proved.length && cache.compOf instanceof Map) return cache;
  const idx = new Map(proved.map((j, i) => [j.theory + '|' + j.id, i]));
  const adj = proved.map(() => []);
  const seenE = new Set();
  const addE = (x, y) => { if (x === undefined || y === undefined || x === y) return; const k = x < y ? x + '|' + y : y + '|' + x; if (seenE.has(k)) return; seenE.add(k); adj[x].push(y); adj[y].push(x); };
  for (const j of proved) {
    const self = idx.get(j.theory + '|' + j.id);
    if (Array.isArray(j.lemmaSources)) for (const sid of j.lemmaSources) addE(self, idx.get(j.theory + '|' + sid));
    const ps = [];
    if (j.origin && j.origin.parent != null) ps.push(j.origin.parent);
    if (j.origin && Array.isArray(j.origin.parents)) ps.push(...j.origin.parents);
    if (j.origin && j.origin.parent2 != null) ps.push(j.origin.parent2);
    for (const pid of ps) addE(self, idx.get(j.theory + '|' + pid));
  }
  const compOf = new Map(); let beta0 = 0, giantId = -1, giantSz = 0;
  for (let s0 = 0; s0 < proved.length; s0++) {
    if (compOf.has(s0)) continue;
    let sz = 0; const stack = [s0]; compOf.set(s0, beta0);
    while (stack.length) { const u = stack.pop(); sz++; for (const v of adj[u]) if (!compOf.has(v)) { compOf.set(v, beta0); stack.push(v); } }
    if (sz > giantSz) { giantSz = sz; giantId = beta0; }
    beta0++;
  }
  const compByKey = new Map();
  proved.forEach((j, i) => compByKey.set(j.theory + '|' + j.id, compOf.get(i)));
  const out = { sig: proved.length, giantId, compOf: compByKey, beta0 };
  state._bndCache = out;
  return out;
}
export function boundaryClassOf(state, job) { // E657 data-boundary mark for a job about to enter (or already in) the queue: 'cross' = theory-boundary lane (transfer / rd-parity origins — the goal itself crosses a theory sector boundary); else by citation-web component of its proved parents: 'giant' (a parent sits in the web's giant component — interior work), 'shard' (proved parents exist, none in the giant — boundary work whose proof+citation knits components, beta0-reducing), 'root' (no proved parent edge — fresh territory). Structural prior only; strat.bnd counters accumulate the per-class yields.
  const o = (job && job.origin) || {};
  if (o.kind === 'transfer' || o.kind === 'rd-parity' || o.kind === 'gw-parity' || o.kind === 'cl-st') return 'cross';
  const ps = [];
  if (o.parent != null) ps.push(o.parent);
  if (Array.isArray(o.parents)) ps.push(...o.parents);
  if (o.parent2 != null) ps.push(o.parent2);
  if (!ps.length || !job) return 'root';
  const comp = citationComponents(state);
  let any = false;
  for (const pid of ps) { const ci = comp.compOf.get(job.theory + '|' + pid); if (ci !== undefined) { any = true; if (ci === comp.giantId) return 'giant'; } }
  return any ? 'shard' : 'root';
}
export function enqueue(state, theory, goal, origin) {
  if (!Array.isArray(state.archive)) state.archive = []; // E504 legacy-state guard
  const mxId = 1 + Math.max(0, ...state.jobs.map((j) => j.id || 0), ...state.archive.map((j) => j.id || 0)); if (!Number.isInteger(state.nextJobId) || state.nextJobId < mxId) state.nextJobId = mxId; // E504: ids stay unique across jobs+archive and past integrated imports (jobs.length+1 would collide after archival)
  const key = equationKey(goal);
  const existing = [...state.jobs, ...state.archive].find((j) => j.theory === theory && j.key === key &&
    (origin.kind === 'discovered' || termKey(j.goal) === termKey(goal)));
  if (existing) return existing;
  if (origin.kind === 'relational-query') { if (state.jobs.length >= MAX_JOBS + 16) throw new Error('Theorem library is full; reset the colony to start fresh'); } // E498 similarity jobs queue past the cap to a hard ceiling (a mature colony at 64 jobs could otherwise never admit them; scout sampling still gates at MAX_JOBS)
  else if ((origin.kind === 'inverse' || origin.kind === 'absorb' || origin.kind === 'reaction' || origin.kind === 'interaction' || origin.kind === 'pathway' || origin.kind === 'bridge') && origin.rungOverflow) { if (state.jobs.length >= MAX_JOBS + 16) throw new Error('Theorem library is full; reset the colony to start fresh'); } /* E554 rungReady inverse rungs overflow past the ceiling when no sweep-retireable leaf exists to evict (live pass14436: tail tops at att145/depth1 — tiers never fire; bounded by the inverse pending cap + final-form availability, same +16 hard ceiling as relational-query; E560 absorb schema jobs (kind 'absorb') overflow identically so absorption cannot starve at the pinned ceiling; E579 reaction lane (kind 'reaction') overflows identically — live pass9289 audit: reactionQueueStep starved a whole 2000-cycle window behind the pinned ceiling; E586 interaction lane (kind 'interaction') overflows identically; E594 pathway lane (kind 'pathway') overflows identically; E696 bridge lane (kind 'bridge') overflows identically — live seed-64005 pass3703 audit: bridgeQueueStep minted only 2 jobs all life behind the blanket jobs>=MAX_JOBS+12 gate at the pinned ceiling 76) */
  else if (state.jobs.length >= MAX_JOBS) { // E504: free slots by archiving terminal jobs before refusing (previously a full library halted all new goals forever)
    archiveTerminalJobs(state);
    const ceiling = stratOf(state).causalChildren ? MAX_JOBS + 12 : MAX_JOBS; /* E547 past the bend (strat.causalChildren synced >2000 by syncScoutAlloc) enqueue admits to the same MAX_JOBS+12 every cadence queue step and the E541 sampling gate already use — at the flat 64 ceiling the throw silently nullified those steps whenever the library sat all-open (pass9526 audit: mirror-pair-inner unqueued behind 63 pending + 1 candidate); pre-bend colonies keep the exact 64 ceiling */
    if (state.jobs.length >= ceiling) throw new Error('Theorem library is full; reset the colony to start fresh');
  }
  const job = { id: state.nextJobId++, theory, goal, key, origin, status: 'pending', attempts: 0, search: start(goal) };
  state.jobs.push(job);
  noteGenQueued(state, origin && origin.kind); // E514 per-generator queued credit (existing-job returns above record nothing)
  if (stratOf(state).boundaryMark === 1) { const bc = boundaryClassOf(state, job); job.origin = { ...(job.origin || {}), boundary: bc }; bndRec(state, bc).queued++; } /* E657 boundary mark at the admission gate (single mint site for every lane incl. scout sampling): strat.boundaryMark synced past the bend by syncScoutAlloc (theoremBoundaryMark=0 or pre-bend = no stamp, byte-identical legacy origins) */
  return job;
}

export function queueEquation(state, raw, rawGoal, originKind = 'submitted') {
  const theory = readTheory(raw), goal = readEquation(rawGoal, theory.signature);
  return enqueue(state, intern(state, theory), goal, (originKind && typeof originKind === "object") ? { ...originKind } : { kind: originKind }); /* E554 origin objects pass through (inverse rungOverflow flag); string kinds unchanged */
}

export function exploreEquations(state, raw, samples = 120) {
  if (!Number.isInteger(samples) || samples < 1 || samples > 1000) throw new Error('Sample budget must be an integer from 1 to 1000');
  const theory = intern(state, raw), old = state.scouts.find((s) => s.theory === theory);
  if (old) old.remaining = Math.min(1000, old.remaining + samples);
  else state.scouts.push({ theory, remaining: samples, tried: 0, seen: [] });
  return theory;
}

export function sample(theory, state, scout, rng) {
  const pick = (xs) => xs[Math.floor(rng() * xs.length)];
  const names = Object.keys(theory.signature);
  const leaves = ['?x', '?y', '?z', ...names.filter((s) => !theory.signature[s])];
  const ops = names.filter((s) => theory.signature[s]);
  const term = (depth, root = false) => {
    if (!depth || !ops.length || (!root && rng() < 0.55)) return pick(leaves);
    const op = pick(ops);
    return [op, ...Array.from({ length: theory.signature[op] }, () => term(depth - 1))];
  };
  const known = [...state.jobs, ...(state.archive || [])].filter((j) => j.theory === scout.theory && j.status === 'proved'); // E504 archived lemmas remain mutation parents
  let left = term(2 + Math.floor(rng() * 3), true), parent = null, relationalGoal = null, causalRight = null, causalLeft = null;
  if (theory.name === 'RelationalDifferences' && theory.signature.diff === 2 && theory.signature.add === 2) {
    const links = 2 + Math.floor(rng() * 3), points = Array.from({ length: links + 1 }, (_, i) => '?p' + i);
    const edges = [ ['diff', points[0], points[1]], ['diff', points[2], points[0]] ];
    for (let i = 3; i <= links; i++) edges.push(['diff', points[i], points[i - 1]]);
    left = edges.slice(1).reduce((sum, edge) => ['add', sum, edge], edges[0]);
    relationalGoal = [left, ['diff', points[links], points[1]]];
  }
  if (known.length && rng() < 0.25) {
    const util = lemmaUtility(state); const typedFlag = stratOf(state).typedZeros ? 1 : 0; let weights = known.map((kj) => 1 + Math.max(0, lemmaScore(state, kj, util, typedFlag))); // E505 utility-weighted parent pick (weight floor 1 keeps uniform exploration); E517 typed zeros (void bonus/barren penalty) when the colony syncs strat.typedZeros past pass 2000
    if (stratOf(state).parentTemper === 1 && known.length > 1) weights = geoTemperWeights(weights, 0.25); /* E582 past the bend (synced strat.parentTemper): step the utility distribution a quarter-geodesic toward uniform — live pass11724 probe: weights span 1..896, legacy top-parent pick share 9.13% over 2253 known lemmas falls to 3.01% (effective parent pool 488 -> 1379); full midpoint (sqrt weights, 0.8%) measured and rejected as non-subtle. theoremParentTemper=0 restores exact E505 weights */
    const totW = weights.reduce((s2, w) => s2 + w, 0); let roll = rng() * totW, j = known[known.length - 1]; for (let wi = 0; wi < known.length; wi++) { roll -= weights[wi]; if (roll <= 0) { j = known[wi]; break; } }
    if (stratOf(state).causalChildren) { const envAll = Object.fromEntries([...variables(j.goal[0], variables(j.goal[1]))].map((v) => [v, term(2, true)])); causalLeft = substitute(j.goal[0], envAll); causalRight = substitute(j.goal[1], envAll); left = causalLeft; } // E534 causal child: instantiate the WHOLE parent equation; the parent lemma is the middle rewrite step and reducing axiom moves decorate BOTH instances (a ground RHS like 'e' has no reducing moves, so LHS-side moves carry the nontriviality)
    else { const env = Object.fromEntries([...variables(j.goal[0])].map((v) => [v, term(2, true)])); left = substitute(j.goal[0], env); }
    parent = j.id; relationalGoal = null;
  }
  try { readTerm(left, theory.signature); } catch { return; }
  if (!variables(left).size) return;
  const shape = equationKey([left, left]);
  if (scout.seen.includes(shape)) return;
  scout.seen.push(shape);
  if (scout.seen.length > 1000) scout.seen.shift();
  const rules = rulesFor(theory);
  let right = left, reductions = 0;
  if (relationalGoal) { right = relationalGoal[1]; reductions = 2; }
  else if (causalRight) { let lm = 0, rm = 0; for (let k = 0; k < 2; k++) { const nxt = moves(theory, rules, left, [], true).next(); if (nxt.done) break; left = nxt.value.t; lm++; } let r = causalRight; for (let k = 0; k < 2; k++) { const nxt = moves(theory, rules, r, [], true).next(); if (nxt.done) break; r = nxt.value.t; rm++; } if (!lm && !rm) return; right = r; reductions = 1 + lm + rm; if (termKey(left) === termKey(right)) return; } // E534 proof by construction: left <-reverse axiom moves- LHS instance -[parent lemma]-> RHS instance -axiom moves-> right (must move at least once: a bare parent instance is a trivial child)
  else for (; reductions < 12; reductions++) {
    const next = moves(theory, rules, right, [], true).next();
    if (next.done) break;
    right = next.value.t;
  }
  if (reductions < 2 || theory.axioms.some((ax) => equationKey(ax) === equationKey([left, right]))) return;
  // Filter out single contextual axiom instances, even if one side binds extra variables.
  for (const [part, path] of positions(left)) {
    let target;
    try { target = subterm(right, path); } catch { continue; }
    if (termKey(replaceAt(left, path, target)) !== termKey(right)) continue;
    for (const { from, to } of rules) {
      const env = Object.create(null);
      if (match(from, part, env) && match(to, target, env)) return;
    }
  }
  return { goal: [left, right], origin: { kind: 'discovered', sample: scout.tried, parent, ...(causalRight ? { causal: true } : {}) } }; // E534 causal children stamp causal:true (proof by construction via the parent lemma)
}

export function pseqRec(state) { // E659 pattern-sequence evidence inside strat (rides snapshots; lazily created): {tried, minted, coupled, superposed, cancelled, failed, proved, coupledProved, superposedProved, steps, pairs} where pairs tallies adjacent source-pattern interference (kindA>kindB transitions along a minted sequence)
  const s = stratOf(state);
  if (!s.pseq || typeof s.pseq !== 'object') s.pseq = { tried: 0, minted: 0, coupled: 0, superposed: 0, cancelled: 0, failed: 0, proved: 0, coupledProved: 0, superposedProved: 0, steps: 0, pairs: {} };
  if (!s.pseq.pairs || typeof s.pseq.pairs !== 'object') s.pseq.pairs = {};
  if (s.pseq.second === undefined) s.pseq.second = 0; /* E665 second-order mint credit (sequences using a proved patternseq lemma) */
  return s.pseq;
}
export function patternSeqSample(theory, state, scout, rng) { // E659 pattern-sequenced exploration (generation only: goal is a valid consequence by construction, search/checker still decides): instantiate a proved lemma whole (causal-child style), then apply a SEQUENCE of further proved-lemma rewrites to the running term. Interference readout at mint: a step whose position overlaps the previous step's rewritten region is interfering (coupled: the later pattern acts inside the earlier pattern's footprint); disjoint steps are superposed (independent patterns summed on one term); a sequence revisiting a seen term self-cancels and mints nothing (counted). Adjacent source-pattern kinds (origin.kind of each lemma) are tallied in pseq.pairs, so which pattern families constructively chain vs merely superpose is measurable per Dream window. Parents array credits every lemma in the sequence (E657 boundary stamp + E505 lineage ride automatically through enqueue).
  const rec = pseqRec(state); rec.tried++;
  const names = Object.keys(theory.signature);
  const leaves = ['?x', '?y', '?z', ...names.filter((s2) => !theory.signature[s2])];
  const ops = names.filter((s2) => theory.signature[s2]);
  const pick = (xs) => xs[Math.floor(rng() * xs.length)];
  const term = (depth, root = false) => { if (!depth || !ops.length || (!root && rng() < 0.55)) return pick(leaves); const op = pick(ops); return [op, ...Array.from({ length: theory.signature[op] }, () => term(depth - 1))]; };
  const known = [...state.jobs, ...(state.archive || [])].filter((j) => j.theory === scout.theory && j.status === 'proved');
  if (known.length < 2) { rec.failed++; return null; }
  const util = lemmaUtility(state); const typedFlag = stratOf(state).typedZeros ? 1 : 0;
  const patUse = stratOf(state).patternUse === 1; /* E665 patternseq-lemma reuse past the bend (strat.patternUse synced by syncScoutAlloc from theoremPatternUse; off/unset: exact E659 weights and scans, no extra rng draws) */
  const pIdx = patUse ? known.map((kj, i) => i).filter((i) => known[i].origin && known[i].origin.kind === 'patternseq') : [];
  let weights = known.map((kj) => 1 + Math.max(0, lemmaScore(state, kj, util, typedFlag) + (kj.origin && kj.origin.kind === 'composed' ? 3 : 0) + (patUse && kj.origin && kj.origin.kind === 'patternseq' ? 3 : 0))); /* E665: patternseq-origin parents draw the E516 composed floor too (pass4880 audit: 91/93 proved patternseq lemmas had zero recorded uses — the utility loop never reaches them) */
  if (stratOf(state).parentTemper === 1 && known.length > 1) weights = geoTemperWeights(weights, 0.25);
  const pickLemma = () => { const tot = weights.reduce((a, w) => a + w, 0); let roll = rng() * tot; for (let i = 0; i < known.length; i++) { roll -= weights[i]; if (roll <= 0) return known[i]; } return known[known.length - 1]; };
  const pickFrom = (idxs) => { const tot = idxs.reduce((a, i) => a + weights[i], 0); let roll = rng() * tot; for (const i of idxs) { roll -= weights[i]; if (roll <= 0) return known[i]; } return known[idxs[idxs.length - 1]]; };
  const secondOrder = patUse && pIdx.length > 0 && rng() < 0.5; /* E665 second-order sequences of sequences: half of patternUse tries seed whole from a proved patternseq lemma and prefer patternseq steps, so proved interference patterns become the rewrite alphabet */
  const first = secondOrder ? pickFrom(pIdx) : pickLemma();
  const envAll = Object.fromEntries([...variables(first.goal[0], variables(first.goal[1]))].map((v) => [v, term(2, true)]));
  let current = substitute(first.goal[0], envAll);
  const startTerm = current;
  if (!variables(startTerm).size) { rec.failed++; return null; }
  const shape = equationKey([startTerm, startTerm]);
  if (scout.seen.includes(shape)) { rec.failed++; return null; }
  scout.seen.push(shape); if (scout.seen.length > 1000) scout.seen.shift();
  const kindOf = (j) => (j.origin && j.origin.kind) || 'submitted';
  const applied = [{ id: first.id, kind: kindOf(first), path: [] }];
  current = substitute(first.goal[1], envAll);
  const visited = new Set([termKey(startTerm), termKey(current)]);
  let prevPath = null, interact = 0;
  const seqLen = 2 + Math.floor(rng() * 3);
  const isPrefix = (a, b) => a.length <= b.length && a.every((v, i) => v === b[i]);
  for (let step = 1; step < seqLen; step++) {
    let done = false;
    const scanStart = Math.floor(rng() * known.length);
    const pScanStart = secondOrder ? Math.floor(rng() * pIdx.length) : 0;
    for (let att = 0; att < 26 && !done; att++) {
      const L = att === 0 ? (secondOrder ? pickFrom(pIdx) : pickLemma()) : (secondOrder && att <= 13 ? known[pIdx[(pScanStart + att - 1) % pIdx.length]] : known[(scanStart + att) % known.length]); /* E659 step search: first try the utility-weighted pick, then scan distinct proved lemmas from a random offset — on the live pool (thousands of lemmas, weights concentrated) pure weighted retries mostly miss, the scan finds a matching pattern whenever one exists. E665 second-order tries scan the patternseq subset first (13 attempts) before the general scan */
      const rev = rng() < 0.5;
      const pat = rev ? L.goal[1] : L.goal[0], rep = rev ? L.goal[0] : L.goal[1];
      const matches = [];
      for (const [sub, path] of positions(current)) { const env = {}; if (match(pat, sub, env)) matches.push({ path, env }); }
      if (!matches.length) continue;
      let mpool = matches;
      if (stratOf(state).pseqDisjoint === 1 && prevPath) { const disj = matches.filter((m2) => !(isPrefix(prevPath, m2.path) || isPrefix(m2.path, prevPath))); if (disj.length) mpool = disj; else if (rng() >= 0.25) continue; } /* E684 disjoint-footprint bias past the bend (strat.pseqDisjoint synced by syncScoutAlloc from theoremPseqDisjoint; unset/0 = exact E659 match choice, no extra rng): coupled steps close far less than superposed (E662 census coupled 15/46 = 33% vs superposed 43/55 = 78%; E681 cert medians coupled 6 vs superposed 5), so an interacting match is taken only when this lemma has no disjoint match and then one time in four — the attempt scan otherwise keeps looking for a disjoint pattern, and a sequence whose remaining steps all interact ends short (still mints superposed if >=2 applied) */
      const m = mpool[Math.floor(rng() * mpool.length)];
      const substKeep = (t) => isVar(t) ? (Object.hasOwn(m.env, t) ? m.env[t] : t) : Array.isArray(t) ? [t[0], ...t.slice(1).map(substKeep)] : t;
      const next = replaceAt(current, m.path, substKeep(rep));
      if (termKey(next) === termKey(current)) continue;
      if (prevPath && (isPrefix(prevPath, m.path) || isPrefix(m.path, prevPath))) interact++;
      current = next; prevPath = m.path;
      applied.push({ id: L.id, kind: kindOf(L), path: m.path });
      if (visited.has(termKey(current))) { rec.cancelled++; return null; } // destructive interference: the sequence folds back on itself, nothing to mint
      visited.add(termKey(current)); done = true;
    }
    if (!done) break;
  }
  if (applied.length < 2 || termKey(current) === termKey(startTerm)) { rec.failed++; return null; }
  const goal = [startTerm, current];
  if (termSize(goal[0]) + termSize(goal[1]) > 56) { rec.failed++; return null; }
  try { readTerm(goal[0], theory.signature); readTerm(goal[1], theory.signature); } catch (e) { rec.failed++; return null; }
  const gk = equationKey(goal);
  if (theory.axioms.some((ax) => equationKey(ax) === gk)) { rec.failed++; return null; }
  if ([...state.jobs, ...(state.archive || [])].some((j) => j.theory === scout.theory && (j.key || equationKey(j.goal)) === gk)) { rec.failed++; return null; }
  const klass = interact > 0 ? 'coupled' : 'superposed';
  rec.minted++; rec[klass]++; rec.steps += applied.length;
  if (applied.some((a) => a.kind === 'patternseq')) rec.second = (rec.second || 0) + 1; /* E665 second-order mint credit */
  for (let i = 1; i < applied.length; i++) if (applied[i].kind !== applied[i - 1].kind) { const pk = applied[i - 1].kind + '>' + applied[i].kind; rec.pairs[pk] = (rec.pairs[pk] || 0) + 1; }
  return { goal, origin: { kind: 'patternseq', parents: applied.map((a) => a.id), parent: first.id, seq: applied.length, interact, klass, srcKinds: applied.map((a) => a.kind), ...(applied.some((a) => a.kind === 'patternseq') ? { second: 1 } : {}) } }; /* E686 persist second-order lineage on the job origin itself (E681 screen: register entries carried srcKinds with patternseq parents in 70/206 patternseq proves yet origin.second was set on 0/206 — only the strat.pseq.second counter at mint was ever incremented, so second-order close rates were unmeasurable from the register; the flag mirrors the rec.second condition exactly and rides enqueue/harvest verbatim) */
}
export const theoremWork = (state) => state.jobs.some((j) => j.status === 'pending' || j.status === 'candidate') ||
  state.jobs.length < MAX_JOBS && state.scouts.some((s) => s.remaining > 0);

export function stratOf(state) { // E506 strategy counters on the theorem state (rides snapshots with the theorems object; legacy states init lazily)
  if (!state.strat || typeof state.strat !== "object") state.strat = { plainSteps: 0, plainProved: 0, sweepTries: 0, sweepProved: 0, sweepExp: 0, samples: 0, queued: 0, theory: {} };
  if (!state.strat.theory || typeof state.strat.theory !== "object") state.strat.theory = {};
  if (!state.strat.gen || typeof state.strat.gen !== "object") state.strat.gen = {}; // E514 per-generator-kind evidence {queued, proved} by origin.kind
  return state.strat;
}
export function theorySweepRec(state, theoryIdx) { // E508 per-theory lemma-sweep evidence {tries, proved, exp} inside strat (rides snapshots; lazily created)
  const s = stratOf(state); const k = String(theoryIdx);
  if (!s.theory[k] || typeof s.theory[k] !== "object") s.theory[k] = { tries: 0, proved: 0, exp: 0 };
  return s.theory[k];
}
export function adaptiveLemmaBudget(base, rec, adaptive = 1, windowed = 0) { // E508 evidence tiers: <3 tries or adaptive off returns base exactly (fresh colonies unchanged); barren (>=6 tries, 0 proved) halves; productive (smoothed rate >=0.2) doubles, >=0.08 grows 1.5x; clamped [1,180]. E734 windowed mode (bend colonies only, caller-gated): when windowed and rec.win (last-24 sweep outcomes 0/1, recorded post-bend by recordSweepOutcome) holds >=6 entries the SAME tiers read the window rate (window proves+0.5)/(window len+2) instead of lifetime — a theory whose sweep yield collapses stops holding the doubled budget for hundreds of tries (E733 audit ratchet); <6 window entries, windowed=0, or no win keeps the lifetime tiers EXACTLY
  const b = Math.max(1, Math.min(180, Math.floor(base) || 30));
  if (!adaptive || !rec || !(rec.tries >= 3)) return b;
  if (windowed && Array.isArray(rec.win) && rec.win.length >= 6) { const w = rec.win.slice(-24); const wp = w.reduce((s2, x2) => s2 + (x2 ? 1 : 0), 0); if (!wp) return Math.max(4, Math.floor(b / 2)); const wrate = (wp + 0.5) / (w.length + 2); if (wrate >= 0.2) return Math.min(180, b * 2); if (wrate >= 0.08) return Math.min(180, Math.max(b, Math.floor(b * 1.5))); return b; }
  if (!rec.proved) return rec.tries >= 6 ? Math.max(4, Math.floor(b / 2)) : b;
  const rate = (rec.proved + 0.5) / (rec.tries + 2);
  if (rate >= 0.2) return Math.min(180, b * 2);
  if (rate >= 0.08) return Math.min(180, Math.max(b, Math.floor(b * 1.5)));
  return b;
}
export function lemmaScore(state, j, util, typed = 0) { // E517 typed-zero lemma score: base lineage credit (successes*3 + childrenProved*2 + uses), plus typed-zero adjustments when typed: void (no utility record at all — never referenced) earns +1 exploration bonus over a recorded zero; barren (record exists, uses>0, zero successes and zero proved children — taxes paid, nothing bought) takes -1. Placeholder credit stays orthogonal (E516 compose floorBoost). Untyped (typed=0) is exactly the pre-E517 score.
  const u = (util || {})[j.id];
  let s = u ? u.successes * 3 + u.childrenProved * 2 + u.uses : 0;
  if (typed) {
    if (!u) s += 1; // void zero: unexplored
    else if (!u.successes && !u.childrenProved && u.uses > 0) s -= 1; // barren zero: taxed, unpaid
  }
  return s;
}
export function genRec(state, kind) { // E514 per-generator-kind evidence record inside strat (rides snapshots; lazily created)
  const s = stratOf(state); const k = String(kind || "submitted");
  if (!s.gen[k] || typeof s.gen[k] !== "object") s.gen[k] = { queued: 0, proved: 0 };
  return s.gen[k];
}
export function noteGenQueued(state, kind) { genRec(state, kind).queued++; } // E514 single recording site: enqueue
export function noteGenProved(state, job) { genRec(state, job && job.origin && job.origin.kind).proved++; const bc = job && job.origin && job.origin.boundary; if (bc) bndRec(state, bc).proved++; } /* E657 per-boundary-class proved credit (marked jobs only) */ // E514 single recording site: theoremStep candidate confirmation (lemma sweeps land as candidates confirmed there too)
function sgLift(x) { const r2 = x.reduce((s, v) => s + v * v, 0); return [(1 + r2) / (1 - r2), ...x.map((v) => 2 * v / (1 - r2))]; } // E581 hyperboloid lift (Poincaré ball -> X.X=-1), E580 map
function sgLor(A, B) { return -A[0] * B[0] + A.slice(1).reduce((s, v, i) => s + v * B[i + 1], 0); }
function sgDistToBall(p) { const lam = p.slice(1).map((v) => Math.log(v / p[0])); const L = Math.hypot(...lam); if (L < 1e-15) return lam.map(() => 0); const r = Math.tanh(L / 2); return lam.map((v) => v / L * r); }
function sgBallToDist(x) { const n = Math.hypot(...x); const L = n < 1e-15 ? 0 : 2 * Math.atanh(Math.min(n, 1 - 1e-15)); const lam = n < 1e-15 ? x.map(() => 0) : x.map((v) => v / n * L); const ex = [1, ...lam.map((v) => Math.exp(v))]; const s = ex.reduce((a2, b) => a2 + b, 0); return ex.map((v) => v / s); }
function sgGeoStep(a, b, t) { const A = sgLift(a), B = sgLift(b); const d = Math.acosh(Math.max(1, -sgLor(A, B))); if (d < 1e-12) return b.slice(); const sd = Math.sinh(d); const X = A.map((v, i) => (Math.sinh((1 - t) * d) * v + Math.sinh(t * d) * B[i]) / sd); return X.slice(1).map((v) => v / (1 + X[0])); } // geodesic point at fraction t (hyperboloid slerp)
export function geoTemperWeights(weights, t) { // E582 geodesic tempering toward uniform: step fraction t along the geodesic from dist(weights) to the uniform point (origin); t=0 identity, sum and positivity preserved, on-ray so weights scale as w^(1-t) up to normalization (square-root weights at t=0.5)
  const total = weights.reduce((s, v) => s + v, 0);
  if (!(total > 0) || weights.length < 2 || !(t > 0)) return weights.slice();
  const point = sgDistToBall(weights.map((v) => v / total));
  const stepped = sgGeoStep(point, point.map(() => 0), Math.min(1, t));
  return sgBallToDist(stepped).map((v) => v * total);
}
export function scoutWeights(state, scoutList, cycle) { // E513 per-theory scout allocation: weight each eligible scout by its smoothed queued-per-sample rate (1 + 6*rate). Returns null (uniform pick, byte-identical legacy path) unless ALL gates hold: strat.scoutAlloc not 0, cycle > 2000 (the E506 bend gate; fresh colonies keep uniform allocation, preserving suite determinism), >=2 scouts, and every eligible theory has >=15 recorded scout samples (the smoothing prior would otherwise inflate thin evidence). E581: when strat.scoutGeo=1 (synced past the bend, theoremScoutGeo on), the allocation point rides in hyperbolic space (E580 embedding, strat.scoutGeoPoint): each call steps the stored point halfway along the geodesic toward the current E513 target distribution (distance to target halves per call; cold start / arm-set change = exact E513 weights; steady state converges to E513 weights exactly) — allocation navigates evidence instead of jumping to it, passing through more uniform allocations mid-transition (E580 navigation cell). theory pick still draws rng() exactly once.
  const strat = stratOf(state);
  if (strat.scoutAlloc === 0 || !(cycle > 2000) || !scoutList || scoutList.length < 2) return null;
  const recs = scoutList.map((s) => { const r = strat.theory[String(s.theory)]; return r && typeof r === "object" ? r : null; });
  if (recs.some((r) => !r || !(r.samples >= 15))) return null;
  const w = recs.map((r) => 1 + 6 * (((r.queued || 0) + 0.5) / ((r.samples || 0) + 2)));
  if (strat.scoutGeo !== 1) return w; // E581 off/unset: exact E513 weights (fabricated states without the sync stay inert)
  const total = w.reduce((a2, b) => a2 + b, 0);
  const targetBall = sgDistToBall(w.map((v) => v / total));
  const key = scoutList.map((s) => s.theory).join(",");
  const cur = strat.scoutGeoPoint;
  if (!cur || cur.key !== key || !Array.isArray(cur.point) || cur.point.length !== targetBall.length) { strat.scoutGeoPoint = { key, point: targetBall }; return w; } // cold start: exact E513 weights, point seeds at target
  const point = sgGeoStep(cur.point, targetBall, 0.5);
  strat.scoutGeoPoint = { key, point };
  return sgBallToDist(point).map((v) => v * total);
}
export function theoremStep(state, rng, cycle) {
  const turn = state.cursor++;
  const scout = state.jobs.length < (stratOf(state).causalChildren ? MAX_JOBS + 12 : MAX_JOBS) ? state.scouts.filter((s) => s.remaining > 0) : []; // E541 past the bend gate (strat.causalChildren synced >2000) sampling continues while the queue-step generators still admit (MAX_JOBS+12): live queue sat pinned at MAX_JOBS so sample turns silently converted to plain steps and causal generation starved (pass8851 audit: 0 new causal stamps in 427 cycles while direct sample() probes show ~15-20% causal acceptance)
  const open = state.jobs.filter((j) => j.status === 'pending' || j.status === 'candidate');
  if (scout.length && (!open.length || turn % 3 === 0)) {
    const weights = scoutWeights(state, scout, cycle); // E513 learned per-theory scout allocation (null = uniform legacy pick; both paths draw rng() exactly once for the pick)
    let s;
    if (weights) { let pick = rng() * weights.reduce((acc, w) => acc + w, 0); s = scout[scout.length - 1]; for (let wi = 0; wi < scout.length; wi++) { pick -= weights[wi]; if (pick < 0) { s = scout[wi]; break; } } }
    else s = scout[Math.floor(rng() * scout.length)];
    s.remaining--; s.tried++;
    const strat = stratOf(state); strat.samples++; // E506
    const sRec = theorySweepRec(state, s.theory); sRec.samples = (sRec.samples || 0) + 1; // E513 per-theory scout evidence (rides the E508 theory record)
    let result = null; if (stratOf(state).pseqOn === 1 && rng() < 0.8) { result = patternSeqSample(state.theories[s.theory], state, s, rng); if (!result) result = patternSeqSample(state.theories[s.theory], state, s, rng); } /* E659 most exploration is pattern-sequenced past the bend (strat.pseqOn synced by syncScoutAlloc; two pattern tries per routed turn before the legacy fallback keeps most MINTED goals pattern-sequenced too, live-pool mint rate ~0.22 per try; theoremPatternExplore=0 or pre-bend: no rng drawn here, legacy sampling byte-identical) */ if (!result && strat.bridgeExplore === 1) { try { result = bridgeExploreGoal(state, s.theory); } catch (e) { result = null; } } /* E710 bridge targets join exploration (user: bridges should not need to be queued to be looked into): a scout turn where pattern-sequencing mints nothing first looks into the scouted theory's first unqueued bridge core — origin kind bridge + via explore, so harvest credit, gen evidence and bridgeStatus read it exactly like a lane mint — before legacy random sampling; strat.bridgeExplore synced past the bend (theoremBridgeExplore=0 or pre-bend/unset: no call, no rng drawn, legacy sampling byte-identical). The bridge lane keeps the E706 revive and ceiling duties; both paths dedupe any-status so a target mints once per colony and the lane simply finds it pending/proved */ if (!result) result = sample(state.theories[s.theory], state, s, rng);
    const before = state.jobs.length;
    let job = null; try { job = result ? enqueue(state, s.theory, result.goal, result.origin) : null; } catch (e) { job = null; } // E541 the raised sampling gate can meet a full all-pending library (enqueue throws when nothing terminal can archive): skip the sample instead of throwing
    if (job && state.jobs.length > before) { strat.queued++; sRec.queued = (sRec.queued || 0) + 1; } // E506 global credit; E513 per-theory credit
    return { cycle, theory: s.theory, sample: s.tried, status: state.jobs.length > before ? 'conjecture-queued' : 'sample-skipped', ...(job && { id: job.id, goal: job.goal, origin: job.origin }) };
  }
  if (!open.length) return { cycle, status: 'idle' };
  let j = open[0];
  if (stratOf(state).plainFocus === 1) { const candF = open.find((x) => x.status === 'candidate'); if (candF) j = candF; else { let bestD = Infinity; for (const x of open) { const dd = distance(x.goal[0], x.goal[1]); if (dd < bestD || (dd === bestD && ((x.attempts || 0) > (j.attempts || 0) || ((x.attempts || 0) === (j.attempts || 0) && x.id < j.id)))) { j = x; bestD = dd; } } } } /* E663 plain focus past the bend (strat.plainFocus synced by syncScoutAlloc; theoremPlainFocus=0 or pre-bend: exact legacy open[0] round-robin): live pass3000 audit — queue pinned at 76 (43 patternseq pending), round-robin dilutes to ~1 attempt/job per 76 steps so nothing matures inside a Dream window (+1740 plain steps, +1 prove, samples +3), and max-attempts focus has adverse selection (most-attempted = least tractable; fab sim 300 steps -> 2 disposals 0 proves). Closest goal-side distance first is the cheap static proxy for the E646 frontier meter (dynamic meter costs ~190ms over a 76-job pool, too dear per step): small/close goals resolve in a few serialized steps, freeing slots for sampling; candidates confirm immediately instead of waiting for their rotation turn */
  const theory = state.theories[j.theory];
  if (j.status === 'candidate') {
    const verdict = checkEquationProof(theory, j.goal, j.certificate);
    j.status = verdict.confirm ? 'proved' : 'rejected';
    j.check = { cycle, verdict };
    if (verdict.confirm) { j.provedAt = cycle; if (j.lemmaSources && j.lemmaSources.length) stratOf(state).sweepProved++; else stratOf(state).plainProved++; noteGenProved(state, j); } // E506 strategy credit at confirmation; E514 per-generator credit
    if (verdict.confirm && j.origin && j.origin.kind === 'patternseq') { const pr = pseqRec(state); pr.proved++; if (j.origin.klass === 'coupled' || j.origin.klass === 'superposed') pr[j.origin.klass + 'Proved']++; } /* E659 interference outcome credit: coupled vs superposed sequences closing at different rates is the constructive/destructive readout */
    if ((verdict.confirm || j.status === 'rejected') && state.jobs.length > MAX_JOBS) archiveTerminalJobs(state); /* E548 trim terminal jobs past the working cap the moment a proof lands: since E547 the queue gates and the enqueue ceiling coincide at MAX_JOBS+12, so at the ceiling the gates exit before enqueue and archiveTerminalJobs (only called from enqueue) never ran — a mature library could sit pinned at 76 with proved jobs inside and no new queues admitted; pre-bend jobs never exceed MAX_JOBS so the hook is inert there */
    return { cycle, id: j.id, theory: j.theory, status: j.status, checker: 'checkEquationProof', verdict, goal: j.goal, origin: j.origin, certificate: j.certificate };
  }
  j.attempts++; stratOf(state).plainSteps++; // E506
  const steps = advance(theory, j);
  if (steps) {
    j.certificate = { rule: 'equational/v1', steps };
    j.solvedAt = cycle;
    j.status = 'candidate';
    delete j.search;
  } else if (j.attempts >= 180) {
    j.status = 'unproved';
    delete j.search;
  }
  if (j.status === 'pending') state.jobs.push(...state.jobs.splice(state.jobs.indexOf(j), 1));
  return { cycle, id: j.id, theory: j.theory, status: j.status, expansions: j.attempts, goal: j.goal, origin: j.origin, ...(j.certificate && { certificate: j.certificate }) };
}

export function composeLemmaGoals(state, theoryId, maxOut = 3, floorBoost = 0, typedZeros = 0) { // E507 lemma composition: rewrite one side of proved lemma A by proved lemma B (either orientation, any subterm match) to form a new consequence goal. Generation only -- the checker/search still decides provability; parents are recorded for lineage credit. E516: floorBoost gives composed-origin parents a +3 utility floor (one success-equivalent) so their consequences can chain before earning credit; colony passes it only past pass 2000
  const theory = state.theories[theoryId];
  if (!theory) return [];
  const util = lemmaUtility(state);
  const score = (j) => lemmaScore(state, j, util, typedZeros) + (floorBoost && j.origin && j.origin.kind === 'composed' ? 3 : 0); // E516 floor + E517 typed zeros
  const sortedLemmas = [...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId && j.status === 'proved' && j.certificate && j.certificate.steps && j.certificate.steps.length >= 1 && j.certificate.steps.length <= 12)
    .sort((a, b) => score(b) - score(a) || a.certificate.steps.length - b.certificate.steps.length || a.id - b.id);
  const lemmas = stratOf(state).patternUse === 1 ? (() => { const pseqReserves = sortedLemmas.filter((j) => j.origin && j.origin.kind === 'patternseq').slice(0, 3); const dormantReserves = sortedLemmas.filter((j) => j.certificate.steps.length <= 4 && !(util[j.id] && (util[j.id].successes || util[j.id].uses || util[j.id].childrenProved))).sort((a, b) => a.certificate.steps.length - b.certificate.steps.length || a.id - b.id).slice(0, 2); const reserves = []; for (let rix = 0; rix < Math.max(pseqReserves.length, dormantReserves.length); rix++) { if (pseqReserves[rix]) reserves.push(pseqReserves[rix]); if (dormantReserves[rix]) reserves.push(dormantReserves[rix]); } const pool = [...reserves, ...sortedLemmas.slice(0, 7)]; return pool.filter((j, ix) => pool.indexOf(j) === ix).slice(0, 10); })() : sortedLemmas.slice(0, 10); /* E665 patternUse reserve: up to 3 patternseq-origin lemmas ride the FRONT of the compose pool (production calls maxOut=1, so pool-end reserves never emit first; a reserve A that composes nothing falls through to the leaders anyway); pass4880 audit: best patternseq lemma ranks 87th-980th per theory by lineage score, 0/93 ever cited — utility alone never reaches them; theoremPatternUse=0/unset = exact E507 top-10. E682 dormant-short reserve (user: continue 1+2 of the E681 screen): up to 2 proved lemmas with certificate <=4 steps and zero recorded utility (no util entry, or successes+uses+childrenProved all 0) interleave with the patternseq reserves at the pool front, cert/id deterministic; the E681 screen found 391 cert<=6 lemmas never cited in the whole register while the productive composed parents are cert-2 ancients (#85/#109/#128) — short dormant lemmas are exactly the raw material composition consumes, and utility scoring ranks them last. Pool size stays 10 (reserves + top7 deduped); theoremPatternUse=0/unset = exact legacy top-10 as before; baseline pass-3704 audit counts 532 dormant candidates in RelationalDifferences down to 8 in GroupWords, so every theory has reserve material */
  const seen = new Set([...state.jobs, ...(state.archive || [])].map((j) => j.key || equationKey(j.goal)));
  for (const ax of theory.axioms) seen.add(equationKey(ax));
  const out = [];
  const runPool = (poolX) => { /* E687 pool-widening fallback wrapper: the E507 emission loops below, factored so a zero-emission first pass can retry once with a wider pool (see foot) */
  for (const A of poolX) {
    for (const B of poolX) {
      if (A.id === B.id) continue;
      for (const [pat, rep] of [[B.goal[0], B.goal[1]], [B.goal[1], B.goal[0]]]) {
        for (let side = 0; side < 2; side++) {
          const term = A.goal[side], other = A.goal[1 - side];
          for (const [sub, path] of positions(term)) {
            const env = {};
            if (!match(pat, sub, env)) continue;
            const substKeep = (t) => isVar(t) ? (Object.hasOwn(env, t) ? env[t] : t) : Array.isArray(t) ? [t[0], ...t.slice(1).map(substKeep)] : t; // free vars in the replacement stay free (substitute() would null them)
            const replaced = replaceAt(term, path, substKeep(rep));
            if (termKey(replaced) === termKey(other)) continue;
            const goal = [replaced, other];
            if (termSize(goal[0]) + termSize(goal[1]) > 56) continue;
            try { readTerm(goal[0], theory.signature); readTerm(goal[1], theory.signature); } catch (e) { continue; } // E507 never emit a term-invalid goal
            const gk = equationKey(goal);
            if (seen.has(gk)) continue;
            seen.add(gk);
            out.push({ goal, origin: { kind: 'composed', parents: [A.id, B.id] } });
            if (out.length >= maxOut) return true;
          }
        }
      }
    }
  }
  return out.length >= maxOut;
  };
  runPool(lemmas);
  if (!out.length && stratOf(state).patternUse === 1 && sortedLemmas.length > lemmas.length) runPool(sortedLemmas.slice(0, 30)); /* E687 widening fallback (patternUse bundle, past the bend): when the reserve+top-10 pool emits nothing, retry once over the top-30 by score — pass-3704 probe: SpacetimeWords emits 0 from its top-10 (rev/du involution lemmas whose patterns never match each other into a new goal) but 5 from the top-30 sub-pool, while every other theory emits from the top-10; `seen` is unchanged by an empty first pass so the retry dedupes identically. patternUse unset/0 = exact legacy single-pass behaviour (E507 fabs untouched) */
  return out;
}

// ==== E645 Knuth-Bendix completion lane (goal invention only: every emitted critical pair is an ordinary pending job and must still prove through checkEquationProof — KB normalization never stamps a proof) ====
export function kbCompare(a, b) { // E645 reduction ordering (size-primary, then structural lex): larger term is greater; a path-ordering-lite sufficient for orientation+guarded normalization (termination is enforced by the instantiated-decrease guard in kbNormalize plus a step cap, not by ordering theory)
  if (termKey(a) === termKey(b)) return 0;
  const sa = termSize(a), sb = termSize(b);
  if (sa !== sb) return sa > sb ? 1 : -1;
  const cmp = (x, y) => {
    if (termKey(x) === termKey(y)) return 0;
    const xs = termSize(x), ys = termSize(y);
    if (xs !== ys) return xs > ys ? 1 : -1;
    const xv = isVar(x), yv = isVar(y);
    if (xv || yv) return xv && yv ? (x < y ? -1 : 1) : xv ? -1 : 1;
    if (Array.isArray(x) && Array.isArray(y)) {
      if (x[0] !== y[0]) return x[0] < y[0] ? -1 : 1;
      for (let i = 1; i < x.length; i++) { const c = cmp(x[i], y[i]); if (c) return c; }
      return 0;
    }
    return String(x) < String(y) ? -1 : 1;
  };
  return cmp(a, b);
}

export function kbOrient(eq) { // E645: orient an equation [big, small] under kbCompare; null for trivial (identical) equations
  const [l, r] = eq;
  if (termKey(l) === termKey(r)) return null;
  const c = kbCompare(l, r);
  return c > 0 ? [l, r] : c < 0 ? [r, l] : null;
}

export function unifyTerms(a, b) { // E645 first-order unification (both sides symmetric, occurs check); returns subst or null
  const subst = {};
  const deref = (t) => { while (isVar(t) && Object.hasOwn(subst, t)) t = subst[t]; return t; };
  const occurs = (v, t) => { t = deref(t); if (isVar(t)) return t === v; return Array.isArray(t) ? t.slice(1).some((c) => occurs(v, c)) : false; };
  const uni = (x, y) => {
    x = deref(x); y = deref(y);
    if (isVar(x)) { if (x === y) return true; if (occurs(x, y)) return false; subst[x] = y; return true; }
    if (isVar(y)) { if (occurs(y, x)) return false; subst[y] = x; return true; }
    if (!Array.isArray(x) || !Array.isArray(y) || x[0] !== y[0] || x.length !== y.length) return false;
    for (let i = 1; i < x.length; i++) if (!uni(x[i], y[i])) return false;
    return true;
  };
  return uni(a, b) ? subst : null;
}

export function applyUnifier(t, subst) { // E645 fully resolve a unifier (chains walked); unbound variables stay free
  const walk = (x) => {
    if (isVar(x)) return Object.hasOwn(subst, x) ? walk(subst[x]) : x;
    return Array.isArray(x) ? [x[0], ...x.slice(1).map(walk)] : x;
  };
  return walk(t);
}

export function kbNormalize(rules, term, maxSteps = 120) { // E645: rewrite with oriented rules, applying a rule only when the instantiated lhs exceeds the instantiated rhs under kbCompare (so every step strictly decreases size-then-lex and caps cannot loop the size blow-up orientation trap); rules whose rhs has a variable absent from the matched lhs are skipped (uninstantiable)
  let t = term, steps = 0;
  outer: while (steps < maxSteps) {
    for (const [sub, path] of positions(t)) {
      let applied = false;
      for (const r of rules) {
        const env = {};
        if (!match(r.from, sub, env)) continue;
        const vals = {};
        let ok = true;
        for (const v of variables(r.to)) { if (!Object.hasOwn(env, v)) { ok = false; break; } vals[v] = env[v]; }
        if (!ok) continue;
        const rep = substitute(r.to, vals);
        if (kbCompare(sub, rep) <= 0) continue;
        t = replaceAt(t, path, rep); steps++; applied = true; break;
      }
      if (applied) continue outer;
    }
    break;
  }
  return { t, steps };
}

export function kbConjectures(state, theoryId, maxOut = 3) { // E645 Knuth-Bendix critical pairs: orient the theory axioms plus the top proved lemmas (lemmaScore, short certificates, sane sizes) into a rewrite system, overlap every rule into every other (renaming apart, non-variable positions only, root self-overlap excluded), normalize both descendants, and emit the pairs that do NOT join as new conjectures (smallest first). Joinable pairs are the convergence certificate of the oriented fragment and emit nothing. Goal invention only: conjectures are true equational consequences by construction, but provability is decided by the normal search/checker path like every other lane. Budgets: <=18 rules, <=900 unification attempts, normalizer caps — a lane turn stays in the millisecond-to-tens-of-ms band
  const theory = state.theories[theoryId];
  if (!theory) return [];
  const util = lemmaUtility(state);
  const score = (j) => lemmaScore(state, j, util, 0);
  const lemmas = [...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId && j.status === 'proved' && j.certificate && j.certificate.steps && j.certificate.steps.length >= 1 && j.certificate.steps.length <= 12 && termSize(j.goal[0]) + termSize(j.goal[1]) <= 40)
    .sort((a, b) => score(b) - score(a) || a.certificate.steps.length - b.certificate.steps.length || a.id - b.id).slice(0, 6);
  const eqs = theory.axioms.map((ax, i) => ({ eq: ax, src: 'axiom' + i, parent: null }));
  for (const j of lemmas) eqs.push({ eq: j.goal, src: j.id, parent: j.id });
  const rules = [], ruleKeys = new Set();
  for (const e of eqs) {
    const or = kbOrient(e.eq);
    if (!or || isVar(or[0])) continue; // variable lhs matches everything: useless as a rewrite rule here
    const k = equationKey(or);
    if (ruleKeys.has(k)) continue;
    ruleKeys.add(k);
    rules.push({ from: or[0], to: or[1], src: e.src, parent: e.parent });
    if (rules.length >= 18) break;
  }
  if (!rules.length) return [];
  const seen = new Set([...state.jobs, ...(state.archive || [])].map((j) => j.key || equationKey(j.goal)));
  for (const ax of theory.axioms) seen.add(equationKey(ax));
  const renamePair = (a, b) => { const m = new Map(); const walk = (x) => { if (isVar(x)) { if (!m.has(x)) m.set(x, '?z' + m.size); return m.get(x); } return Array.isArray(x) ? [x[0], ...x.slice(1).map(walk)] : x; }; return [walk(a), walk(b)]; };
  const candidates = [];
  let attempts = 0;
  kbOuter: for (let i = 0; i < rules.length; i++) {
    for (let j = 0; j < rules.length; j++) {
      const r1 = rules[i], r2raw = rules[j];
      const pairs = renamePair(r2raw.from, r2raw.to); // one shared renaming map: from/to variables stay linked, disjoint from r1's
      for (const [sub, path] of positions(r1.from)) {
        if (isVar(sub)) continue; // standard KB: overlaps only at non-variable positions (variable overlaps are subsumed by root overlaps)
        if (i === j && path.length === 0) continue; // trivial self-overlap at the root
        if (++attempts > 900) break kbOuter;
        const sigma = unifyTerms(sub, pairs[0]);
        if (!sigma) continue;
        const termA = applyUnifier(replaceAt(r1.from, path, pairs[1]), sigma);
        const termB = applyUnifier(r1.to, sigma);
        if (termKey(termA) === termKey(termB)) continue;
        const nA = kbNormalize(rules, termA).t, nB = kbNormalize(rules, termB).t;
        if (termKey(nA) === termKey(nB)) continue; // joined: this critical pair certifies local confluence of the oriented fragment, emits nothing
        const goal = [nA, nB];
        if (termSize(goal[0]) + termSize(goal[1]) > 56) continue;
        try { readTerm(goal[0], theory.signature); readTerm(goal[1], theory.signature); } catch (e) { continue; }
        const parents = [...new Set([r1.parent, r2raw.parent].filter((p) => p != null))];
        candidates.push({ goal, parents, rules: [r1.src, r2raw.src], score: termSize(goal[0]) + termSize(goal[1]) });
      }
    }
  }
  candidates.sort((x, y) => x.score - y.score || (termKey(x.goal) < termKey(y.goal) ? -1 : 1));
  const out = [];
  for (const cand of candidates) {
    const k = equationKey(cand.goal);
    if (seen.has(k)) continue;
    seen.add(k);
    out.push({ goal: cand.goal, origin: { kind: 'kb', parents: cand.parents, form: 'critical-pair', rules: cand.rules } });
    if (out.length >= maxOut) break;
  }
  return out;
}

// Compare two fresh frontiers. Shortcuts are search rules, never new axioms.
export function symConjectures(state, theoryId, maxOut = 3, opts = {}) { // E511 symmetry miner: alpha-new conjectures from proved lemmas — variable permutations (all perms for <=4 vars, transpositions above) and one-hole congruence contexts mined from proved goals; deduped vs jobs/archive/axioms by alpha-normalized equationKey, term-validated, size-capped like composition. E516: opts.twoHole additionally mines two-hole congruence contexts (both holes filled from two proved lemmas' sides)
  const theory = state.theories[theoryId];
  if (!theory) return [];
  const util = lemmaUtility(state);
  const score = (j) => lemmaScore(state, j, util, opts.typedZeros ? 1 : 0); // E517 typed zeros
  const proved = [...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId && j.status === 'proved' && j.certificate && j.certificate.steps && j.certificate.steps.length >= 1 && j.certificate.steps.length <= 12)
    .sort((a, b) => score(b) - score(a) || a.certificate.steps.length - b.certificate.steps.length || a.id - b.id);
  if (!proved.length) return [];
  const seen = new Set([...state.jobs, ...(state.archive || [])].map((j) => j.key || equationKey(j.goal)));
  for (const ax of theory.axioms) seen.add(equationKey(ax));
  const out = [];
  const emit = (goal, parent, extra) => {
    if (out.length >= maxOut) return;
    if (termSize(goal[0]) + termSize(goal[1]) > 56) return;
    try { readTerm(goal[0], theory.signature); readTerm(goal[1], theory.signature); } catch (e) { return; }
    const k = equationKey(goal);
    if (seen.has(k)) return;
    seen.add(k);
    out.push({ goal, origin: { kind: 'symmetry', parent, ...(extra || {}) } });
  };
  const perms = (arr) => arr.length <= 1 ? [arr.slice()] : arr.flatMap((v, i) => perms([...arr.slice(0, i), ...arr.slice(i + 1)]).map((p) => [v, ...p]));
  for (const j of proved) {
    if (out.length >= maxOut) break;
    const vars = [...variables(j.goal[0], variables(j.goal[1]))];
    if (vars.length < 2) continue;
    const maps = [];
    if (vars.length <= 4) {
      for (const p of perms(vars)) if (p.some((v, i) => v !== vars[i])) maps.push(Object.fromEntries(vars.map((v, i) => [v, p[i]])));
    } else {
      for (let i = 0; i < vars.length; i++) for (let k2 = i + 1; k2 < vars.length; k2++) maps.push(Object.fromEntries(vars.map((v) => [v, v === vars[i] ? vars[k2] : v === vars[k2] ? vars[i] : v])));
    }
    for (const m of maps) { emit([substitute(j.goal[0], m), substitute(j.goal[1], m)], j.id); if (out.length >= maxOut) break; }
  }
  if (opts.twoHole && out.length < maxOut) { // E516 two-hole congruence contexts: generalize two subterm positions of a proved goal to holes ?h1/?h2 (deeper position replaced first so nested holes work), then fill hole1 from lemma A and hole2 from lemma B (both orientations)
    const ctx2Seen = new Set(), contexts2 = [];
    for (const j of proved.slice(0, 8)) for (const side of j.goal) {
      const pos = [...positions(side)].map(([, p]) => p).filter((p) => p.length); // positions() is a generator: spread before map/filter
      const sideVars = variables(side);
      const h1 = sideVars.has('?h1') ? '?hh1' : '?h1';
      const h2 = (sideVars.has('?h2') || '?h2' === h1) ? '?hh2' : '?h2';
      for (let i = 0; i < pos.length; i++) for (let k = i + 1; k < pos.length; k++) {
        const [pa, pb] = [pos[i], pos[k]];
        const [deep, shallow, hd, hs] = pa.length >= pb.length ? [pa, pb, h1, h2] : [pb, pa, h2, h1];
        const ctx = replaceAt(replaceAt(side, deep, hd), shallow, hs);
        const ck = JSON.stringify(ctx);
        if (ctx2Seen.has(ck)) continue;
        ctx2Seen.add(ck); contexts2.push({ ctx, h1, h2 });
      }
    }
    const fill2 = (entry, s1, s2) => substitute(entry.ctx, Object.fromEntries([...variables(entry.ctx)].map((v) => [v, v === entry.h1 ? s1 : v === entry.h2 ? s2 : v])));
    outer2: for (const A of proved.slice(0, 6)) {
      for (const B of proved.slice(0, 6)) {
        if (A.id === B.id) continue;
        for (const entry of contexts2.slice(0, 40)) {
          emit([fill2(entry, A.goal[0], B.goal[0]), fill2(entry, A.goal[1], B.goal[1])], A.id, { parent2: B.id, twoHole: true });
          if (out.length >= maxOut) break outer2;
          emit([fill2(entry, A.goal[0], B.goal[1]), fill2(entry, A.goal[1], B.goal[0])], A.id, { parent2: B.id, twoHole: true });
          if (out.length >= maxOut) break outer2;
        }
      }
    }
  }
  if (out.length < maxOut) {
    const ctxSeen = new Set(), contexts = [];
    for (const j of proved.slice(0, 8)) for (const side of j.goal) for (const [sub, path] of positions(side)) {
      if (!path.length) continue;
      const ctx = replaceAt(side, path, '?h'), ck = JSON.stringify(ctx);
      if (ctxSeen.has(ck)) continue;
      ctxSeen.add(ck); contexts.push(ctx);
    }
    const fill = (ctx, side) => { const m = {}; for (const v of variables(ctx)) m[v] = v === '?h' ? side : v; return substitute(ctx, m); };
    outerLoop: for (const j of proved.slice(0, 6)) {
      for (const ctx of contexts.slice(0, 40)) {
        emit([fill(ctx, j.goal[0]), fill(ctx, j.goal[1])], j.id);
        if (out.length >= maxOut) break outerLoop;
      }
    }
  }
  return out;
}
export function transferConjectures(state, targetTheoryId, maxOut = 3, opts = {}) { // E512 cross-theory transfer: proved lemmas from sibling theories whose operations all exist in the target signature become conjectures in the target (deduped vs target jobs/archive/axioms; provability still decided by the target checker/search; goals deep-cloned). E517: opts.typedZeros applies typed-zero scoring; E518: opts.mapSignatures adds arity-class signature-mapping translations; E525: opts.rungFirst prioritizes proved rung parents (inverse/rotor/commutator/quaternion) ahead of utility ranking in both passes, holding identity emissions behind mapped rung transfers
  const target = state.theories[targetTheoryId];
  if (!target) return [];
  const targetOps = new Set(Object.keys(target.signature || {}));
  const opsOf = (t, acc) => { if (Array.isArray(t)) { acc.add(t[0]); for (let i = 1; i < t.length; i++) opsOf(t[i], acc); } return acc; };
  const util = lemmaUtility(state);
  const RUNG_KINDS = new Set(['inverse', 'rotor', 'commutator', 'quaternion']); // E525 proved rung parents lead the transfer pool when rungFirst
  const E574_NO_INV_MUL = new Set(['Clifford', 'SpacetimeWords', 'UnaryArithmetic']); // E574: inv-mul* ladder goals are false in these targets (E568 countermodels — rev/du/succ are not inverses); both transfer passes skip inv-mul* sources for them
  const rungBoost = (j) => (opts.rungFirst && j.origin && RUNG_KINDS.has(j.origin.kind)) ? 1 : 0;
  const score = (j) => lemmaScore(state, j, util, opts.typedZeros ? 1 : 0); // E517 typed zeros
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === targetTheoryId).map((j) => j.key || equationKey(j.goal)));
  for (const ax of target.axioms) seen.add(equationKey(ax));
  const cands = [...state.jobs, ...(state.archive || [])].filter((j) => j.theory !== targetTheoryId && j.status === 'proved' && j.certificate && j.certificate.steps && j.certificate.steps.length >= 1 && j.certificate.steps.length <= 12)
    .filter((j) => [...opsOf(j.goal[0], opsOf(j.goal[1], new Set()))].every((op) => targetOps.has(op)))
    .sort((a, b) => rungBoost(b) - rungBoost(a) || score(b) - score(a) || a.certificate.steps.length - b.certificate.steps.length || a.id - b.id);
  const out = [];
  for (const j of cands) {
    if (out.length >= maxOut) break;
    if (typeof j.origin?.form === 'string' && j.origin.form.startsWith('inv-mul') && E574_NO_INV_MUL.has(target.name)) continue; // E574 gate
    const goal = JSON.parse(JSON.stringify(j.goal));
    try { readTerm(goal[0], target.signature); readTerm(goal[1], target.signature); } catch (e) { continue; }
    if (opts.sizeCap && termSize(goal[0]) + termSize(goal[1]) > opts.sizeCap) continue; /* E685 oversize-transfer skip (colony passes 56 past the bend under the bridge bundle): pass-3704 probe found the 3 pending cross goals all monsters (RD diff-nests, a Pathway mix-net) that mint nothing in 180 expansions — candidates rank by source score/cert with no target-goal size term, so the largest-bin sources emit the least searchable goals; existing pending monsters still drain via tiers/cap */
    const k = equationKey(goal);
    if (seen.has(k)) continue;
    seen.add(k);
    out.push({ goal, origin: { kind: 'transfer', parent: j.id, fromTheory: j.theory, ...(j.origin && RUNG_KINDS.has(j.origin.kind) ? { sourceForm: j.origin.form } : {}) } });
  }
  // E568 torque note (pass10471 probe; user direction: note the issue, no domain blacklist):
  // projective arity-only renames preserve term shapes, NOT the algebraic laws of the renamed
  // ops. Inverse/antihomomorphism laws are the sharp case: mapping an inv-mul* ladder goal into
  // a theory whose unary ops are not genuine inverses (Clifford gr2/rev/neg, ST du, UA succ)
  // yields FALSE goals — countermodels (free-word models for Clifford/ST, naturals for UA)
  // falsify every live instance (#893/#1061/#1063/#1067/#1069 pending; #828/#832/#890/#834
  // retired); they retire unproved via sweep tiers. Order/commutation is part of the torque
  // (an antihomomorphism needs reversed factor order), but the decisive missing law is
  // cancellation: gp(x, u(x)) = e has no reason to hold when u is not an inverse. Genuine-
  // inverse targets (Group/GW inv) are unaffected; renames into RD are safe only under
  // mul->add — mul->diff inserts an implicit inverse (diff(x,y)=x*inv(y)) and falsifies
  // likewise (#1030 inv-mul, #1044 rotor-base; Z satisfies all RD axioms, 0 proved diff-maps).
  // E574 supersedes the no-blacklist disposition for inv-mul* emission only (user-approved
  // pass3600): native inverseGoals returns [] for rev-slot theories (Clifford/ST), and both
  // transfer passes above/below skip inv-mul* sources into Clifford/SpacetimeWords/
  // UnaryArithmetic. Already-queued false jobs still drain via tiers/cap; every other
  // mapped form (rotor-base etc.) still emits.
  // E575 (user-approved pass3666) gates the binary rename: mapped emissions into
  // RelationalDifferences whose map sends any binary op to 'diff' are skipped
  // (mul->diff #2011 inv-mul + add->diff #1990 rotor-pair both falsified in Z;
  // 0 proved RD diff-mapped transfers ever; gp->diff retired falsified E569).
  // Parity is exempt: diff=add under neg(x)=x there, and mul->diff / gp->diff /
  // add->diff into Parity are proved (#1915/#1943/#1504). mul->add and gp->add
  // into RD (genuine abelianization) still emit; inv->neg is genuine there.
  // Audited-not-gated: UA rev->succ rotor-pair #2016 is TRUE in naturals
  // (64/64 small cases) — no countermodel, watch only.
  if (opts.mapSignatures && (out.length < maxOut || opts.rungFirst)) { // E518 signature-mapping translation (E525: rungFirst holds identity emissions behind this pass so mapped rung transfers lead): rename source operations to target operations via arity-class injective assignments (capped at 24 per lemma), translating proved sibling lemmas whose ops do not fit by identity. Rigid mappings (full signatures arity-matched bijectively — same dimensions, nothing dropped) are tried before projective ones (target has extra ops of some arity — dimension mismatch; the checker prices the torque by proving or failing). Origin stamps the non-identity rename map and mapKind.
    const idHeld = opts.rungFirst ? out.splice(0, out.length) : null;
    const tgtSig = target.signature || {};
    const byArity = (sig) => { const m = {}; for (const [name, ar] of Object.entries(sig || {})) (m[ar] = m[ar] || []).push(name); return m; };
    const tgtByArity = byArity(tgtSig);
    const injective = (srcNames, dstNames) => { const res = [], used = new Set(), cur = {}; const rec = (i) => { if (res.length >= 24) return; if (i === srcNames.length) { res.push({ ...cur }); return; } for (const d of dstNames) { if (used.has(d)) continue; used.add(d); cur[srcNames[i]] = d; rec(i + 1); delete cur[srcNames[i]]; used.delete(d); } }; rec(0); return res; };
    const rename = (t, map) => typeof t === 'string' ? (map[t] || t) : Array.isArray(t) ? [map[t[0]] || t[0], ...t.slice(1).map((x) => rename(x, map))] : t;
    const allCands = [...state.jobs, ...(state.archive || [])].filter((j) => j.theory !== targetTheoryId && j.status === 'proved' && j.certificate && j.certificate.steps && j.certificate.steps.length >= 1 && j.certificate.steps.length <= 12)
      .sort((a, b) => rungBoost(b) - rungBoost(a) || score(b) - score(a) || a.certificate.steps.length - b.certificate.steps.length || a.id - b.id).slice(0, 12);
    mappedLoop: for (const rigidPass of [true, false]) {
      for (const j of allCands) {
        if (out.length >= maxOut) break mappedLoop;
        if (typeof j.origin?.form === 'string' && j.origin.form.startsWith('inv-mul') && E574_NO_INV_MUL.has(target.name)) continue; // E574 gate
        const srcSig = (state.theories[j.theory] || {}).signature || {};
        const srcByArity = byArity(srcSig);
        const rigid = Object.keys(tgtByArity).every((ar) => (srcByArity[ar] || []).length === (tgtByArity[ar] || []).length) && Object.keys(srcByArity).every((ar) => (tgtByArity[ar] || []).length === (srcByArity[ar] || []).length);
        if (rigid !== rigidPass) continue;
        const goalOps = new Set();
        const walk = (t) => { if (Array.isArray(t)) { goalOps.add(t[0]); for (let i = 1; i < t.length; i++) walk(t[i]); } else if (typeof t === 'string' && Object.hasOwn(srcSig, t)) goalOps.add(t); }; // op heads plus bare constant leaves
        walk(j.goal[0]); walk(j.goal[1]);
        const classes = [...new Set([...goalOps].map((op) => srcSig[op]))];
        if (classes.some((ar) => ar === undefined)) continue;
        let maps = [{}];
        for (const ar of classes) {
          const sNames = [...goalOps].filter((op) => srcSig[op] === ar);
          const tNames = tgtByArity[ar] || [];
          if (sNames.length > tNames.length) { maps = []; break; }
          const per = injective(sNames, tNames);
          const next = [];
          for (const base of maps) for (const p of per) { next.push({ ...base, ...p }); if (next.length >= 24) break; }
          maps = next;
          if (maps.length >= 24) break;
        }
        for (const map of maps) {
          if (out.length >= maxOut) break mappedLoop;
          if (Object.entries(map).every(([a, b]) => a === b)) continue; // identity mapping already emitted above
          if (target.name === 'RelationalDifferences' && Object.values(map).includes('diff')) continue; // E575 gate: binary->diff into RD false (Z falsifies mul->diff #2011 + add->diff #1990; 0 proved RD diff-maps; Parity exempt, diff=add there)
          const goal = [rename(j.goal[0], map), rename(j.goal[1], map)];
          try { readTerm(goal[0], tgtSig); readTerm(goal[1], tgtSig); } catch (e) { continue; }
          if (opts.sizeCap && termSize(goal[0]) + termSize(goal[1]) > opts.sizeCap) continue; /* E685 oversize-transfer skip, mapped pass (same gate as the identity pass above) */
          const k = equationKey(goal);
          if (seen.has(k)) continue;
          seen.add(k);
          out.push({ goal, origin: { kind: 'transfer', parent: j.id, fromTheory: j.theory, map: Object.fromEntries(Object.entries(map).filter(([a, b]) => a !== b)), mapKind: rigid ? 'rigid' : 'projective', ...(j.origin && RUNG_KINDS.has(j.origin.kind) ? { sourceForm: j.origin.form } : {}) } });
        }
      }
    }
    if (idHeld) out.push(...idHeld); // E525 identity emissions resume behind the rung-first mapped transfers
  }
  return opts.rungFirst ? out.slice(0, Math.max(1, maxOut)) : out;
}
export function rdParityConjectures(state, maxOut = 1) { // E632 organic RD->Parity transfer pool: proved RelationalDifferences lemmas whose goal is not yet known in Parity (identical signature add/diff/neg/zero), smallest goal first (fewest source steps, then id), deduped vs target jobs/archive/axioms by equation key; origin {kind:'rd-parity', parent, fromTheory}. Every emitted goal is TRUE in Parity: RD models are exactly the abelian groups (assoc/comm/identity/inverse for add, neg the inverse, diff derived) and Parity adds neg(x)=x, so its models are the exponent-2 abelian groups (F2 vector spaces, diff=add) among them, hence RD-provable implies Parity-provable and only search depth prices emission. Shadow on register 4464 (pool 695 missing shapes): 32/36 sampled proved plain @180 expansions across all size bands (12/12 at goal size<=18 within 4ms; failures exhaust budget, never falsify)
  const srcI = state.theories.findIndex((t) => t.name === 'RelationalDifferences');
  const dstI = state.theories.findIndex((t) => t.name === 'Parity');
  if (srcI < 0 || dstI < 0) return [];
  const target = state.theories[dstI];
  const targetOps = new Set(Object.keys(target.signature || {}));
  const opsOf = (t, acc) => { if (Array.isArray(t)) { acc.add(t[0]); for (let i = 1; i < t.length; i++) opsOf(t[i], acc); } return acc; };
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === dstI).map((j) => j.key || equationKey(j.goal)));
  for (const ax of target.axioms) seen.add(equationKey(ax));
  const gsize = (j) => termSize(j.goal[0]) + termSize(j.goal[1]);
  const cands = [...state.jobs, ...(state.archive || [])].filter((j) => j.theory === srcI && j.status === 'proved' && j.certificate && j.certificate.steps && j.certificate.steps.length >= 1)
    .filter((j) => [...opsOf(j.goal[0], opsOf(j.goal[1], new Set()))].every((op) => targetOps.has(op)))
    .sort((a, b) => gsize(a) - gsize(b) || a.certificate.steps.length - b.certificate.steps.length || a.id - b.id);
  const out = [];
  for (const j of cands) {
    if (out.length >= maxOut) break;
    const goal = JSON.parse(JSON.stringify(j.goal));
    try { readTerm(goal[0], target.signature); readTerm(goal[1], target.signature); } catch (e) { continue; }
    const k = equationKey(goal);
    if (seen.has(k)) continue;
    seen.add(k);
    out.push({ goal, origin: { kind: 'rd-parity', parent: j.id, fromTheory: srcI } });
  }
  return out;
}
export function gwParityConjectures(state, maxOut = 1) { // E722 organic GroupWords->Parity translation pool (user: bridge the gap between Parity and GroupWords, given E720: Parity +152 fresh with zero transfer proves while GroupWords grew by only 5 symmetry variants): proved GroupWords lemmas renamed mul->add, inv->neg, e->zero into Parity conjectures, smallest goal first (then fewest source steps, id), deduped vs Parity jobs/archive/axioms by equation key; origin {kind:'gw-parity', parent, fromTheory}. Every emitted goal is TRUE in Parity: the renaming sends each GroupWords axiom to a Parity-provable form (assoc->assoc; mul(x,inv(x))=e -> add(x,neg(x))=zero, Parity axiom 6; mul(inv(x),x)=e -> add(neg(x),x)=zero by comm+axiom 6; the two identity laws -> the zero laws), and equational proofs commute with renaming, so a GroupWords proof translates step-for-step into a Parity proof of the translated goal — only search depth prices emission, exactly as rdParityConjectures (E632). GroupWords constants (g1..g4) fail Parity readTerm and skip. Pool probe on the 8004 register: 47 GroupWords proves, 25 clean translations missing from Parity entries+axioms (smallest: the E720 symmetry prove #918457 itself). The reverse direction is deliberately NOT emitted: Parity->GroupWords renaming is unsound in general (commutativity and neg(x)=x both fail in free words; 976 of 997 Parity translates are absent from GroupWords, most of them false there) — the checker would price those only as exhaustions. Finite twin: conceptMap checks.parityWords prices the map itself over all 1365 words of length <=5.
  const srcI = state.theories.findIndex((t) => t.name === 'GroupWords');
  const dstI = state.theories.findIndex((t) => t.name === 'Parity');
  if (srcI < 0 || dstI < 0) return [];
  const target = state.theories[dstI];
  const rename = (t) => typeof t === 'string' ? (t === 'e' ? 'zero' : t) : Array.isArray(t) ? [t[0] === 'mul' ? 'add' : t[0] === 'inv' ? 'neg' : t[0], ...t.slice(1).map(rename)] : t;
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === dstI).map((j) => j.key || equationKey(j.goal)));
  for (const ax of target.axioms) seen.add(equationKey(ax));
  const gsize = (j) => termSize(j.goal[0]) + termSize(j.goal[1]);
  const cands = [...state.jobs, ...(state.archive || [])].filter((j) => j.theory === srcI && j.status === 'proved' && j.certificate && j.certificate.steps && j.certificate.steps.length >= 1)
    .sort((a, b) => gsize(a) - gsize(b) || a.certificate.steps.length - b.certificate.steps.length || a.id - b.id);
  const out = [];
  for (const j of cands) {
    if (out.length >= maxOut) break;
    const goal = [rename(j.goal[0]), rename(j.goal[1])];
    try { readTerm(goal[0], target.signature); readTerm(goal[1], target.signature); } catch (e) { continue; }
    const k = equationKey(goal);
    if (seen.has(k)) continue;
    seen.add(k);
    out.push({ goal, origin: { kind: 'gw-parity', parent: j.id, fromTheory: srcI } });
  }
  return out;
}
export function clStConjectures(state, maxOut = 1) { // E723 organic Clifford->SpacetimeWords translation pool (user: put the Clifford identities into the SpacetimeWords register; E720 harvest gave SpacetimeWords 57 fresh proves with zero transfer proves from Clifford, so the generic identity transfer pass does not deliver this pair in practice): proved Clifford lemmas whose goal uses only the shared ops {gp,rev,neg,e} and whose certificate steps use only axioms 0-8, emitted identically (no renaming — the two signatures share those op names) into SpacetimeWords conjectures, smallest goal first (then fewest source steps, id), deduped vs SpacetimeWords jobs/archive/axioms by equation key; origin {kind:'cl-st', parent, fromTheory}. Every emitted goal is TRUE in SpacetimeWords: SpacetimeWords axioms 0-8 are literally Clifford axioms 0-8 (assoc, the two identity laws, rev involution, rev over gp, neg involution, neg through gp on either side, rev through neg), so a Clifford proof using only those steps translates step-for-step — same axiom indices, same substitutions — into a SpacetimeWords proof of the identical goal; only search depth prices emission, exactly as gwParityConjectures (E722) and rdParityConjectures (E632). Goals containing gr2 skip (no gr2 op in SpacetimeWords; readTerm throws) and certificates touching the gr2 axioms 9-11 skip (gr2 idempotence/commute/sandwich have no SpacetimeWords counterpart — du is not gr2: du(du(x))=neg(x), not a projection — so a proof through them need not translate). Pool probe on the 8004 register: 630 Clifford proves, 452 with gr2 in the goal, 178 gr2-free of which all 178 already use only axioms <=8, 44 already present in SpacetimeWords, 134 clean translations missing (smallest are the size-6 two-step forms). The reverse direction (SpacetimeWords du-forms into Clifford) is deliberately NOT emitted: du has no Clifford counterpart and no renaming gr2->du is sound (the du and gr2 axiom sets disagree), exactly the unsound-reverse discipline of E722.
  const srcI = state.theories.findIndex((t) => t.name === 'Clifford');
  const dstI = state.theories.findIndex((t) => t.name === 'SpacetimeWords');
  if (srcI < 0 || dstI < 0) return [];
  const target = state.theories[dstI];
  const targetOps = new Set(Object.keys(target.signature || {}));
  const opsOf = (t, acc) => { if (Array.isArray(t)) { acc.add(t[0]); for (let i = 1; i < t.length; i++) opsOf(t[i], acc); } return acc; };
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === dstI).map((j) => j.key || equationKey(j.goal)));
  for (const ax of target.axioms) seen.add(equationKey(ax));
  const gsize = (j) => termSize(j.goal[0]) + termSize(j.goal[1]);
  const cands = [...state.jobs, ...(state.archive || [])].filter((j) => j.theory === srcI && j.status === 'proved' && j.certificate && j.certificate.steps && j.certificate.steps.length >= 1)
    .filter((j) => j.certificate.steps.every((s) => Number.isInteger(s.axiom) && s.axiom >= 0 && s.axiom <= 8))
    .filter((j) => [...opsOf(j.goal[0], opsOf(j.goal[1], new Set()))].every((op) => targetOps.has(op)))
    .sort((a, b) => gsize(a) - gsize(b) || a.certificate.steps.length - b.certificate.steps.length || a.id - b.id);
  const out = [];
  for (const j of cands) {
    if (out.length >= maxOut) break;
    const goal = JSON.parse(JSON.stringify(j.goal));
    try { readTerm(goal[0], target.signature); readTerm(goal[1], target.signature); } catch (e) { continue; }
    const k = equationKey(goal);
    if (seen.has(k)) continue;
    seen.add(k);
    out.push({ goal, origin: { kind: 'cl-st', parent: j.id, fromTheory: srcI } });
  }
  return out;
}
export function enumerateGoals(state, theoryId, maxOut = 3, maxTotal = 6) { // E515 enumerative small-goal scout: term pairs over {?x,?y}+constants in increasing total-size order (generation order within a size), deduped vs the theory's jobs/archive/axioms by alpha-normalized key; returns the first maxOut unknown goals. Systematic where sample() is random: complete for its size bound (once every pair up to maxTotal is known/tried it returns [] forever for that theory), term-valid by construction. Term lists are built level by level and capped; pair scanning early-exits after maxOut.
  const theory = state.theories[theoryId];
  if (!theory) return [];
  const sig = theory.signature || {};
  const leaves = ['?x', '?y', ...Object.keys(sig).filter((s) => !sig[s])];
  const ops = Object.keys(sig).filter((s) => sig[s] > 0);
  const bySize = [null, leaves];
  let totalTerms = leaves.length;
  const combos = (n, est) => { if (n === 1) return (bySize[est] || []).map((t) => [t]); const r = []; for (let s2 = 1; s2 <= est - (n - 1); s2++) for (const rest of combos(n - 1, est - s2)) for (const t of (bySize[s2] || [])) r.push([t, ...rest]); return r; }; // arity-sized argument tuples with total size est, deterministic order
  for (let size = 2; size <= maxTotal && totalTerms <= 400 && ops.length; size++) {
    const list = [];
    for (const op of ops) for (const args of combos(sig[op], size - 1)) list.push([op, ...args]);
    bySize[size] = list; totalTerms += list.length;
  }
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId).map((j) => j.key || equationKey(j.goal)));
  for (const ax of theory.axioms) seen.add(equationKey(ax));
  const out = [];
  outerLoop: for (let tot = 2; tot <= maxTotal; tot++) {
    for (let sl = 1; sl < tot; sl++) {
      const sr = tot - sl;
      if (!bySize[sl] || !bySize[sr]) continue;
      for (const l of bySize[sl]) {
        for (const r of bySize[sr]) {
          if (termKey(l) === termKey(r)) continue; // trivial identity goal
          const goal = [l, r];
          const k = equationKey(goal);
          if (seen.has(k)) continue;
          seen.add(k);
          out.push({ goal, origin: { kind: 'enumerated', size: tot } });
          if (out.length >= maxOut) break outerLoop;
        }
      }
    }
  }
  return out;
}
export function zeroFormGoals(state, theoryId, maxOut = 3) { // E519 zero-form goals: for each arity-0 constant z of the theory, propose the identity/boundary forms — unary u(z)=z, binary self-bond b(?x,?x)=z, binary zero-closed b(z,z)=z. Deduped vs the theory's jobs/archive/axioms; generation only, the checker prices each form (RD diff(?x,?x)=zero pays 2 steps; Monoid mul(?x,?x)=e is false and exhausts into the archive with receipts)
  const theory = state.theories[theoryId];
  if (!theory) return [];
  const sig = theory.signature || {};
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId).map((j) => j.key || equationKey(j.goal)));
  for (const ax of theory.axioms) seen.add(equationKey(ax));
  const out = [];
  const emit = (goal, zero, form) => {
    if (out.length >= maxOut) return;
    try { readTerm(goal[0], sig); readTerm(goal[1], sig); } catch (e) { return; }
    const k = equationKey(goal);
    if (seen.has(k)) return;
    seen.add(k);
    out.push({ goal, origin: { kind: 'zeroform', zero, form } });
  };
  for (const [name, ar] of Object.entries(sig)) {
    if (ar !== 0) continue;
    const z = name;
    for (const [op, oa] of Object.entries(sig)) if (oa === 1) emit([[op, z], z], z, 'unary-zero');
    for (const [op, oa] of Object.entries(sig)) if (oa === 2) emit([[op, '?x', '?x'], z], z, 'self-bond');
    for (const [op, oa] of Object.entries(sig)) if (oa === 2) emit([[op, z, z], z], z, 'zero-closed');
  }
  return out;
}
export function rotorGoals(state, theoryId, maxOut = 3) { // E520 inductive Clifford (rotor-word) reasoning: sandwich goals S(w,x)=m(m(w,x),u(w)) by induction on word length — rotor-base (identity word), rotor-inverse (length-1 step), rotor-pair (length-2 word with assoc-expanded reverse factor mul(u(s),u(r))), rotor-relative (the relative-rotor pair word mul(u(r),s) with outer factor r — the sandwiched pair that transports without flattening), rotor-triple (length-3), and rotor-conjugate (length-1 sandwich transport of a top proved lemma). Deduped vs jobs/archive/axioms; generation only, the checker prices each rung (Group probes: base 4 steps, inverse 5, pair/relative 3 plain; triple cracked by the lemma sweep citing the pair lemma, conjugate by the sweep citing its parent lemma — the induction step earning its keep). Theories with no inverse/reverse-like unary op (Monoid, UnaryArithmetic) return []: no reversal, no sandwich
  const theory = state.theories[theoryId];
  if (!theory) return [];
  const sig = theory.signature || {};
  const pickOp = (names, arity) => names.find((n) => sig[n] === arity);
  const m = pickOp(['gp', 'mul', 'add', 'diff'], 2), u = pickOp(['inv', 'rev', 'neg'], 1);
  const e = pickOp(['e', 'zero', 'one'], 0) || Object.keys(sig).find((n) => sig[n] === 0);
  if (!m || !u || !e) return [];
  const S = (w, x) => [m, [m, w, x], [u, w]];
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId).map((j) => j.key || equationKey(j.goal)));
  for (const ax of theory.axioms) seen.add(equationKey(ax));
  const out = [];
  const emit = (goal, form, length, parent) => {
    if (out.length >= maxOut) return;
    if (termSize(goal[0]) + termSize(goal[1]) > 56) return;
    try { readTerm(goal[0], sig); readTerm(goal[1], sig); } catch (err) { return; }
    const k = equationKey(goal);
    if (seen.has(k)) return;
    seen.add(k);
    out.push({ goal, origin: { kind: 'rotor', form, length, ...(parent != null ? { parent } : {}) } });
  };
  emit([S(e, '?x'), '?x'], 'rotor-base', 0);
  emit([S([u, '?r'], '?x'), [m, [m, [u, '?r'], '?x'], '?r']], 'rotor-inverse', 1);
  emit([[m, [m, [m, '?r', '?s'], '?x'], [m, [u, '?s'], [u, '?r']]], S('?r', S('?s', '?x'))], 'rotor-pair', 2);
  emit([[m, [m, [m, [u, '?r'], '?s'], '?x'], [m, [u, '?s'], '?r']], [m, [m, [u, '?r'], S('?s', '?x')], '?r']], 'rotor-relative', 2);
  emit([[m, [m, [m, [m, '?r', '?s'], '?t'], '?x'], [m, [m, [u, '?t'], [u, '?s']], [u, '?r']]], S('?r', S('?s', S('?t', '?x')))], 'rotor-triple', 3);
  if (out.length < maxOut) { // conjugate transport: the length-1 sandwich applied to a top proved lemma (transport along one rotor, inductively composable via the pair/triple rungs)
    const util = lemmaUtility(state);
    const proved = [...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId && j.status === 'proved' && j.certificate && j.certificate.steps && j.certificate.steps.length >= 1 && j.certificate.steps.length <= 12).sort((x2, y2) => lemmaScore(state, y2, util, 0) - lemmaScore(state, x2, util, 0) || x2.certificate.steps.length - y2.certificate.steps.length || x2.id - y2.id);
    for (const j of proved.slice(0, 3)) {
      if (variables(j.goal[0], variables(j.goal[1])).has('?r')) continue; // ?r is the sandwich word variable; skip lemmas already using it
      emit([S('?r', JSON.parse(JSON.stringify(j.goal[0]))), S('?r', JSON.parse(JSON.stringify(j.goal[1])))], 'rotor-conjugate', 1, j.id);
      if (out.length >= maxOut) break;
    }
  }
  return out;
}
export function commutatorGoals(state, theoryId, maxOut = 3) { // E521 commutator (Lie-bracket) dynamics: the antisymmetrized-product combination comm(a,b)=m(m(a,b),m(u(b),u(a))) — in Clifford terms the bivector commutator (grade-rotor E009: pure bivector result; fractal-phyllo E035f: (gp(q,dq)-gp(dq,q))/2 = (0, vq x vdq), i.e. cross-product/quaternion-commutator dynamics). Forms: comm-self (comm(?x,?x)=e, the [X,X]=0 self-bond), comm-antisym (comm(?r,?s)=u(comm(?s,?r))), comm-vanish (comm(?r,?s)=e — the abelian shadow: true in RelationalDifferences where every bracket collapses to zero, false in Group), comm-conjugate (sandwich transport of the bracket S(?t,comm(?r,?s))=comm(S(?t,?r),S(?t,?s)), conjugation as Lie automorphism). Deduped vs jobs/archive/axioms; the checker prices each form per framework (probes: RD self/vanish 2 steps, antisym/conjugate 6; Group self 5 steps, antisym/conjugate true but frontier-unproved at current search budget — they need the inv(mul) distribution plain search cannot assemble — vanish false). Theories without an inverse/reverse-like unary op (Monoid, UnaryArithmetic) return []
  const theory = state.theories[theoryId];
  if (!theory) return [];
  const sig = theory.signature || {};
  const pickOp = (names, arity) => names.find((n) => sig[n] === arity);
  const m = pickOp(['gp', 'mul', 'add', 'diff'], 2), u = pickOp(['inv', 'rev', 'neg'], 1);
  const e = pickOp(['e', 'zero', 'one'], 0) || Object.keys(sig).find((n) => sig[n] === 0);
  if (!m || !u || !e) return [];
  const comm = (x, y2) => [m, [m, x, y2], [m, [u, y2], [u, x]]];
  const S = (w, x) => [m, [m, w, x], [u, w]];
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId).map((j) => j.key || equationKey(j.goal)));
  for (const ax of theory.axioms) seen.add(equationKey(ax));
  const out = [];
  const emit = (goal, form) => {
    if (out.length >= maxOut) return;
    if (termSize(goal[0]) + termSize(goal[1]) > 56) return;
    try { readTerm(goal[0], sig); readTerm(goal[1], sig); } catch (err) { return; }
    const k = equationKey(goal);
    if (seen.has(k)) return;
    seen.add(k);
    out.push({ goal, origin: { kind: 'commutator', form } });
  };
  emit([comm('?x', '?x'), e], 'comm-self');
  emit([comm('?r', '?s'), [u, comm('?s', '?r')]], 'comm-antisym');
  emit([comm('?r', '?s'), e], 'comm-vanish');
  emit([S('?t', comm('?r', '?s')), comm(S('?t', '?r'), S('?t', '?s'))], 'comm-conjugate');
  return out;
}
export function inverseGoals(state, theoryId, maxOut = 3) { // E522 inverse-distribution ladder: inv(mul(r,s))=mul(inv(s),inv(r)) is true in every group-like theory but plain search cannot assemble it (180 attempts exhausted; even lemma sweeps citing the helper products fail directly at budget 180). The ladder emits stepping stones in dependency order so each rung is cracked citing the previous: inv-mul-helper (mul(mul(r,s),mul(u(s),u(r)))=e, assoc/cancel only), inv-mul-insert (u(mul(r,s)) = mul(u(mul(r,s)), helperLHS) — replace the helper subterm by e via the helper lemma), inv-mul-cancel (mul(u(mul(r,s)), helperLHS)=mul(u(s),u(r)), assoc + inverse-cancel), inv-mul (the distribution itself, two lemma steps insert+cancel), then the length-3 repeats inv-mul3-helper/insert/cancel/inv-mul3 (E526 adds the length-4 repeat). Deduped vs jobs/archive/axioms (RelationalDifferences already has neg(add) as an axiom, so its insert/cancel rungs still emit but inv-mul dedupes); origin {kind:'inverse', form, length}. Theories without an inverse/reverse-like unary op (Monoid, UnaryArithmetic) return []. Probes (Group): helper 5 steps plain, insert 6 via sweep citing helper, cancel 3 plain, inv-mul 9 via sweep citing insert+cancel; length-3 chain needs budget-180 sweeps (helper3 10 citing helper2, insert3 11 citing helper3, cancel3 3 plain, inv-mul3 14 citing insert3+cancel3); with inv-mul in the library the E521 comm-antisym and comm-conjugate forms also crack by sweep (12 steps each, citing the helper) — the frontier E521 filed is closed by this ladder; E526 adds the length-4 repeat (reverse factor in true inverse order inv u, inv t, inv s, inv r; helper4/insert4/dist4 crack by budget-180 sweeps citing the length-2 lemmas, cancel4 plain)
  const theory = state.theories[theoryId];
  if (!theory) return [];
  const sig = theory.signature || {};
  const pickOp = (names, arity) => names.find((n) => sig[n] === arity);
  const m = pickOp(['gp', 'mul', 'add', 'diff'], 2), u = pickOp(['inv', 'rev', 'neg'], 1);
  const e = pickOp(['e', 'zero', 'one'], 0) || Object.keys(sig).find((n) => sig[n] === 0);
  if (!m || !u || !e) return [];
  if (u === 'rev') return []; // E574 gate: rev-slot theories (Clifford, SpacetimeWords) have no gp(x, rev x) = e cancellation law — the E568 countermodel falsifies every inv-mul* ladder goal with rev in the inverse slot (the len-2 distribution itself is the revdist axiom and dedupes anyway); emitting only burned attempts to the cap. Genuine-inverse slots (inv: GW/Group; neg: RD/Parity) unaffected.
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId).map((j) => j.key || equationKey(j.goal)));
  for (const ax of theory.axioms) seen.add(equationKey(ax));
  const out = [];
  const emit = (goal, form, length) => {
    if (out.length >= maxOut) return;
    if (termSize(goal[0]) + termSize(goal[1]) > 56) return;
    try { readTerm(goal[0], sig); readTerm(goal[1], sig); } catch (err) { return; }
    const k = equationKey(goal);
    if (seen.has(k)) return;
    seen.add(k);
    out.push({ goal, origin: { kind: 'inverse', form, length } });
  };
  const ladder = (word, rev) => { const uw = [u, word], lhs = [m, word, rev]; return [[lhs, e], [uw, [m, uw, lhs]], [[m, uw, lhs], rev], [uw, rev]]; }; // helper/insert/cancel/distribution for one word+reverse-factor pair
  const [h2, i2, c2, d2] = ladder([m, '?r', '?s'], [m, [u, '?s'], [u, '?r']]);
  emit(h2, 'inv-mul-helper', 2); emit(i2, 'inv-mul-insert', 2); emit(c2, 'inv-mul-cancel', 2); emit(d2, 'inv-mul', 2);
  const [h3, i3, c3, d3] = ladder([m, [m, '?r', '?s'], '?t'], [m, [m, [u, '?t'], [u, '?s']], [u, '?r']]);
  emit(h3, 'inv-mul3-helper', 3); emit(i3, 'inv-mul3-insert', 3); emit(c3, 'inv-mul3-cancel', 3); emit(d3, 'inv-mul3', 3);
  const [h4, i4, c4, d4] = ladder([m, [m, [m, '?r', '?s'], '?t'], '?u'], [m, [u, '?u'], [m, [m, [u, '?t'], [u, '?s']], [u, '?r']]]); // E526 length-4 repeat (reverse factor in true inverse order inv u, inv t, inv s, inv r)
  emit(h4, 'inv-mul4-helper', 4); emit(i4, 'inv-mul4-insert', 4); emit(c4, 'inv-mul4-cancel', 4); emit(d4, 'inv-mul4', 4);
  return out;
}
export function quatGoals(state, theoryId, maxOut = 3) { // E523 quaternion rung: even-subalgebra rotor words read as unit quaternions (Cl+(3) = H; kernel RotorDecomp/RotorProductCompose are quaternion multiplication in scalar+bivector coordinates, reversion = quaternion conjugation — its product anti-automorphism is the E522 inv-mul ladder). The unconditional quaternion identities single-sorted equational theories can price: quat-cover-cancel (sandwich by a word times its inverse-pair is the identity rotation — the kernel of the Spin double cover, S(mul(r,u(r)),x)=x), quat-pair-square (the same reflection/rotor twice: pair word squared in assoc-expanded form equals the nested sandwich, the double-angle rung), quat-norm-word (mul(mul(r,u(r)),mul(s,u(s)))=e — norm multiplicativity's equational shadow: a product of unit-norm words has unit norm). Deduped vs jobs/archive/axioms; origin {kind:'quaternion', form}. Theories without an inverse/reverse-like unary op (Monoid, UnaryArithmetic) return []. Probes: Group cover-cancel 6 steps plain, pair-square 3, norm-word 3; RelationalDifferences cover-cancel 6; E526 quat-conjugate (conjugation transports a unit word: S(t, r*inv(r)) = S(t,r)*inv(S(t,r))) cracks by sweep citing the inv-mul helper (8 steps)
  const theory = state.theories[theoryId];
  if (!theory) return [];
  const sig = theory.signature || {};
  const pickOp = (names, arity) => names.find((n) => sig[n] === arity);
  const m = pickOp(['gp', 'mul', 'add', 'diff'], 2), u = pickOp(['inv', 'rev', 'neg'], 1);
  const e = pickOp(['e', 'zero', 'one'], 0) || Object.keys(sig).find((n) => sig[n] === 0);
  if (!m || !u || !e) return [];
  const S = (w, x) => [m, [m, w, x], [u, w]];
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId).map((j) => j.key || equationKey(j.goal)));
  for (const ax of theory.axioms) seen.add(equationKey(ax));
  const out = [];
  const emit = (goal, form) => {
    if (out.length >= maxOut) return;
    if (termSize(goal[0]) + termSize(goal[1]) > 56) return;
    try { readTerm(goal[0], sig); readTerm(goal[1], sig); } catch (err) { return; }
    const k = equationKey(goal);
    if (seen.has(k)) return;
    seen.add(k);
    out.push({ goal, origin: { kind: 'quaternion', form } });
  };
  emit([S([m, '?r', [u, '?r']], '?x'), '?x'], 'quat-cover-cancel');
  emit([[m, [m, [m, '?r', '?r'], '?x'], [m, [u, '?r'], [u, '?r']]], S('?r', S('?r', '?x'))], 'quat-pair-square');
  emit([[m, [m, '?r', [u, '?r']], [m, '?s', [u, '?s']]], e], 'quat-norm-word');
  emit([S('?t', [m, '?r', [u, '?r']]), [m, S('?t', '?r'), [u, S('?t', '?r')]]], 'quat-conjugate'); // E526 conjugation transports a unit word: S(t, r*inv(r)) = S(t,r) * inv(S(t,r)) — quaternion conjugation of a unit is again a unit, transported along the rotor
  emit([[u, [m, '?r', [u, '?r']]], [m, '?r', [u, '?r']]], 'quat-norm-rev'); // E527 the norm word is reversal-invariant: u(r*u(r)) = r*u(r) (rev-dist + involution in Clifford; inv-dist in Group; neg(zero-form) in RD) — the scalar norm shadow native Clifford pricing can actually prove
  return out;
}
export function gradeGoals(state, theoryId, maxOut = 3) { // E528 grade-typed goals: the gr2 projection op (grade-2/bivector component) commutes with reversion and fixes commutators (grade axioms of the native Clifford theory, E527 — intended-model identities witnessed by kernel grade checks). Forms: grade-rev-sandwich (gr2 through rev at a sandwich subterm — axiom instance, 1 step), comm-rev-fixed (rev(comm(a,b)) = comm(a,b): a rev-invariant commutator is the grade-2 marker, rev-dist+involution 4 steps), comm-sandwich-absorb (E557: comm(gp(w,a),b) = S(w,comm(a,b)) — the sandwich torque is absorbed into the commutator's first argument; assoc+rev-dist give the same flattened factor word w a b rev(b) rev(a) rev(w) either way) and grade-sandwich-comm (gr2 fixes a sandwiched commutator — the grade-preservation goal; provable via that absorption: gr2(S(w,C)) = gr2(comm(gp(w,a),b)) = comm(gp(w,a),b) = S(w,C), i.e. gr2 is the identity operator on S because S is itself a commutator shape; the E528-E555 rev-route derived only rev(gr2(S))=gr2(S), collapsing S to its grade-2 projection and discarding the off-grade torque components absorption accounts for). Requires gp+rev+gr2 ops (only the native Clifford theory qualifies today); deduped vs jobs/archive/axioms; origin {kind:'grade', form}
  const theory = state.theories[theoryId];
  if (!theory) return [];
  const sig = theory.signature || {};
  const pickOp = (names, arity) => names.find((n) => sig[n] === arity);
  const m = pickOp(['gp'], 2), u = pickOp(['rev'], 1), g2 = pickOp(['gr2', 'grade2', 'proj2'], 1);
  if (!m || !u || !g2) return [];
  const S = (w, x) => [m, [m, w, x], [u, w]];
  const comm = (x, y2) => [m, [m, x, y2], [m, [u, y2], [u, x]]];
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId).map((j) => j.key || equationKey(j.goal)));
  for (const ax of theory.axioms) seen.add(equationKey(ax));
  const out = [];
  const emit = (goal, form) => {
    if (out.length >= maxOut) return;
    if (termSize(goal[0]) + termSize(goal[1]) > 56) return;
    try { readTerm(goal[0], sig); readTerm(goal[1], sig); } catch (err) { return; }
    const k = equationKey(goal);
    if (seen.has(k)) return;
    seen.add(k);
    out.push({ goal, origin: { kind: 'grade', form } });
  };
  emit([[g2, [u, S('?w', '?x')]], [u, [g2, S('?w', '?x')]]], 'grade-rev-sandwich');
  emit([[u, comm('?a', '?b')], comm('?a', '?b')], 'comm-rev-fixed');
  emit([comm([m, '?w', '?a'], '?b'), S('?w', comm('?a', '?b'))], 'comm-sandwich-absorb'); // E557 absorption rung — torque accounted exactly, plain-proves (7 steps); grade-sandwich-comm then follows in 3 macro steps (absorb^-1 under gr2, the gr2-comm axiom, absorb)
  emit([[g2, S('?w', comm('?a', '?b'))], S('?w', comm('?a', '?b'))], 'grade-sandwich-comm'); // E557 provable via comm-sandwich-absorb — no longer frontier
  emit([[u, S('?w', '?x')], S('?w', [u, '?x'])], 'grade-rev-sandwich-fixed'); // E537 rev through a sandwich lands on the sandwiched rev (assoc+rev-dist+involution, free identity)
  emit([S('?a', S('?b', '?x')), S([m, '?a', '?b'], '?x')], 'grade-sandwich-compose'); // E537 sandwiches compose (S_a after S_b = S_{ab}) — the associative backbone rung toward sandwich-comm
  emit([[u, S('?w', comm('?a', '?b'))], S('?w', comm('?a', '?b'))], 'grade-rev-fixed-comm'); // E537 rev-fixed shadow of the frontier form (rev instead of gr2: reachable via comm-rev-fixed)
  return out;
}
export function mirrorGoals(state, theoryId, maxOut = 3) { // E529 reflection-first forms: R(n,x) = neg(gp(gp(n,x), rev(n))) — reflection across the hyperplane with normal n (kernel TwoMirrorsRotor/MirrorSandwichRotate are the numeric counterparts). Forms: mirror-neg-axis (R(-n,x)=R(n,x), proves by neg-distribution, 5 steps), mirror-involutive-norm (R(n,R(n,x)) = (n*n)*x*(rev n * rev n), E562 — the naive =x goal emitted since E529 is FALSE for general n,x (numeric Cl(3,0) probe 300/300 counterexamples; true exactly on unit normals where the norm factors collapse to 1) and is constructible in a few steps from mirror-pair-inner) and mirror-pair (two reflections = sandwich by gp(n,m), the Cartan-Dieudonne step — capstone over its inner/assoc decomposition rungs). Requires gp+rev+neg (native Clifford today); deduped vs jobs/archive/axioms; origin {kind:'mirror', form}
  const theory = state.theories[theoryId];
  if (!theory) return [];
  const sig = theory.signature || {};
  const pickOp = (names, arity) => names.find((n) => sig[n] === arity);
  const m = pickOp(['gp'], 2), u = pickOp(['rev'], 1), ng = pickOp(['neg'], 1);
  if (!m || !u || !ng) return [];
  const S = (w, x) => [m, [m, w, x], [u, w]];
  const R = (n, x) => [ng, [m, [m, n, x], [u, n]]];
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId).map((j) => j.key || equationKey(j.goal)));
  for (const ax of theory.axioms) seen.add(equationKey(ax));
  const out = [];
  const emit = (goal, form) => {
    if (out.length >= maxOut) return;
    if (termSize(goal[0]) + termSize(goal[1]) > 56) return;
    try { readTerm(goal[0], sig); readTerm(goal[1], sig); } catch (err) { return; }
    const k = equationKey(goal);
    if (seen.has(k)) return;
    seen.add(k);
    out.push({ goal, origin: { kind: 'mirror', form } });
  };
  emit([R([ng, '?n'], '?x'), R('?n', '?x')], 'mirror-neg-axis');
  emit([R('?n', R('?n', '?x')), [m, [m, [m, '?n', '?n'], '?x'], [m, [u, '?n'], [u, '?n']]]], 'mirror-involutive-norm'); // E562 corrected goal: double reflection is exactly (n*n)*x*(rev n * rev n) (neg/assoc/rev-dist); the naive =x form emitted since E529 is FALSE for general n,x (holds only on unit normals, where the norm factors collapse to 1) — constructible via mirror-pair-inner (RUNG_PREDECESSORS), probe-verified 6-step cert
  emit([[u, R('?n', '?x')], [ng, S('?n', [u, '?x'])]], 'mirror-rev-sandwich'); // E538 rev through a reflection (rev-dist+neg/rev commute — short free identity)
  emit([R('?n', R('?m', '?x')), [m, [m, '?n', S('?m', '?x')], [u, '?n']]], 'mirror-pair-inner'); // pair decomposition step 1: neg-distribution twice + involution (the two negs cancel)
  emit([[m, [m, '?n', S('?m', '?x')], [u, '?n']], S([m, '?n', '?m'], '?x')], 'mirror-pair-assoc'); // pair decomposition step 2: pure assoc+rev-dist rearrangement inner -> S(gp(n,m),x)
  emit([S([m, '?n', '?m'], '?x'), R('?n', R('?m', '?x'))], 'mirror-pair'); // E538 capstone LAST (was third): decomposition rungs queue+prove before the pair under the pending caps; ff stamps when inner+assoc land
  return out;
}
export function boostGoals(state, theoryId, maxOut = 4) { // E530 boost/duality forms: split-signature (boost) words priced equationally — boost-norm-rev (rev(b~ * b) is rev-invariant: the boost norm B~B is a scalar/rev-fixed shadow, 2 steps), boost-compose-norm (rev of a composite boost word distributes — rapdity composition associativity shadow at the rev level, 1 step), and where a dual op du exists (SpacetimeWords): dual-twice-sandwich (du(du(S(w,x))) = neg(S(w,x)), 1 step) and dual-rev-sandwich (du commutes with rev through a sandwich, 1 step). Requires gp+rev; du forms only with du present (Clifford gets the two boost forms, SpacetimeWords all four). Kernel Cl(1,3) numeric checks (BoostComposeLorentz/Wigner) witness the grade-dependent signs of the hyperbolic content (shadow role pricing the structural composition law, E698). Deduped vs jobs/archive/axioms; origin {kind:'boost', form}
  const theory = state.theories[theoryId];
  if (!theory) return [];
  const sig = theory.signature || {};
  const pickOp = (names, arity) => names.find((n) => sig[n] === arity);
  const m = pickOp(['gp'], 2), u = pickOp(['rev'], 1);
  if (!m || !u) return [];
  const ng = pickOp(['neg'], 1), du = pickOp(['du', 'dual'], 1);
  const S = (w, x) => [m, [m, w, x], [u, w]];
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId).map((j) => j.key || equationKey(j.goal)));
  for (const ax of theory.axioms) seen.add(equationKey(ax));
  const out = [];
  const emit = (goal, form) => {
    if (out.length >= maxOut) return;
    if (termSize(goal[0]) + termSize(goal[1]) > 56) return;
    try { readTerm(goal[0], sig); readTerm(goal[1], sig); } catch (err) { return; }
    const k = equationKey(goal);
    if (seen.has(k)) return;
    seen.add(k);
    out.push({ goal, origin: { kind: 'boost', form } });
  };
  emit([[u, [m, [u, '?b'], '?b']], [m, [u, '?b'], '?b']], 'boost-norm-rev');
  emit([[m, [m, '?b2', '?b1'], [u, [m, '?b2', '?b1']]], [m, [m, '?b2', '?b1'], [m, [u, '?b1'], [u, '?b2']]]], 'boost-compose-norm');
  if (du && ng) {
    emit([[du, [du, S('?w', '?x')]], [ng, S('?w', '?x')]], 'dual-twice-sandwich');
    emit([[u, [du, S('?w', '?x')]], [du, [u, S('?w', '?x')]]], 'dual-rev-sandwich');
  }
  return out;
}
export function reactionGoals(state, theoryId, maxOut = 3) { // E578 reaction-lane goals for presented-monoid chemistry: ground reactions (axioms whose both sides are ground mix-terms) rearranged with spectators, shuffles, a variable spectator, and disjoint reaction pairs — the forms whose certificates actually cite a reaction axiom (probes at pass7274: every emitted shape mints plain in 1-2 steps, so the lane's first proves are reaction-load-bearing, unlike the E577 discovered shuffles #2379/#2390/#2420). No rxn-reverse form: a reversed goal has the same equation key as its spectator goal (equations are unordered pairs) and dedupes away — directionality is not equational. E584 rxn-chain emission appended after the pair forms: sequential shared-intermediate chains emitted as FLATTENED maximal-cancellation nets (directed axiom pairs, shared intermediate multiset S cancelled maximally; probe pass2172: the reforming+methanol net mix(ch4,h2o)=mix(h2,ch3oh) mints plain in 32 expansions/5 steps and one further net mints plain @180, the rest drain via sweep/cap — every net is an axiom consequence and atom-balanced by construction). The E578 nested FOLD shape (spectator h2s folded onto both sides) remains search-hard @180 and is not emitted: flattening to net stoichiometry is the route. Chains emit last, so the 1-2 step forms keep lane priority. E585: chain candidates emit smallest-first (total species lhs+rhs ascending, stable sort) — pass4020 audit: pair-index order queued the six hard nets first (att16-18, 0 proved; #3079 exhausts search @1500 lemma-assisted) ahead of the plain-mintable reforming+methanol keychain (2|2, unique minimum), so ordering by net size queues the reachable net first; every net is a true consequence regardless of order, and the hard nets still await a construction/decomposition route (filed). Also filed: the equational theory cannot express irreversibility (every axiom rewrites both ways) — the -> vs <-> contrast lives in the E576/E578 tool cells, not here. Requires sig.mix===2 (only Reactions qualifies today); deduped vs jobs/archive/axioms and within the batch; origin {kind:'reaction', form}
  const theory = state.theories[theoryId];
  if (!theory) return [];
  const sig = theory.signature || {};
  if (sig.mix !== 2) return [];
  const Mx = (a, b) => ['mix', a, b];
  const isGround = (t) => typeof t === 'string' ? !t.startsWith('?') : Array.isArray(t) && t.every(isGround);
  const rxns = theory.axioms.filter((ax) => Array.isArray(ax) && Array.isArray(ax[0]) && ax[0][0] === 'mix' && isGround(ax[0]) && isGround(ax[1]));
  if (!rxns.length) return [];
  const consts = Object.keys(sig).filter((s) => !sig[s] && s !== 'nil');
  const specOf = (i) => consts.length ? consts[(i + 2) % consts.length] : 'nil';
  const shuffleTop = (t) => Array.isArray(t) && t[0] === 'mix' ? Mx(t[2], t[1]) : t;
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId).map((j) => j.key || equationKey(j.goal)));
  for (const ax of theory.axioms) seen.add(equationKey(ax));
  const out = [];
  const emit = (goal, form) => {
    if (out.length >= maxOut) return;
    if (termSize(goal[0]) + termSize(goal[1]) > 56) return;
    try { readTerm(goal[0], sig); readTerm(goal[1], sig); } catch (e) { return; }
    const k = equationKey(goal);
    if (seen.has(k)) return;
    seen.add(k);
    out.push({ goal, origin: { kind: 'reaction', form } });
  };
  rxns.forEach(([L, R]) => emit([Mx(L, '?y'), Mx(R, '?y')], 'rxn-var'));
  rxns.forEach(([L, R], i) => emit([Mx(L, specOf(i)), Mx(R, specOf(i))], 'rxn-spectator'));
  rxns.forEach(([L, R], i) => emit([Mx(shuffleTop(L), specOf(i)), Mx(R, specOf(i))], 'rxn-shuffle'));
  rxns.forEach(([L, R], i) => emit([Mx(L, specOf(i)), Mx(shuffleTop(R), specOf(i))], 'rxn-shuffle-rhs'));
  for (let i = 0; i < rxns.length; i++) for (let j = i + 1; j < rxns.length; j++) emit([Mx(rxns[i][0], rxns[j][0]), Mx(rxns[i][1], rxns[j][1])], 'rxn-pair');
  const flatSp = (t) => { const o = []; (function rec(x) { if (Array.isArray(x) && x[0] === 'mix') { rec(x[1]); rec(x[2]); } else if (typeof x === 'string' && x !== 'nil') o.push(x); })(t); return o; };
  const minusSp = (a, b) => { const pool = [...b]; return a.filter((x) => { const k = pool.indexOf(x); if (k >= 0) { pool.splice(k, 1); return false; } return true; }); };
  const interSp = (a, b) => { const pool = [...b]; const o = []; for (const x of a) { const k = pool.indexOf(x); if (k >= 0) { pool.splice(k, 1); o.push(x); } } return o; };
  const termOf = (list) => list.length ? list.reduce((acc, x) => Mx(acc, x)) : 'nil';
  const directedSp = [];
  rxns.forEach(([L, R], i) => { directedSp.push({ i, inp: flatSp(L), out: flatSp(R) }); directedSp.push({ i, inp: flatSp(R), out: flatSp(L) }); });
  const chainCands = [];
  for (const d1 of directedSp) for (const d2 of directedSp) { if (d1.i === d2.i) continue; const S = interSp(d1.out, d2.inp); if (!S.length) continue; const lhsSp = [...d1.inp, ...minusSp(d2.inp, S)], rhsSp = [...minusSp(d1.out, S), ...d2.out]; chainCands.push({ goal: [termOf(lhsSp), termOf(rhsSp)], size: lhsSp.length + rhsSp.length }); }
  for (const d1 of directedSp) for (const d2 of directedSp) { if (d1.i === d2.i) continue; const S = interSp(d1.out, d2.inp); if (!S.length) continue; const netOut = [...minusSp(d1.out, S), ...d2.out], lhsBase = [...d1.inp, ...minusSp(d2.inp, S)]; for (const d3 of directedSp) { if (d3.i === d2.i) continue; const S2 = interSp(netOut, d3.inp); if (!S2.length) continue; const lhsSp = [...lhsBase, ...minusSp(d3.inp, S2)], rhsSp = [...minusSp(netOut, S2), ...d3.out]; chainCands.push({ goal: [termOf(lhsSp), termOf(rhsSp)], size: lhsSp.length + rhsSp.length }); } } /* E595 triple chains fold into the same smallest-first emission (36 directional nets on this reaction set; Pathway has zero sequence-valid triples, measured, so pathwayGoals is unchanged) */
  chainCands.sort((x, y) => x.size - y.size); /* E585 smallest-first (stable); emit() dedupe/size/maxOut gates still apply per candidate */
  for (const chc of chainCands) emit(chc.goal, 'rxn-chain');
  return out;
}
export function interactionGoals(state, theoryId, maxOut = 3) { // E586 unary x binary interaction laws: for every unary op u and binary op b in the theory signature, emit the two candidate distribution laws inter-hom u(b(x,y)) = b(u(x),u(y)) and inter-swap u(b(x,y)) = b(u(y),u(x)) — the ants price each candidate in its own theory (user impulse: write rules for how reverse interacts with multiplication at group level; generalized to every operator pair instead of hand-filing per-op rules, so the colony explores and records interaction laws itself). Audit basis (register2688 recount): only 3 bare laws on record (Group inv.mul swap #788, GroupWords #1249, Parity neg.diff swap #1915); rev.gp swap in Clifford/SpacetimeWords and neg.add swap in RD/Parity are already axioms (deduped here by equation key). Staged pass5752 probe: RD neg-hom (add/diff) and the Parity neg laws mint plain @180; Clifford neg-hom is FALSE (the one-sided neg axioms give gp(neg x,neg y)=gp(x,y), so hom would force neg(gp(x,y))=gp(x,y)) and rev-hom is FALSE there (anti-hom is the axiom); Group inv-swap is true but plain-hard @180 (the inv-mul ladder/construction route proved #788). False candidates drain via unproved@180 like the commutator lane's false forms — truth is theory-relative, so no per-op gating and no hand-written variants per theory. Deduped vs jobs/archive/axioms and within the batch; origin {kind:'interaction', form:'inter-hom'|'inter-swap', op, base}
  const theory = state.theories[theoryId];
  if (!theory) return [];
  const sig = theory.signature || {};
  const unaries = Object.keys(sig).filter((s) => sig[s] === 1);
  const binaries = Object.keys(sig).filter((s) => sig[s] === 2);
  if (!unaries.length || !binaries.length) return [];
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId).map((j) => j.key || equationKey(j.goal)));
  for (const ax of theory.axioms) seen.add(equationKey(ax));
  const out = [];
  const emit = (goal, form, u, b) => {
    if (out.length >= maxOut) return;
    if (termSize(goal[0]) + termSize(goal[1]) > 56) return;
    try { readTerm(goal[0], sig); readTerm(goal[1], sig); } catch (e) { return; }
    const k = equationKey(goal);
    if (seen.has(k)) return;
    seen.add(k);
    out.push({ goal, origin: { kind: 'interaction', form, op: u, base: b } });
  };
  for (const u of unaries) for (const b of binaries) {
    emit([[u, [b, '?x', '?y']], [b, [u, '?x'], [u, '?y']]], 'inter-hom', u, b);
    emit([[u, [b, '?x', '?y']], [b, [u, '?y'], [u, '?x']]], 'inter-swap', u, b);
  }
  return out;
}
export function composeChainCertificate(theory, goal, budgetPerSegment = 600) { // E587 construction route for rxn-chain nets (filed E584/E585): decompose the net goal into its generating directed axiom pair (maximal shared intermediate S, same helpers as reactionGoals) and compose a certificate segment-wise: shuffle L->A (assoc/comm/nil only), one ground-axiom step A->A1 at path [0], shuffle A1->B, one ground-axiom step B->B1 at path [1], shuffle B1->R, where A/B group the axiom side terms (actual axiom shapes, so the splice steps are exact single rewrites). Segment proofs come from advance()+expandLemmaProof (axiom-only chains); the concatenated certificate is re-verified end-to-end by checkEquationProof before returning. Probe (fresh fab colony): all 8 unique chain nets compose in 5-9 steps with <=9 BFS expansions per shuffle segment — the nets plain/lemma BFS exhausts at 1500 expansions (#3079) compose trivially once decomposed, because each shuffle subgoal is a same-multiset rearrangement of <=7 species. Returns {confirm, certificate, expansions} or {confirm:false, detail}
  try {
    const Mx = (a, b) => ['mix', a, b];
    const flatSp = (t) => { const o = []; (function rec(x) { if (Array.isArray(x) && x[0] === 'mix') { rec(x[1]); rec(x[2]); } else if (typeof x === 'string' && x !== 'nil') o.push(x); })(t); return o; };
    const minusSp = (a, b) => { const pool = [...b]; return a.filter((x) => { const k = pool.indexOf(x); if (k >= 0) { pool.splice(k, 1); return false; } return true; }); };
    const interSp = (a, b) => { const pool = [...b]; const o = []; for (const x of a) { const k = pool.indexOf(x); if (k >= 0) { pool.splice(k, 1); o.push(x); } } return o; };
    const termOf = (list) => list.length ? list.reduce((acc, x) => Mx(acc, x)) : 'nil';
    const isGround = (t) => typeof t === 'string' ? !t.startsWith('?') : Array.isArray(t) && t.every(isGround);
    const sig = theory.signature || {};
    if (sig.mix !== 2 || !Array.isArray(goal) || goal.length !== 2) return { confirm: false, detail: 'not a mix-equation goal' };
    const rxns = theory.axioms.map((ax, i) => ({ ax, i })).filter(({ ax }) => Array.isArray(ax) && Array.isArray(ax[0]) && ax[0][0] === 'mix' && isGround(ax[0]) && isGround(ax[1]));
    if (!rxns.length) return { confirm: false, detail: 'no ground mix axioms' };
    const directed = [];
    for (const { ax, i } of rxns) { directed.push({ i, inp: flatSp(ax[0]), out: flatSp(ax[1]), inTerm: ax[0], outTerm: ax[1], rev: false }); directed.push({ i, inp: flatSp(ax[1]), out: flatSp(ax[0]), inTerm: ax[1], outTerm: ax[0], rev: true }); }
    const speciesFree = (ax) => { let ok = true; (function rec(x) { if (Array.isArray(x)) { for (let k = 1; k < x.length; k++) rec(x[k]); } else if (typeof x === 'string' && !x.startsWith('?') && x !== 'nil') ok = false; })(ax); return ok; };
    const shuffleRules = rulesFor(theory).filter((r) => speciesFree(theory.axioms[r.axiom]));
    const bfsProof = (segGoal, budget) => { const job = { goal: segGoal, search: start(segGoal), status: 'pending' }; let proof = null, exp = 0; while (exp < budget && job.status === 'pending') { exp++; const chain = advance(theory, job, shuffleRules, (cand) => { proof = expandLemmaProof(theory, segGoal, cand, []); return proof && proof.confirm; }); if (chain) { proof = expandLemmaProof(theory, segGoal, chain, []); if (proof && proof.confirm) break; proof = null; } } return { proof, exp }; };
    const Lkey = flatSp(goal[0]).slice().sort().join(','), Rkey = flatSp(goal[1]).slice().sort().join(',');
    /* E595: candidate directed sequences of length 2 then 3 (adjacent-distinct axioms, folded shared intermediates, net matching the goal sorted keys); every key-matching candidate gets a segment attempt and the first verified composition wins — replaces first-match-or-fail, which was order-fragile on the non-commutative Pathway theory */
    const foldNet = (seq) => { let inTot = [...seq[0].inp], outCur = [...seq[0].out]; const rests = []; for (let k = 1; k < seq.length; k++) { const S = interSp(outCur, seq[k].inp); if (!S.length) return null; const rest = minusSp(seq[k].inp, S); rests.push(rest); inTot = [...inTot, ...rest]; outCur = [...minusSp(outCur, S), ...seq[k].out]; } return { inTot, outCur, rests }; };
    const candSeqs = [];
    for (const d1 of directed) for (const d2 of directed) { if (d1.i === d2.i) continue; const f = foldNet([d1, d2]); if (f && f.inTot.slice().sort().join(',') === Lkey && f.outCur.slice().sort().join(',') === Rkey) candSeqs.push({ seq: [d1, d2], rests: f.rests }); }
    for (const d1 of directed) for (const d2 of directed) { if (d1.i === d2.i) continue; for (const d3 of directed) { if (d3.i === d2.i) continue; const f = foldNet([d1, d2, d3]); if (f && f.inTot.slice().sort().join(',') === Lkey && f.outCur.slice().sort().join(',') === Rkey) candSeqs.push({ seq: [d1, d2, d3], rests: f.rests }); } }
    if (!candSeqs.length) return { confirm: false, detail: 'no directed axiom pair decomposes this goal (not an rxn-chain net)' };
    let lastDetail = 'no candidate sequence composed';
    for (const cand of candSeqs.slice(0, 12)) {
      const seq = cand.seq;
      const tails = cand.rests.reduce((acc, r) => [...acc, ...r], []);
      let curTerm = Mx(seq[0].inTerm, termOf(tails));
      let curSeq = [...seq[0].inp, ...tails];
      const steps = [], exps = [];
      let seg = bfsProof([goal[0], curTerm], budgetPerSegment); if (!seg.proof) { lastDetail = 'shuffle segment 1 unproved within budget'; continue; } steps.push(...seg.proof.certificate.steps); exps.push(seg.exp);
      let splice = expandLemmaProof(theory, [curTerm, Mx(seq[0].outTerm, termOf(tails))], [{ axiom: seq[0].i, reverse: seq[0].rev, path: [0], subst: {} }], []); if (!splice.confirm) { lastDetail = 'axiom splice 1 failed: ' + splice.detail; continue; } steps.push(...splice.certificate.steps);
      curTerm = Mx(seq[0].outTerm, termOf(tails)); curSeq = [...seq[0].out, ...tails];
      let failed = false;
      for (let k = 1; k < seq.length; k++) {
        const passSeq = minusSp(curSeq, seq[k].inp);
        const Bk = Mx(termOf(passSeq), seq[k].inTerm);
        seg = bfsProof([curTerm, Bk], budgetPerSegment); if (!seg.proof) { lastDetail = 'shuffle segment ' + (k + 1) + ' unproved within budget'; failed = true; break; } steps.push(...seg.proof.certificate.steps); exps.push(seg.exp);
        splice = expandLemmaProof(theory, [Bk, Mx(termOf(passSeq), seq[k].outTerm)], [{ axiom: seq[k].i, reverse: seq[k].rev, path: [1], subst: {} }], []); if (!splice.confirm) { lastDetail = 'axiom splice ' + (k + 1) + ' failed: ' + splice.detail; failed = true; break; } steps.push(...splice.certificate.steps);
        curTerm = Mx(termOf(passSeq), seq[k].outTerm); curSeq = [...passSeq, ...seq[k].out];
      }
      if (failed) continue;
      seg = bfsProof([curTerm, goal[1]], budgetPerSegment); if (!seg.proof) { lastDetail = 'final shuffle segment unproved within budget'; continue; } steps.push(...seg.proof.certificate.steps); exps.push(seg.exp);
      const certificate = { rule: 'equational/v1', steps };
      const verdict = checkEquationProof(theory, goal, certificate);
      if (verdict.confirm) return { confirm: true, certificate, expansions: { segments: exps, seqLen: seq.length } };
      lastDetail = 'composed certificate failed replay: ' + verdict.detail;
    }
    return { confirm: false, detail: lastDetail };
  } catch (e) { return { confirm: false, detail: e.message }; }
}
export function pathwayGoals(state, theoryId, maxOut = 3) { // E594 ordered pathway-lane goals for non-commutative mix theories (Pathway only: theories carrying the comm axiom are refused here so the two lanes never cross-emit): left/right variable contexts (pth-var/pth-var-left, one ground step at path [1]/[0]), ground spectators both sides (pth-spectator/pth-spectator-left), disjoint reaction pairs in fixed order (pth-pair, two steps), ordered chains (pth-chain), and one swap witness (pth-swap). Ordered chains are emitted ONLY when the composition is sequence-valid: for directed d1 then d2 with S = interSp(d1.out, d2.inp), require seq(d1.out ++ rest2) == seq(rest1 ++ d2.inp) where rest1/rest2 are the S-deleted remainders — exactly the condition under which assoc-only shuffles splice the two axiom steps (composeChainCertificate on this theory picks species-free rules = assoc/nil automatically). Probe (fresh fab theory): var/spectator/pair forms mint plain in <=2 expansions, 4 ordered chains mint plain (<=95 exp) and all compose, pth-swap fails plain (false by design — the order witness draining like other false candidates; shuffleTop forms are NOT emitted: they encode comm instances that are false here). Chain candidates emit smallest-first (E585 pattern); pth-swap emits last.
  const theory = state.theories[theoryId];
  if (!theory) return [];
  const sig = theory.signature || {};
  if (sig.mix !== 2) return [];
  const hasComm = theory.axioms.some((ax) => JSON.stringify(ax) === '[["mix","?x","?y"],["mix","?y","?x"]]');
  if (hasComm) return [];
  const Mx = (a, b) => ['mix', a, b];
  const isGround = (t) => typeof t === 'string' ? !t.startsWith('?') : Array.isArray(t) && t.every(isGround);
  const rxns = theory.axioms.filter((ax) => Array.isArray(ax) && Array.isArray(ax[0]) && ax[0][0] === 'mix' && isGround(ax[0]) && isGround(ax[1]));
  if (!rxns.length) return [];
  const consts = Object.keys(sig).filter((s) => !sig[s] && s !== 'nil');
  const specOf = (i) => consts.length ? consts[(i + 2) % consts.length] : 'nil';
  const seen = new Set([...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId).map((j) => j.key || equationKey(j.goal)));
  for (const ax of theory.axioms) seen.add(equationKey(ax));
  const out = [];
  const emit = (goal, form) => {
    if (out.length >= maxOut) return;
    if (termSize(goal[0]) + termSize(goal[1]) > 56) return;
    try { readTerm(goal[0], sig); readTerm(goal[1], sig); } catch (e) { return; }
    const k = equationKey(goal);
    if (seen.has(k)) return;
    seen.add(k);
    out.push({ goal, origin: { kind: 'pathway', form } });
  };
  rxns.forEach(([L, R]) => emit([Mx(L, '?y'), Mx(R, '?y')], 'pth-var'));
  rxns.forEach(([L, R]) => emit([Mx('?y', L), Mx('?y', R)], 'pth-var-left'));
  rxns.forEach(([L, R], i) => emit([Mx(L, specOf(i)), Mx(R, specOf(i))], 'pth-spectator'));
  rxns.forEach(([L, R], i) => emit([Mx(specOf(i), L), Mx(specOf(i), R)], 'pth-spectator-left'));
  for (let i = 0; i < rxns.length; i++) for (let j = i + 1; j < rxns.length; j++) emit([Mx(rxns[i][0], rxns[j][0]), Mx(rxns[i][1], rxns[j][1])], 'pth-pair');
  const flatSp = (t) => { const o = []; (function rec(x) { if (Array.isArray(x) && x[0] === 'mix') { rec(x[1]); rec(x[2]); } else if (typeof x === 'string' && x !== 'nil') o.push(x); })(t); return o; };
  const minusSp = (a, b) => { const pool = [...b]; return a.filter((x) => { const k = pool.indexOf(x); if (k >= 0) { pool.splice(k, 1); return false; } return true; }); };
  const interSp = (a, b) => { const pool = [...b]; const o = []; for (const x of a) { const k = pool.indexOf(x); if (k >= 0) { pool.splice(k, 1); o.push(x); } } return o; };
  const termOf = (list) => list.length ? list.reduce((acc, x) => Mx(acc, x)) : 'nil';
  const eqSeq = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
  const directedSp = [];
  rxns.forEach(([L, R], i) => { directedSp.push({ i, inp: flatSp(L), out: flatSp(R) }); directedSp.push({ i, inp: flatSp(R), out: flatSp(L) }); });
  const chainCands = [];
  for (const d1 of directedSp) for (const d2 of directedSp) {
    if (d1.i === d2.i) continue;
    const S = interSp(d1.out, d2.inp); if (!S.length) continue;
    const rest2 = minusSp(d2.inp, S), rest1 = minusSp(d1.out, S);
    if (!eqSeq([...d1.out, ...rest2], [...rest1, ...d2.inp])) continue;
    const lhsSp = [...d1.inp, ...rest2], rhsSp = [...rest1, ...d2.out];
    chainCands.push({ goal: [termOf(lhsSp), termOf(rhsSp)], size: lhsSp.length + rhsSp.length });
  }
  chainCands.sort((x, y) => x.size - y.size);
  for (const chc of chainCands) emit(chc.goal, 'pth-chain');
  emit([Mx('?x', '?y'), Mx('?y', '?x')], 'pth-swap');
  return out;
}
export const RUNG_PREDECESSORS = { // E524 dependent-rung graph: form -> predecessor forms whose proof in the same theory makes the dependent ready to fast-follow (any one proved suffices; rotor-conjugate keys instead on its stamped parent lemma; E566: inv-mul3 also accepts inv-mul3-helper — live #1047 constructs citing [helper3,cancel3] in 5 expansions while its insert3 sat as an unstamped transfer copy; transfer copies carry their rung in origin.sourceForm and count as that rung throughout)
  'inv-mul-insert': ['inv-mul-helper'], 'inv-mul-cancel': ['inv-mul-insert'], 'inv-mul': ['inv-mul-cancel', 'inv-mul-insert'],
  'inv-mul3-helper': ['inv-mul', 'inv-mul-helper'], 'inv-mul3-insert': ['inv-mul3-helper'], 'inv-mul3-cancel': ['inv-mul3-insert'], 'inv-mul3': ['inv-mul3-cancel', 'inv-mul3-insert', 'inv-mul3-helper'],
  'inv-mul4-helper': ['inv-mul3', 'inv-mul'], 'inv-mul4-insert': ['inv-mul4-helper'], 'inv-mul4-cancel': ['inv-mul4-insert'], 'inv-mul4': ['inv-mul4-cancel', 'inv-mul4-insert'],
  'comm-antisym': ['inv-mul-helper', 'inv-mul'], 'comm-conjugate': ['inv-mul-helper', 'inv-mul'],
  'quat-conjugate': ['inv-mul-helper', 'inv-mul'],
  'grade-sandwich-comm': ['comm-sandwich-absorb'], // E557 corrected predecessors — absorption alone: S(w,comm(a,b)) = comm(gp(w,a),b) so gr2 is identity on S by the gr2-comm axiom; the E537 rev-route preds derived only rev(gr2(S))=gr2(S), collapsing S to its projection and discarding the off-grade torque absorption accounts for
  'grade-sandwich-compose': ['grade-rev-sandwich'], 'grade-rev-fixed-comm': ['comm-rev-fixed', 'grade-rev-sandwich-fixed'], // E537
  'mirror-involutive': ['mirror-neg-axis'], 'mirror-involutive-norm': ['mirror-pair-inner'], 'mirror-pair': ['mirror-pair-inner', 'mirror-pair-assoc', 'mirror-neg-axis'], // E562 norm form constructible from pair-inner; legacy involutive entry kept so dependent stamping semantics for pre-E562 jobs are unchanged; E538 pair decomposed into inner+assoc steps
  'mirror-pair-inner': ['mirror-neg-axis'], 'mirror-pair-assoc': ['mirror-pair-inner'], // E538
  'rotor-triple': ['rotor-pair'], 'rotor-relative': ['rotor-pair'],
};
export function rungReady(state, job) { // E524: true when a predecessor rung is proved in the job's theory (rotor-conjugate: its stamped parent lemma is proved)
  if (!job || !job.origin) return false;
  const all = [...state.jobs, ...(state.archive || [])];
  if (job.origin.form === 'rotor-conjugate' && job.origin.parent != null) return all.some((j) => j.id === job.origin.parent && j.status === 'proved');
  const form = job.origin.form || job.origin.sourceForm; // E566 transfer copies carry their rung in sourceForm
  const preds = RUNG_PREDECESSORS[form];
  if (!preds) return false;
  const provedForms = new Set(all.filter((j) => j.theory === job.theory && j.status === 'proved' && j.origin).map((j) => j.origin.form || j.origin.sourceForm));
  return preds.some((p) => provedForms.has(p));
}
export function stampDependents(state, theoryId) { // E524: stamp origin.fastFollow on pending/candidate jobs in a theory whose predecessor rung is proved; returns stamped job ids
  const stamped = [];
  for (const j of state.jobs) {
    if (j.theory !== theoryId || (j.status !== 'pending' && j.status !== 'candidate')) continue;
    if (j.origin && j.origin.fastFollow) { stamped.push(j.id); continue; }
    if (rungReady(state, j)) { const origin = { ...j.origin, fastFollow: true }; if (origin.parent == null && (origin.form || origin.sourceForm) && RUNG_PREDECESSORS[origin.form || origin.sourceForm]) { const pred = [...state.jobs, ...(state.archive || [])].find((q) => q.theory === theoryId && q.status === 'proved' && q.origin && RUNG_PREDECESSORS[origin.form || origin.sourceForm].includes(q.origin.form || q.origin.sourceForm)); if (pred) origin.parent = pred.id; } j.origin = origin; stamped.push(j.id); } // E532 prerequisite rung recorded as parent for lineage credit (rotor-conjugate keeps its stamped lemma parent)
  }
  return stamped;
}
export function stampRungJob(state, job) { // E550 queue-time fast-follow stamp: a rung enqueued after its predecessor rung(s) already proved never sees the prove-time stampDependents event (live pass9851 audit: inv-mul3-cancel queued after insert3 proved sat unstamped at rotation ~1 attempt/100 cycles because dependentQueueStep is gated at jobs>=76 and runs last in cadence; mirror-pair same class). Stamp at enqueue instead — same any-one-predecessor semantics as rungReady/stampDependents, prerequisite recorded as parent (E532 credit)
  if (!job || !job.origin || !rungReady(state, job)) return job;
  const origin = { ...job.origin, fastFollow: true };
  if (origin.parent == null && RUNG_PREDECESSORS[origin.form || origin.sourceForm]) { const pred = [...state.jobs, ...(state.archive || [])].find((q) => q.theory === job.theory && q.status === 'proved' && q.origin && RUNG_PREDECESSORS[origin.form || origin.sourceForm].includes(q.origin.form || q.origin.sourceForm)); if (pred) origin.parent = pred.id; }
  job.origin = origin;
  return job;
}
const lemmaVerifyCache = new WeakMap(); // E509 certificate->theory->goalKey -> confirm (identity-keyed: snapshot restores and forged/replaced certificates are new objects and always re-verify; entries GC with their certificates)
export function verifyLemmaProof(theory, goal, certificate) { // E509 cached wrapper over checkEquationProof for proved-lemma certificates (proposeLemmaRules + expandLemmaProof re-verified the same certs on every sweep/candidate)
  try {
    if (!certificate || typeof certificate !== 'object' || !theory || typeof theory !== 'object') return !!checkEquationProof(theory, goal, certificate).confirm;
    let byTheory = lemmaVerifyCache.get(certificate);
    if (!byTheory) { byTheory = new WeakMap(); lemmaVerifyCache.set(certificate, byTheory); }
    let byGoal = byTheory.get(theory);
    if (!byGoal) { byGoal = new Map(); byTheory.set(theory, byGoal); }
    const k = equationKey(goal);
    if (byGoal.has(k)) return byGoal.get(k);
    const ok = !!checkEquationProof(theory, goal, certificate).confirm;
    byGoal.set(k, ok);
    return ok;
  } catch (e) { return false; }
}
export function proposeLemmaRules(state, theoryId, target) {
  const theory = state.theories[theoryId], excluded = new Set([equationKey(target), ...theory.axioms.map(equationKey)]);
  const util = lemmaUtility(state); // E505 lineage credit ranks rule candidates; archived lemmas stay eligible (E504)
  let chainForms = null, chainKeys = null, chainParents = null, selfParents = null; // E539 (E719 selfParents: the target patternseq job's own generating parents, tier above the pooled bonus) (strat.chainBoost, synced past pass 2000): a pending rung's prerequisites must reach the top-4 candidate set or its multi-lemma expansion chain is never assembled (mirror-pair needs assoc+inner; utility alone is dominated by high-children discovered leaders). Prerequisite match by form, by goal-key (live: mirror-pair-assoc's goal alpha-equals the pending grade-sandwich-compose job, so form alone misses it), or by named parent id on a pending job
  if (stratOf(state).chainBoost) { chainForms = new Set(); chainParents = new Set(); const pendT = [...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId && (j.status === 'pending' || j.status === 'candidate')); for (const pj of pendT) { const pre = RUNG_PREDECESSORS[pj.origin?.form]; if (Array.isArray(pre)) for (const pf of pre) chainForms.add(pf); const thematic = Array.isArray(pre) || pj.origin?.form === "rotor-conjugate" || pj.origin?.kind === "composed" || (pj.origin?.kind === "bridge" && Array.isArray(pj.origin?.parents)); /* E706: bridge jobs stamped with assist parents are thematic too — same chain-bonus route as E704 composed parents (rd-neg-diff assist kb+neg-invol verified sweep-close in fab) */ /* E704: composed pending jobs are thematic too — their origin.parents are the by-construction lemma chain (goal = A rewritten by B), and utility alone left one parent out of the sweep top-4 for every SpacetimeWords composed goal in the pass5303 audit (B proposed, A never), so the 2-step lemma proof could never assemble */ /* E546 parent-id bonus only from thematic pending jobs (rung forms / rotor-conjugate): ungated, parents of every pending job (job3/job7 as causal/symmetry parents of dozens) also drew +10000 and utility won the tie, so proved rung helpers never reached top-4 live (pass9526 audit: ff inv-mul3-helper #192 / rotor-triple #200 starved despite proved helpers #156/#161) */ if (thematic && pj.origin?.parent != null) chainParents.add(pj.origin.parent); if (thematic && pj.origin?.parent2 != null) chainParents.add(pj.origin.parent2); if (thematic && Array.isArray(pj.origin?.parents)) for (const pp of pj.origin.parents) chainParents.add(pp); } { const tKey719 = equationKey(target); const selfJob719 = [...state.jobs, ...(state.archive || [])].find((j) => j.theory === theoryId && (j.status === 'pending' || j.status === 'candidate') && j.origin && j.origin.kind === 'patternseq' && Array.isArray(j.origin.parents) && (j.key || equationKey(j.goal)) === tKey719); if (selfJob719) selfParents = new Set(selfJob719.origin.parents); } /* E719 target-keyed patternseq parents: a patternseq goal is valid by construction from its stamped parents, but the pooled E539 bonus (all thematic pendings pooled, top-4 by utility) diluted own-parent overlap to ~0 on the live pass3618 queue (30/31 second-order pending with zero parent overlap) and the E674 memo then froze each job at its first wrong-lemma sweep — own parents get a distinct tier so they take the top slots ahead of pooled leaders; rides the same chainBoost gate, pre-bend/off byte-identical */ if (chainForms.size) { chainKeys = new Set(); const shadow = { jobs: [], archive: [], theories: state.theories }; for (const gen of [gradeGoals, mirrorGoals, boostGoals, rotorGoals, commutatorGoals, inverseGoals, quatGoals, zeroFormGoals]) { try { for (const g of gen(shadow, theoryId, 60) || []) if (g.origin && chainForms.has(g.origin.form)) chainKeys.add(equationKey(g.goal)); } catch (e) { /* generator not applicable to this theory/signature */ } } } }
  const chainBonus = (j) => (selfParents && selfParents.has(j.id) ? 20000 : 0) + (chainForms && (chainForms.has(j.origin?.form) || chainParents.has(j.id) || (chainKeys && chainKeys.has(equationKey(j.goal)))) ? 10000 : 0); // E539 pooled tier + E719 self-parent tier (20000 outranks pooled 10000 and utility leaders)
  const candidates = [...state.jobs, ...(state.archive || [])].filter((j) => j.theory === theoryId && j.status === 'proved' &&
    j.certificate?.steps?.length > 1 && j.certificate.steps.length <= 12)
    .sort((a, b) => { const ua = util[a.id], ub = util[b.id]; const sa = (ua ? ua.successes * 3 + ua.childrenProved * 2 + ua.uses : 0) + chainBonus(a), sb = (ub ? ub.successes * 3 + ub.childrenProved * 2 + ub.uses : 0) + chainBonus(b); return sb - sa || a.certificate.steps.length - b.certificate.steps.length || a.id - b.id; });
  const picked = [];
  for (const j of candidates) {
    const key = equationKey(j.goal);
    if (excluded.has(key) || !verifyLemmaProof(theory, j.goal, j.certificate)) continue; // E509 cached verification
    excluded.add(key);
    picked.push(j);
    if (picked.length === 4) break;
  }
  if (stratOf(state).patternUse === 1 && picked.length === 4 && !picked.some((j) => j.origin && j.origin.kind === 'patternseq') && !(selfParents && picked[3] && selfParents.has(picked[3].id))) { const extra = candidates.find((j) => j.origin && j.origin.kind === 'patternseq' && !picked.includes(j) && !excluded.has(equationKey(j.goal)) && verifyLemmaProof(theory, j.goal, j.certificate)); if (extra) picked[3] = extra; } /* E665 patternUse reserve: the 4th sweep-rule slot goes to the best patternseq lemma when the utility top-4 holds none (pass4880 audit: 0 of 160 propose slots across 40 pending jobs were patternseq — proved sequences were never offered as shortcuts); set size stays 4, budget-neutral */
  return picked.map((j) => ({ source: j.id, equation: j.goal, certificate: j.certificate }));
}

export function expandLemmaProof(theory, goal, chain, proposed) {
  try {
    const ctx = readTheory(theory), steps = [], sources = [];
    if (!Array.isArray(chain) || !Array.isArray(proposed)) throw new Error('Invalid shortcut proof');
    const verified = new Set();
    for (const step of chain) {
      if (!Number.isInteger(step.axiom) || step.axiom < 0) throw new Error('Invalid rule index');
      if (step.axiom < ctx.axioms.length) steps.push(step);
      else {
        const entry = proposed[step.axiom - ctx.axioms.length];
        if (!entry || !Number.isInteger(entry.source) || typeof step.reverse !== 'boolean' || !Array.isArray(step.path) || !step.subst)
          throw new Error('Invalid shortcut step');
        const [left, right] = readEquation(entry.equation, ctx.signature);
        if (!verified.has(entry)) {
          if (!verifyLemmaProof(theory, [left,right], entry.certificate)) throw new Error('Shortcut has no proof from the original axioms'); // E509 cached (entry certs re-verified per candidate callback before)
          verified.add(entry);
        }
        const names = variables(left, variables(right));
        if (Object.keys(step.subst).length !== names.size || [...names].some((v) => !Object.hasOwn(step.subst,v)))
          throw new Error('Invalid shortcut substitution');
        const env = Object.fromEntries([...names].map((v) => [v, readTerm(step.subst[v], ctx.signature)]));
        const apply = (t) => Array.isArray(t) ? [t[0], ...t.slice(1).map(apply)] : Object.hasOwn(env,t) ? env[t] : t;
        const nested = step.reverse ? entry.certificate.steps.slice().reverse() : entry.certificate.steps;
        for (const inner of nested) steps.push({ axiom: inner.axiom,
          reverse: step.reverse ? !inner.reverse : inner.reverse,
          path: [...step.path, ...inner.path],
          subst: Object.fromEntries(Object.entries(inner.subst).map(([v,t]) => [v,apply(t)])) });
        sources.push(entry.source);
      }
      if (steps.length > 128) throw new Error('Expanded proof exceeds the replay limit');
    }
    const certificate = { rule: 'equational/v1', steps };
    const verdict = checkEquationProof(ctx, goal, certificate);
    return verdict.confirm ? { ...verdict, certificate, sources } : verdict;
  } catch (e) { return { confirm: false, detail: e.message }; }
}

export function compareLemmaSearch(state, id, budget = 30) {
  if (!Number.isInteger(budget) || budget < 1 || budget > 180) throw new Error('Use an expansion budget from 1 to 180');
  const target = state.jobs.find((j) => j.id === id);
  if (!target) throw new Error('Choose a recorded target');
  const theory = state.theories[target.theory], goal = target.goal;
  const proposed = proposeLemmaRules(state, target.theory, goal);
  if (!proposed.length) throw new Error('Prove another multi-step equation in this theory first, or run discovery to find one.');
  const run = (lemmas) => {
    const extra = rulesFor({ axioms: lemmas.map((l) => l.equation) }).map((r) => ({ ...r, axiom: r.axiom + theory.axioms.length }));
    const rules = [...extra, ...rulesFor(theory)], job = { goal, search: start(goal), status: 'pending' };
    let proof, expansions = 0;
    while (expansions < budget && job.status === 'pending') {
      expansions++;
      const chain = advance(theory, job, rules, (candidate) => {
        proof = expandLemmaProof(theory, goal, candidate, lemmas);
        return proof.confirm;
      });
      if (chain) {
        proof = expandLemmaProof(theory, goal, chain, lemmas);
        if (proof.confirm) return { status: 'proved', expansions, searchSteps: chain.length, ...proof };
      }
    }
    return { status: 'unproved', expansions };
  };
  return { id, theoryId: target.theory, theory, goal, budget, proposed, baseline: run([]), extended: run(proposed) };
}

// ==== inlined from src/tools/relational-calculus.js (E357 consolidation; imports resolved to locals/imports above) ====
// Difference under a common right translation in an additive group.
export const add = (a,b) => ["add",a,b];
export const neg = (a) => ["neg",a];
export const diff = (a,b) => ["diff",a,b];
export const x = "?x", y = "?y", z = "?z";
export const RELATIONAL_THEORY = {
  name: "RelationalDifferences", signature: { diff: 2, add: 2, neg: 1, zero: 0 },
  axioms: [
    [diff(x,y), add(x,neg(y))],
    [neg(add(x,y)), add(neg(y),neg(x))],
    [add(add(x,y),z), add(x,add(y,z))],
    [add(x,y), add(y,x)],
    [add(x,"zero"), x], [add("zero",x), x], [add(x,neg(x)), "zero"],
    [add(diff(x,y),diff(y,z)), diff(x,z)],
    // Derived group-law shortcut: associate left, cancel, then remove zero.
    [add(x,add(neg(x),y)), y],
  ],
};
export const RELATIONAL_GOAL = [diff(add(x,z),add(y,z)), diff(x,y)];

// E691 theorem bridge: the algebraic cores of OUR corpus checks / concept-map claims, stated as
// colony-theory goals so the register can back (or be missing) each claim mechanically.
// klass 'axiom' = target is an axiom instance of its colony theory (backed by definition; E706/E707 bare:true forms mint once as derived goals); klass 'derived' = equational consequence the bridge lane mints until proved. E711 correction (user: the lab axiom-class/report-only filing was agent construction, not user-directed, and never mathematical necessity): klass mirrors the FILED THEORY PRESENTATION (Elements reactions are its defining relations; Scalars sb/wn laws and OddGrade universals are definitional of those sorts; golden-phi-eq is the defining equation) and mint:false is only the bridge LANE barrier (bridgeGoals skips it so cadence colonies never intern lab theories past the 12-theory limit). Exploration eligibility is separate: exploreBare:true lab axiom cores are offered as one-step goals when their theory is scouted, mint:false lab derived forms (all lab-proved) are offered when scouted, and only gr-self-var is exploration-barred (explore:false; E706 underivability in the Grassmann fragment).
// backs[] names the framework claims each target evidences (concept-map assets / corpus checks).
const bMul = (p, q) => ['mul', p, q], bInv = (p) => ['inv', p], bGp = (p, q) => ['gp', p, q], bRev = (p) => ['rev', p], bDu = (p) => ['du', p], bMix = (p, q) => ['mix', p, q], bSucc = (p) => ['succ', p], bWd = (p, q) => ['wd', p, q], bSb = (p) => ['sb', p], bWn = (p) => ['wn', p], bBd = (p) => ['bd', p], bPar = (p) => ['par', p]; // E708 bSb/bWn for the Scalars lab targets; E714 bBd for the Boundary lab targets; E717 bPar for the Silt lab targets
export const BRIDGE_TARGETS = [
  { id: 'rd-comm', theory: 'RelationalDifferences', klass: 'axiom', bare: true, goal: [add(x, y), add(y, x)], backs: ['conceptMap RelationalDifferences theory', 'conceptMap checks.rdAbelian'] }, // E706 bare:true = mint the axiom form itself as a derived goal once (register held no isolated commutativity in 6930 entries — every shuffle embeds it); proved+harvested flips backing axiom->proved in bridgeReport
  { id: 'rd-telescope', theory: 'RelationalDifferences', klass: 'axiom', bare: true, goal: [add(diff(x, y), diff(y, z)), diff(x, z)], backs: ['conceptMap checks.rdAbelian', 'chemistryBridge Hess telescoping', 'diffCohomology path-independence'] }, // E707 bare (see rd-comm): goal is RD axiom 7 itself; probe proved 1-step replay-confirmed; register held only the root-swap form (RD#3 lemma), no exact entry
  { id: 'rd-neg-invol', theory: 'RelationalDifferences', klass: 'derived', goal: [neg(neg(x)), x], backs: ['mobiusSign double-loop restore', 'frameParity transport'] },
  { id: 'rd-neg-diff', theory: 'RelationalDifferences', klass: 'derived', assist: [[["neg", ["add", "?z0", "?z1"]], ["diff", ["neg", "?z1"], "?z0"]], [["neg", ["neg", "?x"]], "?x"]], goal: [neg(diff(x, y)), diff(y, x)], backs: ['mobiusSign', 'RelationalDifferences identity note', 'antisymmetry of diff: neg(diff(?x,?y)) = diff(?y,?x) (negation is endpoint reversal)'] }, // E706 assist: kb neg-add form (register #916361) + neg-invol (#237) — fab-verified sweep-close in 1 call at budget 180 (6-step cert); parents resolved to live job ids at mint and stamped origin.parents so proposeLemmaRules bonuses them into the sweep top-4 (E704 mechanism)
  { id: 'f2-self', theory: 'Parity', klass: 'derived', goal: [add(x, x), 'zero'], backs: ['conceptMap checks.f2Parity', 'corpusChecks.frameParity'] },
  { id: 'f2-diff-add', theory: 'Parity', klass: 'derived', goal: [diff(x, y), add(x, y)], backs: ['Parity identity note (diff=add in char 2)'] },
  { id: 'f2-cancel', theory: 'Parity', klass: 'derived', goal: [add(add(x, y), y), x], backs: ['conceptMap checks.f2Parity'] },
  { id: 'f2-neg-invol', theory: 'Parity', klass: 'derived', goal: [neg(neg(x)), x], backs: ['mobiusSign', 'Parity identity note'] },
  { id: 'f2-route-rev', theory: 'Parity', klass: 'derived', goal: [add(diff(x, y), diff(y, x)), 'zero'], backs: ['conceptMap checks.parityRoute (there-and-back route parity cancels: pi(w + reverse(w)) = zero over all 255 route words)', 'user toggle-route mapping (E715): a Parity toggle is a wall crossing on a route through the disc void; go-and-return untoggles — f2-self transported along the route'] }, // E715 route-reversal form: probe proved 3 steps plain in Parity, replay-confirmed; equational shadow of the Pathway->Parity toggle map pi (order forgotten, backtracks deleted)
  { id: 'monoid-assoc4', theory: 'Monoid', klass: 'derived', goal: [bMul(bMul(bMul(x, y), z), '?w'), bMul(x, bMul(y, bMul(z, '?w')))], backs: ['conceptMap checks.monoidFlatten', 'kbQueueStep confluence core'] },
  { id: 'monoid-assoc-mid', theory: 'Monoid', klass: 'derived', goal: [bMul(x, bMul('e', y)), bMul(x, y)], backs: ['conceptMap checks.monoidFlatten'] },
  { id: 'group-cancel-mid', theory: 'Group', klass: 'derived', goal: [bMul(x, bMul(bInv(x), y)), y], backs: ['conceptMap checks.wordCancel', 'GroupWords entry', 'certificate compression'] },
  { id: 'group-inv-invol', theory: 'Group', klass: 'derived', goal: [bInv(bInv(x)), x], backs: ['wordCancel undo', 'rotor inverse rung'] },
  { id: 'group-loop', theory: 'Group', klass: 'derived', goal: [bMul(bMul(x, y), bMul(bInv(y), bInv(x))), 'e'], backs: ['corpusChecks.gauge plaquette loop product', 'frameParity composition'] },
  { id: 'cl-rev-triple', theory: 'Clifford', klass: 'derived', goal: [bRev(bGp(bGp(x, y), z)), bGp(bGp(bRev(z), bRev(y)), bRev(x))], backs: ['rotorChain rev transport', 'Clifford identity entry'] },
  { id: 'cl-gp-neg-both', theory: 'Clifford', klass: 'derived', goal: [bGp(neg(x), neg(y)), bGp(x, y)], backs: ['spacetimeNumeric sign handling', 'Clifford identity entry'] },
  { id: 'st-du-rev', theory: 'SpacetimeWords', klass: 'derived', goal: [bDu(bRev(bDu(x))), bRev(neg(x))], backs: ['spacetimeNumeric', 'SpacetimeWords identity entry'] },
  { id: 'st-boost-rev', theory: 'SpacetimeWords', klass: 'derived', goal: [bRev(bGp(bGp(x, y), bGp(bRev(y), bRev(x)))), bGp(bGp(x, y), bGp(bRev(y), bRev(x)))], backs: ['conceptMap checks.flowCompose boost-rev core', 'corpusChecks.rotorChain'] },
  { id: 'rxn-spectator', theory: 'Reactions', klass: 'derived', goal: [bMix(bMix('ch4', bMix('o2', 'o2')), 'h2'), bMix(bMix('co2', bMix('h2o', 'h2o')), 'h2')], backs: ['conceptMap checks.stoich', 'chemistryBridge', 'Reactions identity entry'] },
  { id: 'rxn-hess-net', theory: 'Reactions', klass: 'derived', goal: [bMix('ch4', 'h2o'), bMix('h2', 'ch3oh')], backs: ['chemistryBridge Hess telescoping', 'Reactions identity entry'] },
  { id: 'pathway-ctx', theory: 'Pathway', klass: 'derived', goal: [bMix(bMix('co', bMix('h2', 'h2')), 'o2'), bMix('ch3oh', 'o2')], backs: ['Pathway entry ordered invariant'] },
  { id: 'ua-step', theory: 'UnaryArithmetic', klass: 'axiom', bare: true, goal: [add(bSucc(x), y), bSucc(add(x, y))], backs: ['UnaryArithmetic entry (succ as unit step)'] }, // E707 bare (see rd-comm): goal is the UnaryArithmetic succ-step axiom itself; probe proved 1-step replay-confirmed (register held only ground instances, no isolated form)
  { id: 'gw-cancel', theory: 'GroupWords', klass: 'axiom', bare: true, goal: [bMul(x, bInv(x)), 'e'], backs: ['conceptMap checks.wordCancel', 'GroupWords entry'] }, // E706 bare (see rd-comm): 1-step axiom instance, fab-proved; GroupWords def inlined in bridgeDef below
  { id: 'gr-self', theory: 'Grassmann', klass: 'axiom', bare: true, goal: [bWd('g1', 'g1'), 'zero'], backs: ['conceptMap checks.exteriorQ (generator self-wedge)', 'corpusChecks.brst Q^2=0 monomial core'] }, // E706 bare (see rd-comm)
  { id: 'gr-anticomm', theory: 'Grassmann', klass: 'axiom', bare: true, goal: [bWd('g1', 'g2'), neg(bWd('g2', 'g1'))], backs: ['conceptMap checks.exteriorQ (generator anticommutation)', 'corpusChecks.brst/q2Derivation'] }, // E706 bare (see rd-comm): register held no isolated ground anticommutativity (cyclic3/self-pair proved around it)
  { id: 'gr-cyclic3', theory: 'Grassmann', klass: 'derived', goal: [bWd(bWd('g1', 'g2'), 'g3'), bWd(bWd('g2', 'g3'), 'g1')], backs: ['conceptMap checks.exteriorQ (even-permutation sign)', 'diffCohomology monomial core'] },
  { id: 'gr-self-pair', theory: 'Grassmann', klass: 'derived', goal: [bWd(bWd('g1', 'g2'), 'g1'), 'zero'], backs: ['conceptMap checks.exteriorQ (repeated factor in composite monomial)'] },
  { id: 'gr-triple-self', theory: 'Grassmann', klass: 'derived', goal: [bWd(bWd('g1', 'g2'), bWd('g1', 'g2')), 'zero'], backs: ['conceptMap checks.exteriorQ (monomial self-wedge)'] },
  { id: 'gr-self-var', theory: 'Grassmann', klass: 'derived', mint: false, explore: false, goal: [bWd(x, x), 'zero'], backs: ['conceptMap checks.exteriorQ (D^2=0 general self-pair form)', 'semicircle pair: a monomial wedged with itself cancels (E697)', 'nilpotence: self-wedge square-zero form wd(?x,?x)=zero (repeated factor annihilates)', 'E706: universal form underivable in the monomial fragment (axioms ground self-wedge only on g1..g3; no add op to cancel z=neg(z); no axiom/lemma pattern matches wd(?x,?x) except the #917160 reverse loop) — backing rests on gr-self axiom + gr-self-pair/gr-triple-self proved + kernel check; mint:false stops the per-life @180 exhaustion'] }, // E697 general nilpotence form wd(?x,?x)=zero: plain @180 exhausts in a bare fab (probe E697); E706 assist fabs (parent sets incl. #917160/#917144/#917516/#917760, budget 180) never close and the reachable set from wd(?x,?x) under axioms+register lemmas is a 2-cycle not containing zero — underivable as stated, refiled mint:false (was: lemma-assisted like gr-triple-self)
  { id: 'el-daniell', theory: 'Elements', klass: 'axiom', exploreBare: true, goal: [bMix('zn', 'cu2'), bMix('zn2', 'cu')], backs: ['chemistryBridge Daniell cell', 'cliffordCommon electrochem cells'] },
  { id: 'el-half-zn', theory: 'Elements', klass: 'axiom', exploreBare: true, goal: ['zn', bMix('zn2', bMix('em', 'em'))], backs: ['chemistryBridge Zn half-reaction', 'Elements entry (electron species ledger)'] },
  { id: 'el-half-cu', theory: 'Elements', klass: 'axiom', exploreBare: true, goal: [bMix('cu2', bMix('em', 'em')), 'cu'], backs: ['chemistryBridge Cu half-reaction'] },
  { id: 'el-displacement', theory: 'Elements', klass: 'axiom', exploreBare: true, goal: [bMix('mg', 'cu2'), bMix('mg2', 'cu')], backs: ['cliffordCommon activity series (galvanic displacement)'] },
  { id: 'el-water-electrolysis', theory: 'Elements', klass: 'axiom', exploreBare: true, goal: [bMix('h2o', 'h2o'), bMix('h2', bMix('h2', 'o2'))], backs: ['cliffordCommon electrolysis cells'] },
  { id: 'el-daniell-spectator', theory: 'Elements', klass: 'derived', mint: false, goal: [bMix(bMix('zn', 'cu2'), 'h2o'), bMix(bMix('zn2', 'cu'), 'h2o')], backs: ['chemistryBridge stoich spectator context'] },
  { id: 'el-halves-sum', theory: 'Elements', klass: 'derived', mint: false, goal: [bMix(bMix('zn', 'cu2'), bMix('em', 'em')), bMix(bMix('zn2', 'cu'), bMix('em', 'em'))], backs: ['conceptMap Elements entry (EMF as half-reaction difference)'] },
  { id: 'golden-phi-eq', theory: 'Golden', klass: 'axiom', exploreBare: true, goal: [bMul('phi', 'phi'), add('phi', 'one')], backs: ['conceptMap checks.golden (phi^2=phi+1 equational core)', 'corpusChecks.packing golden angle'] }, // E699 Golden lab theory (user: irrationality x^2=p is Diophantine-equational): ring fragment + phi^2=phi+1 axiom-class; lab-loaded like Elements — lane never interns it, derived forms mint:false
  { id: 'golden-cube', theory: 'Golden', klass: 'derived', mint: false, goal: [bMul(bMul('phi', 'phi'), 'phi'), add(add('phi', 'phi'), 'one')], backs: ['Golden lab derivation phi^3=2phi+1 (probe E699: 7-step plain cert, replayed)'] },
  { id: 'golden-sqrt5', theory: 'Golden', klass: 'derived', mint: false, goal: [bMul(add(add('phi', 'phi'), neg('one')), add(add('phi', 'phi'), neg('one'))), add(add('one', 'one'), add(add('one', 'one'), 'one'))], backs: ['sqrt(5)^2=5 with sqrt5=2phi-1 (lemma-assisted: plain @180 exhausts bare, probe E699)'] },
  { id: 'sc-flow-add', theory: 'Scalars', klass: 'axiom', exploreBare: true, goal: [bMul(bSb(x), bSb(y)), bSb(add(x, y))], backs: ['conceptMap checks.flowCompose (parameterised boost-addition core)', 'corpusChecks.spacetimeNumeric/wignerNumeric'] }, // E708 lab axiom-class (Scalars axiom 11): boost(a)boost(b)=boost(a+b) stated in the scalar sort — the former UNBRIDGED flowCompose-parameterised claim, bridged at lab level like golden-phi-eq
  { id: 'sc-flow-inv', theory: 'Scalars', klass: 'derived', mint: false, goal: [bMul(bSb(x), bSb(neg(x))), 'one'], backs: ['boost inverse sb(-a)=sb(a)^-1 (flowCompose rev core at parameter level)'] }, // E708 lab derived mint:false (probe: 3 steps plain, replay-confirmed)
  { id: 'sc-dual-invol', theory: 'Scalars', klass: 'derived', mint: false, goal: [bInv(bInv(x)), x], backs: ['corpusChecks.duality (reciprocal exchange is an involution: inv(inv(?x))=?x)'] }, // E708 lab derived mint:false (probe: 6 steps plain, replay-confirmed; inv-mul distribution sc-inv-mul exhausts plain @180 and is NOT filed — needs a ladder, future work)
  { id: 'sc-winding-add', theory: 'Scalars', klass: 'axiom', exploreBare: true, goal: [bWn(bMul(x, y)), add(bWn(x), bWn(y))], backs: ['winding addition: laps add under composition (rotor words, flowCompose winding kinship)'] }, // E708 lab axiom-class (Scalars axiom 13)
  { id: 'sc-winding-inv', theory: 'Scalars', klass: 'axiom', exploreBare: true, goal: [bWn(bInv(x)), neg(bWn(x))], backs: ['winding orientation reversal: inverse laps negate (semicircle pair orientation)'] }, // E708 lab axiom-class (Scalars axiom 15; derived form exhausts plain @180 unassisted — probe E708b — so stated as the definitional winding axiom)
  { id: 'og-self-var', theory: 'OddGrade', klass: 'axiom', exploreBare: true, goal: [bWd(x, x), 'zero'], backs: ['conceptMap checks.exteriorQ (nilpotence in the odd sort)', 'gr-self-var universal form in its correct sort (Grassmann fragment keeps ground axioms)'] }, // E708 lab axiom-class (OddGrade axiom 2): universal self-wedge over odd elements by declaration
  { id: 'og-anticomm-var', theory: 'OddGrade', klass: 'axiom', exploreBare: true, goal: [bWd(x, y), neg(bWd(y, x))], backs: ['conceptMap checks.exteriorQ (anticommutativity in the odd sort)'] }, // E708 lab axiom-class (OddGrade axiom 3)
  { id: 'og-self-pair', theory: 'OddGrade', klass: 'derived', mint: false, goal: [bWd(bWd('o1', 'o2'), 'o1'), 'zero'], backs: ['conceptMap checks.exteriorQ (repeated factor in a composite monomial, odd-sort derivation)'] }, // E708 lab derived mint:false (probe: 5 steps plain, replay-confirmed)
  { id: 'bd-square', theory: 'Boundary', klass: 'axiom', exploreBare: true, goal: [bBd(bBd(x)), 'zero'], backs: ['conceptMap checks.boundarySquared (incidence form of the double-boundary identity: tetrahedron B2 B1 = 0 exact)', 'corpusChecks.homology/brst boundary cells (boundary of boundary empty)', 'semicircle pair endpoint cancellation (the geometric form of the same identity)'] }, // E714 lab axiom-class (Boundary axiom 10): the corpus boundarySquared identity stated in the chain sort, where bd(bd(?x))=zero is definitional — tied in as an ordinary colony theorem (scouted exploration offers it when Boundary is loaded in-lab, E711 eligibility; the bridge lane never interns the lab theory)
  { id: 'bd-add-form', theory: 'Boundary', klass: 'derived', mint: false, goal: [bBd(add(bBd(x), bBd(y))), 'zero'], backs: ['boundarySquared on sums of chains (boundary of a sum of boundaries is empty — the linearity form)'] }, // E714 lab derived mint:false (probe: 2 steps plain through bd-add linearity, replay-confirmed)
  { id: 'bd-neg-form', theory: 'Boundary', klass: 'derived', mint: false, goal: [bBd(neg(bBd(x))), 'zero'], backs: ['boundarySquared under orientation reversal (a negated boundary still bounds empty)'] }, // E714 lab derived mint:false (probe: 3 steps plain, replay-confirmed)
  { id: 'silt-hom', theory: 'Silt', klass: 'axiom', exploreBare: true, goal: [bPar(bMix(x, y)), add(bPar(x), bPar(y))], backs: ['conceptMap checks.parityRoute homomorphism (concatenation maps to Parity add over all 255 route words)', 'toggle-route syntax: par is pi stated in the library signature'] }, // E717 lab axiom-class (Silt axiom 9): the Pathway->Parity toggle map as an ordinary colony-theory axiom; scouted exploration offers it in-lab (E711), the lane never interns Silt
  { id: 'silt-silent-var', theory: 'Silt', klass: 'derived', mint: false, goal: [bPar(bMix(x, x)), 'zero'], backs: ['conceptMap checks.parityRoute silent silt (aa deposits (2,0) reading parity 00)', 'E020/E021 silt: a backtrack deposits twice and reads zero — the deposit stays silent to parity'] }, // E717 lab derived mint:false (probe: 3 steps plain, replay-confirmed; universal form — any route stepped twice cancels in par while mix keeps both deposits)
  { id: 'silt-order', theory: 'Silt', klass: 'derived', mint: false, goal: [bPar(bMix('r1', 'r2')), bPar(bMix('r2', 'r1'))], backs: ['conceptMap checks.parityRoute order forgotten (pi(ab)=pi(ba) over distinct routes)', 'Pathway order vs Parity commutation: order is exactly what par forgets'] }, // E717 lab derived mint:false (probe: 3 steps plain, replay-confirmed)
  { id: 'wp-hom', theory: 'WordParity', klass: 'axiom', exploreBare: true, goal: [bPar(bMul(x, y)), add(bPar(x), bPar(y))], backs: ['conceptMap checks.parityWords homomorphism (word concatenation maps to Parity add over all 1365 words of length <=5)', 'word-parity syntax: par is the GroupWords-to-Parity toggle map stated in the library signature'] }, // E722 lab axiom-class (WordParity axiom 10): the GroupWords-to-Parity map as an ordinary colony-theory axiom; scouted exploration offers it in-lab (E711), the lane never interns WordParity
  { id: 'wp-square', theory: 'WordParity', klass: 'derived', mint: false, goal: [bPar(bMul(x, x)), 'zero'], backs: ['conceptMap checks.parityWords square-silent (every word squared reads 00; aa has exponent sums (2,0))', 'char-2 gap: a squared word is nontrivial in GroupWords and silent in Parity (f2-self transported along par)'] }, // E722 lab derived mint:false (probe: plain-proved in lab fab, replay-confirmed)
  { id: 'wp-inv', theory: 'WordParity', klass: 'derived', mint: false, goal: [bPar(bInv(x)), bPar(x)], backs: ['conceptMap checks.parityWords inverse-invisible (exponent -1 = +1 mod 2, so pi(w^-1) = pi(w))', 'char-2 gap: genuine inverses in GroupWords, neg collapse in Parity'] }, // E722 lab derived mint:false (probe: 2 steps plain, replay-confirmed)
  { id: 'wp-order', theory: 'WordParity', klass: 'derived', mint: false, goal: [bPar(bMul(x, y)), bPar(bMul(y, x))], backs: ['conceptMap checks.parityWords order forgotten (pi(ab)=pi(ba); commutator aba^-1b^-1 sits in ker pi with exponent sums exactly (0,0) while its GroupWords reduction is nonempty)', 'GroupWords order vs Parity commutation: order is exactly what par forgets'] }, // E722 lab derived mint:false (probe: 3 steps plain in universal form, replay-confirmed)
  { id: 'cat-bind', theory: 'Catalysis', klass: 'axiom', exploreBare: true, goal: [bMix('a', 'c'), 'ac'], backs: ['chemistryBridge catalysis cell bind step (A+C -> AC: substrate in, bound intermediate forms)', 'lab Catalysis cycle axiom 4, defining relation of the presented cycle monoid (E732)'] }, // E732 lab axiom-class (Catalysis axiom 4): the in-leg of the heartbeat cycle; exploreBare like the Elements cores (offered when scouted, lane never interns Catalysis)
  { id: 'cat-release', theory: 'Catalysis', klass: 'axiom', exploreBare: true, goal: ['ac', bMix('p', 'c')], backs: ['chemistryBridge catalysis cell release step (AC -> P+C: product out, catalyst regenerated)', 'lab Catalysis cycle axiom 5, defining relation of the presented cycle monoid (E732)'] }, // E732 lab axiom-class (Catalysis axiom 5): the out-leg of the heartbeat cycle
  { id: 'cat-net', theory: 'Catalysis', klass: 'derived', mint: false, goal: [bMix('a', 'c'), bMix('p', 'c')], backs: ['chemistryBridge catalysis cell net A -> P with catalyst invariant (equational shadow: c on both sides, consumed by bind, regenerated by release; catalyst-total counting itself stays the corpus cell shadow)', 'E640/E731 contrast: spectator forms prove with the carried species deleted (removable, Reactions #917565), cat-net exhausts plain @180 with either cycle leg removed (load-bearing regeneration, probe replayed in suite E732)'] }, // E732 lab derived mint:false (probe: 2 steps plain through both cycle axioms [4,5], replay-confirmed)
  { id: 'st-swap-up', theory: 'Steps', klass: 'axiom', exploreBare: true, goal: [['sw', 'up'], 'dn'], backs: ['conceptMap checks.stepSwap (swap sends an up step to a down step: peaks become valleys at the same position)', 'E739/E740 homology link: sigma is the reflection phi(h)=-h on the height line inducing the chain map phi# ([sigma w] = -[w] in H1)'] }, // E740 lab axiom-class (Steps axiom 5): the in-step of the swap; exploreBare like the Catalysis cores (offered when scouted, lane never interns Steps)
  { id: 'st-swap-hom', theory: 'Steps', klass: 'axiom', exploreBare: true, goal: [['sw', ['mul', '?x', '?y']], ['mul', ['sw', '?x'], ['sw', '?y']]], backs: ['E739 census: sigma is homomorphic on all 3076 splits — the only candidate that fits Monoid without a negative sign', 'lab Steps homomorphism axiom 7 (definitional of the swap on concatenations)'] }, // E740 lab axiom-class (Steps axiom 7)
  { id: 'st-swap-walk', theory: 'Steps', klass: 'derived', mint: false, goal: [['sw', ['mul', 'up', ['mul', 'up', 'dn']]], ['mul', 'dn', ['mul', 'dn', 'up']]], backs: ['conceptMap checks.stepSwap census (all 1022 walks len<=9: heights negate pointwise, peaks<->valleys same indices, chain(sigma w)=phi#chain(w), C6 winding negated)', 'E740 derived in-lab through the homomorphism axiom applied twice plus the step axioms (probe replayed in suite E740; exhausts plain @180 without the homomorphism axiom)'] }, // E740 lab derived mint:false (probe: plain-proved in lab fab, replay-confirmed)
  { id: 'wc-hom', theory: 'WalkChain', klass: 'axiom', exploreBare: true, goal: [['ch', ['mul', '?x', '?y']], ['add', ['ch', '?x'], ['ch', '?y']]], backs: ['conceptMap checks.zeroChain (E741/E742: the chain reading is concatenation-additive — zero-chain words are exactly the freely reducible ones in census range)', 'lab WalkChain homomorphism axiom 18 (Steps mul read into Boundary add by ch; WordParity par precedent E722)'] }, // E742 lab axiom-class (WalkChain axiom 18): the Steps-to-Boundary reading; scouted exploration offers it in-lab (E711), the lane never interns WalkChain
  { id: 'wc-backtrack', theory: 'WalkChain', klass: 'derived', mint: false, goal: [['ch', ['mul', 'up', 'dn']], 'zero'], backs: ['conceptMap checks.zeroChain mechanism B (nonempty backtrack word with zero chain: coefficients a + (-a) cancel while the word persists — Steps has no mul(up,dn)=e and Silt mix keeps both deposits)', 'silt-silent-var toggle sibling (E717 par(mix(x,x))=zero mod 2); chain-level integer form here in the Boundary sort (E714 add(x,neg x)=zero)'] }, // E742 lab derived mint:false (probe: plain-proved in lab fab through wc-hom + ch step axioms + add inverse, replay-confirmed; exhausts plain @180 without the ch homomorphism axiom — suite E742)
  { id: 'wc-bd-backtrack', theory: 'WalkChain', klass: 'derived', mint: false, goal: [['bd', ['ch', ['mul', 'up', 'dn']]], 'zero'], backs: ['boundary of a backtrack chain is empty (wc-backtrack + bd(zero)=zero; bd-add-form/bd-neg-form E714 linearity siblings)', 'E741 mechanism contrast: zero chain bounds empty trivially, while unit-square loops (chain nonzero, class zero) are the boundary-of-boundary level priced by checks.zeroChain'] }, // E742 lab derived mint:false (probe: plain-proved in lab fab, replay-confirmed)
];
const bridgeDef = (name) => name === 'RelationalDifferences' ? RELATIONAL_THEORY : name === 'GroupWords' ? { name: "GroupWords", signature: { mul: 2, inv: 1, e: 0, g1: 0, g2: 0, g3: 0, g4: 0 }, axioms: [[["mul", ["mul", "?x", "?y"], "?z"], ["mul", "?x", ["mul", "?y", "?z"]]], [["mul", "?x", ["inv", "?x"]], "e"], [["mul", ["inv", "?x"], "?x"], "e"], [["mul", "?x", "e"], "?x"], [["mul", "e", "?x"], "?x"]] } : Object.values(THEOREM_EXAMPLES).find((t) => t.name === name); // E706 GroupWords inline def (canon-identical to the register theory + queueGroupClaimTheorem): lets the bare gw-cancel target intern/mint
export function bridgeStatus(state) { // E691 per-target backing against a live theorem state: proved (job exists) > axiom (theory axiom instance) > pending > absent
  const all = [...(state.jobs || []), ...(state.archive || [])];
  const targets = BRIDGE_TARGETS.map((t) => {
    const ti = (state.theories || []).findIndex((th) => th.name === t.theory);
    if (ti < 0) return { id: t.id, theory: t.theory, klass: t.klass, backing: 'absent', backs: t.backs };
    const key = equationKey(t.goal);
    const keyOf = (j) => j.key || equationKey(j.goal);
    const provedJob = all.find((j) => j.theory === ti && j.status === 'proved' && keyOf(j) === key);
    if (provedJob) return { id: t.id, theory: t.theory, klass: t.klass, backing: 'proved', jobId: provedJob.id, backs: t.backs };
    if ((state.theories[ti].axioms || []).some((ax) => equationKey(ax) === key)) return { id: t.id, theory: t.theory, klass: t.klass, backing: 'axiom', backs: t.backs };
    const pend = all.find((j) => j.theory === ti && (j.status === 'pending' || j.status === 'candidate') && keyOf(j) === key);
    return { id: t.id, theory: t.theory, klass: t.klass, backing: pend ? 'pending' : 'absent', jobId: pend && pend.id, backs: t.backs };
  });
  const counts = { proved: 0, axiom: 0, pending: 0, absent: 0, total: targets.length };
  for (const t of targets) counts[t.backing]++;
  return { targets, counts };
}
export function bridgeGoals(state, maxOut = 16) { // E692 gap minting: derived targets neither proved, axiom-backed, nor already pending (interns a known theory on demand; E706 GroupWords def inlined in bridgeDef so bare gw-cancel mints); E696 also dedupes exhausted (unproved/rejected) jobs in any status — see seenKeys below; E706 bare:true axiom targets mint once as derived goals and assist targets resolve parent jobs by goal + revive their exhausted job once (see loop)
  const st = bridgeStatus(state);
  const seenKeys = new Set([...(state.jobs || []), ...(state.archive || [])].map((j) => (state.theories[j.theory] || {}).name + '|' + (j.key || equationKey(j.goal)))); // E696 exhausted-job wedge (live seed-64005 pass3703 audit: rd-neg-diff archived unproved @180, backing still reads absent, so the lane re-emitted it every cadence turn and enqueue returned the dead job forever — only 2 mints all life): like every other lane's goal generator, dedupe against jobs+archive in ANY status; unproved=terminal (enqueue dedupes forever), the target stays honestly absent in bridgeStatus but the lane advances
  const out = [];
  for (const t of BRIDGE_TARGETS) {
    if (t.klass === 'axiom' && !t.bare) continue; // E706/E707: bare:true axiom forms (rd-comm/gw-cancel/gr-self/gr-anticomm/rd-telescope/ua-step) mint once as ordinary derived goals — register held no isolated instances; a proved+harvested bare entry flips bridgeReport backing axiom->proved (bridgeStatus checks proved first)
    if (t.mint === false) continue; // E694 Elements derived forms are report-only: Elements stays lab-loaded (E652 decision), the lane never cadence-interns it into saved colonies; E706 gr-self-var joins on underivability (see target note)
    const cur = st.targets.find((x) => x.id === t.id);
    if (cur.backing === 'proved' || cur.backing === 'pending') continue;
    if (cur.backing === 'axiom' && !t.bare) continue;
    let ti = (state.theories || []).findIndex((th) => th.name === t.theory);
    if (ti < 0) { const def = bridgeDef(t.theory); if (!def) continue; try { ti = intern(state, def); } catch (e) { continue; } }
    const allJ = [...(state.jobs || []), ...(state.archive || [])];
    let assistParents = [];
    if (Array.isArray(t.assist)) for (const ag of t.assist) { const ak = equationKey(ag); const pj = allJ.find((j) => j.theory === ti && j.status === 'proved' && (j.key || equationKey(j.goal)) === ak); if (pj) assistParents.push(pj.id); } // E706 assist: resolve named parent goals to live proved job ids (register ids drift per life; goals do not)
    if (seenKeys.has(t.theory + '|' + equationKey(t.goal))) { // E696 any-status job (incl. exhausted unproved) already owns this target
      if (t.assist && assistParents.length) { const owned = allJ.find((j) => j.theory === ti && (j.key || equationKey(j.goal)) === equationKey(t.goal) && j.status !== 'proved' && j.status !== 'pending' && j.status !== 'candidate' && !(j.origin && Array.isArray(j.origin.parents) && j.origin.parents.length)); if (owned) { out.push({ theoryId: ti, goal: structuredClone(t.goal), origin: { kind: 'bridge', bridgeId: t.id, backs: t.backs, parents: assistParents }, revive: true, jobId: owned.id }); if (out.length >= maxOut) break; } } // E706 one-time revive: an exhausted pre-assist job (no parents stamped) returns to pending once with assist parents — enqueue would otherwise dedupe-return the dead job forever; stamped parents bar a second revive (E696 terminal semantics preserved)
      continue;
    }
    out.push({ theoryId: ti, goal: structuredClone(t.goal), origin: { kind: 'bridge', bridgeId: t.id, backs: t.backs, ...(assistParents.length ? { parents: assistParents } : {}) } });
    if (out.length >= maxOut) break;
  }
  return out;
}
export function bridgeExploreGoal(state, theoryIdx) { // E710 exploration opening (user: bridges should not need to be queued to be looked into): the first fresh-mint bridge target for one scouted theory, offered inside theoremStep sampling turns when strat.bridgeExplore is synced past the bend (theoremBridgeExplore=0 or pre-bend/unset: never called, no rng drawn, legacy sampling byte-identical). Eligibility mirrors bridgeGoals for that theory minus interning and the E706 revive (revive stays lane-owned); E711 correction: axiom-class mirrors the filed theory presentation and mint:false is the LANE barrier only (cadence colonies never intern lab theories) — neither bars exploration: exploreBare lab axiom cores and mint:false lab derived forms are offered when their theory is scouted (scouting already implies interning), and only gr-self-var (explore:false) is barred; any-status job ownership dedupes (E696) so an exhausted target is looked into once per life, not once per turn. Generation only: the ordinary search/checker still decides provability, exactly like every other lane
  const theory = (state.theories || [])[theoryIdx];
  if (!theory) return null;
  const seen = new Set([...(state.jobs || []), ...(state.archive || [])].filter((j) => j.theory === theoryIdx).map((j) => j.key || equationKey(j.goal)));
  let allJ = null;
  for (const t of BRIDGE_TARGETS) {
    if (t.theory !== theory.name) continue;
    if (t.explore === false) continue; // E711: only gr-self-var (underivable universal in the Grassmann monomial fragment, E706 proof) is exploration-barred
    if (t.klass === 'axiom' && !t.bare && !t.exploreBare) continue; // E711: exploreBare lab axiom cores (Elements reactions, golden-phi-eq, sc-flow-add/sc-winding-*, og universals) offer as one-step goals when scouted, without bare:true lane semantics (bridgeGoals would intern the lab theory into cadence colonies)
    // E711: mint:false does NOT block exploration — it is the bridgeGoals lane barrier only (cadence colonies never intern lab theories past the 12-theory limit; bridgeGoals still skips mint:false unchanged). A scouted theory is already interned, so its lab derived cores (el-daniell-spectator/el-halves-sum, golden-cube/golden-sqrt5, sc-flow-inv/sc-dual-invol, og-self-pair — all lab-proved: E694/E699/E708) are offered here. Report-only was a filing choice, never underivability (user correction, E711)
    if (seen.has(equationKey(t.goal))) continue;
    let assistParents = [];
    if (Array.isArray(t.assist)) { if (!allJ) allJ = [...(state.jobs || []), ...(state.archive || [])]; for (const ag of t.assist) { const ak = equationKey(ag); const pj = allJ.find((j) => j.theory === theoryIdx && j.status === 'proved' && (j.key || equationKey(j.goal)) === ak); if (pj) assistParents.push(pj.id); } }
    return { goal: structuredClone(t.goal), origin: { kind: 'bridge', bridgeId: t.id, backs: t.backs, via: 'explore', ...(assistParents.length ? { parents: assistParents } : {}) } };
  }
  return null;
}

export const integer = (raw) => {
  if (typeof raw === "bigint") return raw;
  if (typeof raw === "number" && Number.isSafeInteger(raw)) return BigInt(raw);
  if (typeof raw === "string" && /^[+-]?[0-9]{1,30}$/.test(raw.trim())) return BigInt(raw.trim());
  throw new Error("Enter an integer of at most 30 digits for each field.");
};
export function fraction(n,d) {
  if (d === 0n) return null;
  let a = n < 0n ? -n : n, b = d < 0n ? -d : d;
  while (b !== 0n) [a,b] = [b,a % b];
  if (d < 0n) a = -a;
  return (n/a) + "/" + (d/a);
}

// Exact receipts for one affine transform: t ↦ scale*t + offset.
export function compareRelationalAffine({ a,b,c,d,scale,offset }) {
  const [pa,pb,pc,pd,k,h] = [a,b,c,d,scale,offset].map(integer);
  const before = [pa-pb,pc-pd], map = (t) => k*t+h;
  const after = [map(pa)-map(pb),map(pc)-map(pd)];
  const [r0,r1] = [fraction(...before),fraction(...after)];
  const [p,q] = before, [p1,q1] = after;
  return { kind: k === 0n ? "collapse" : k === 1n ? "translation" : "scale + translation",
    before: before.map(String), after: after.map(String), diffPreserved: p === p1,
    ratio: { before: r0, after: r1, preserved: r0 === null || r1 === null ? null : p*q1 === p1*q },
    exclusion: q === 0n ? "The original denominator difference is zero." : k === 0n ? "Zero scale collapses the transformed denominator." : null };
}

// ==== inlined from src/tools/relational-query.js (E357 consolidation; imports resolved to locals/imports above) ====
// Compile O(T(x)) = O(x). Replacements are simultaneous, not recursive.
export function compileRelationalQuery(rawTheory, query) {
  const theory = readTheory(rawTheory);
  if (!query || typeof query !== 'object') throw new Error('An observable and a map are required.');
  const observable = readTerm(query.observable, theory.signature);
  const inputs = variables(observable), map = query.map;
  if (!map || typeof map !== 'object' || Array.isArray(map) || !Object.keys(map).length)
    throw new Error('Give at least one input replacement as a JSON object.');
  const replacements = Object.fromEntries(Object.entries(map).map(([key, value]) => {
    if (!inputs.has(key)) throw new Error('Map input ' + key + ' does not occur in the observable.');
    return [key, readTerm(value, theory.signature)];
  }));
  const apply = (t) => Array.isArray(t) ? [t[0], ...t.slice(1).map(apply)] : Object.hasOwn(replacements, t) ? replacements[t] : t;
  const after = readTerm(apply(observable), theory.signature);
  const goal = [after, observable];
  if (termKey(after) === termKey(observable)) throw new Error('This map leaves the expression literally unchanged. Change a replacement to pose a nontrivial query.');
  const note = typeof query.note === 'string' ? query.note.trim().slice(0, 400) : '';
  return { theory, goal, query: { observable, map: replacements, note }, parameters: [...variables(after)].filter((v) => !inputs.has(v)) };
}
