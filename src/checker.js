// src/checker.js — Core deterministic verification functions wrapping the vendored engines.
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { dettok, tolerance } from './adapters.js';
import {
  THEOREM_EXAMPLES,
  RELATIONAL_THEORY,
  checkEquationProof,
  readTheory,
  readEquation,
  equationKey,
  formatEquation,
} from '../vendor/mk-theorems.js';
import { EXT_SPECIES } from '../vendor/clifford-patterns.js';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const LEMMAS_PATH = path.resolve(__dirname, '..', 'data', 'compact-lemmas.json');

// Lazy-loaded lemma pack (2,168 compact canonical-keyed theorems, 1.34 MB)
let _lemmaPack = null;
let _lemmaByKey = null;

function getLemmaPack() {
  if (!_lemmaPack) {
    _lemmaPack = JSON.parse(fs.readFileSync(LEMMAS_PATH, 'utf8'));
    _lemmaByKey = new Map();
    for (const l of _lemmaPack.lemmas) {
      _lemmaByKey.set(l.key, l);
    }
  }
  return _lemmaPack;
}

// Unified theory registry: archived manifest theories + THEOREM_EXAMPLES + RELATIONAL_THEORY
let _theoriesByName = null;
function getTheoriesMap() {
  if (!_theoriesByName) {
    _theoriesByName = new Map();
    const pack = getLemmaPack();
    for (const t of pack.theories || []) _theoriesByName.set(t.name, t);
    if (RELATIONAL_THEORY && RELATIONAL_THEORY.name && !_theoriesByName.has(RELATIONAL_THEORY.name)) {
      _theoriesByName.set(RELATIONAL_THEORY.name, RELATIONAL_THEORY);
    }
    for (const t of Object.values(THEOREM_EXAMPLES || {})) {
      if (t && t.name && !_theoriesByName.has(t.name)) _theoriesByName.set(t.name, t);
    }
  }
  return _theoriesByName;
}

function resolveTheory(theory) {
  if (typeof theory === 'string') {
    const map = getTheoriesMap();
    const exact = map.get(theory);
    if (exact) return exact;
    // Case-insensitive lookup convenience
    const lower = theory.toLowerCase();
    for (const [k, v] of map) {
      if (k.toLowerCase() === lower) return v;
    }
    throw new Error(`Unknown built-in theory "${theory}". Available: ${[...map.keys()].sort().join(', ')}`);
  }
  return readTheory(theory);
}

/**
 * 1. Static expression & dimensional/domain/scale/zero-div/rotor checker (dettok).
 */
export function checkExpression({ code, varTypes = {}, defsText } = {}) {
  if (typeof code !== 'string' || !code.trim()) {
    throw new Error('checkExpression requires a non-empty `code` string.');
  }
  const opts = { varTypes: varTypes && typeof varTypes === 'object' ? varTypes : {} };
  if (typeof defsText === 'string' && defsText.trim()) opts.defsText = defsText;
  const res = dettok.tokenize(code, opts);
  return {
    tool: 'check_expression',
    valid: res.status === 'VALID',
    status: res.status,
    errors: (res.errors || []).map((e) => ({
      code: e.code || 'ERR_UNKNOWN',
      message: e.msg || e.message || String(e),
      pos: e.pos ?? null,
      line: e.line ?? null,
    })),
    statements: (res.stmts || []).map((s) => ({
      kind: s.kind,
      type: s.type || null,
      ascii: s.ascii || null,
      status: s.status || null,
    })),
    shapeNotes: res.shapeNotes || [],
  };
}

/**
 * 2. Zero-trust equational proof checker (mk-theorems checkEquationProof).
 *    If `certificate` is omitted and `theory` is a built-in name, checks the
 *    canonical lemma pack for a replay-verified proof certificate.
 */
export function verifyProof({ theory, goal, certificate } = {}) {
  if (theory == null) throw new Error('verifyProof requires `theory` (name or theory object).');
  if (!Array.isArray(goal) || goal.length !== 2) {
    throw new Error('verifyProof requires `goal` as a 2-element array [lhsTerm, rhsTerm].');
  }

  const th = resolveTheory(theory);
  const readCtx = readTheory(th);
  const validatedGoal = readEquation(goal, readCtx.signature);
  const canonicalKey = `${readCtx.name}|${equationKey(validatedGoal)}`;

  // If no certificate supplied, try verified lemma pack (still replayed through checkEquationProof!)
  let cert = certificate;
  let source = 'supplied';
  if (cert == null) {
    getLemmaPack();
    const hit = _lemmaByKey.get(canonicalKey);
    if (!hit) {
      return {
        tool: 'verify_proof',
        confirmed: false,
        theory: readCtx.name,
        canonicalKey,
        formattedGoal: formatEquation(validatedGoal),
        source: 'none',
        detail: 'No certificate supplied and goal not found in compact lemma pack.',
      };
    }
    cert = hit.certificate;
    source = 'compact-lemma-pack';
  }

  const result = checkEquationProof(readCtx, validatedGoal, cert);
  return {
    tool: 'verify_proof',
    confirmed: Boolean(result.confirm),
    theory: readCtx.name,
    canonicalKey,
    formattedGoal: formatEquation(validatedGoal),
    source,
    steps: result.confirm && Array.isArray(cert?.steps) ? cert.steps.length : null,
    detail: result.detail,
  };
}

/**
 * 3. Honest numerical tolerance, FP-dust, and ROPE / HDI decision checker (ElementalTolerance).
 */
export function checkTolerance(params = {}) {
  const { mode = 'abs' } = params;
  switch (mode) {
    case 'abs':
    case 'band': {
      const r = tolerance.band(params.value, params.expected, params.eps);
      return { tool: 'check_tolerance', mode: 'abs', ...r };
    }
    case 'rel':
    case 'bandRel': {
      const r = tolerance.bandRel(params.value, params.expected, params.tol);
      return { tool: 'check_tolerance', mode: 'rel', ...r };
    }
    case 'rope': {
      const interval = tolerance.rope(params.mu, params.sigma);
      const inside = typeof params.value === 'number'
        ? tolerance.inRope(params.value, params.mu, params.sigma)
        : null;
      return { tool: 'check_tolerance', mode: 'rope', interval, value: params.value ?? null, inside };
    }
    case 'overlap': {
      const ov = tolerance.ropeOverlap(params.a, params.b);
      return { tool: 'check_tolerance', mode: 'overlap', ...ov };
    }
    case 'connect': {
      const cn = tolerance.ropeConnect(params.a, params.b);
      return { tool: 'check_tolerance', mode: 'connect', ...cn };
    }
    case 'hdi':
    case 'hdiRope': {
      const dec = tolerance.hdiRopeDecision(params.hdiLo, params.hdiHi, params.mu, params.sigma);
      return { tool: 'check_tolerance', mode: 'hdi', ...dec };
    }
    default:
      throw new Error(`Unknown checkTolerance mode "${mode}". Use: abs, rel, rope, overlap, connect, hdi.`);
  }
}

// Normalize chemical species alias (e.g. "Cu2+" -> "cu2", "e-" -> "em", "OH-" -> "oh", "SO4^2-" -> "so4", "H+" -> "h1", "Cl-" -> "cl1")
const SPECIES_ALIASES = Object.freeze({
  'e-': 'em',
  'e': 'em',
  'h+': 'h1',
  'na+': 'na1',
  'k+': 'k1',
  'ca2+': 'ca2',
  'mg2+': 'mg2',
  'zn2+': 'zn2',
  'cu2+': 'cu2',
  'al3+': 'al3',
  'fe2+': 'fe2',
  'oh-': 'oh',
  'cl-': 'cl1',
  'so42-': 'so4',
  'so4^2-': 'so4',
  'so4--': 'so4',
});

function normalizeSpeciesToken(raw) {
  const s = String(raw).trim();
  const low = s.toLowerCase();
  if (SPECIES_ALIASES[low]) return SPECIES_ALIASES[low];
  return low;
}

function parseReactionSide(sideStr) {
  const terms = [];
  for (const part of sideStr.split('+')) {
    const trimmed = part.trim();
    if (!trimmed) continue;
    // Match optional leading integer coefficient + species (preserve trailing +/- for ions)
    const m = /^(\d+)\s*\*?\s*(.+)$/.exec(trimmed);
    if (m) {
      const coeff = Number(m[1]);
      if (!Number.isInteger(coeff) || coeff <= 0 || coeff > 1000) {
        throw new Error(`Invalid stoichiometric coefficient in "${trimmed}"`);
      }
      const sp = normalizeSpeciesToken(m[2]);
      for (let i = 0; i < coeff; i++) terms.push(sp);
    } else {
      terms.push(normalizeSpeciesToken(trimmed));
    }
  }
  return terms;
}

/**
 * 4. Exact atom & charge conservation checker for chemical reactions.
 *    Supports either `equation: "4 Fe + 3 O2 -> 2 Fe2O3"` or `{ reactants: [...], products: [...] }`.
 */
export function checkReaction({ equation, reactants, products, customSpecies = {} } = {}) {
  let lhs = reactants;
  let rhs = products;
  if (typeof equation === 'string' && equation.trim()) {
    const parts = equation.split(/->|=>|→|=/);
    if (parts.length !== 2) {
      throw new Error('Reaction equation must have exactly one arrow ("->", "=>", "→", or "=").');
    }
    lhs = parseReactionSide(parts[0]);
    rhs = parseReactionSide(parts[1]);
  }
  if (!Array.isArray(lhs) || !Array.isArray(rhs)) {
    throw new Error('checkReaction requires either `equation` string or `reactants` and `products` arrays.');
  }

  const dict = { ...EXT_SPECIES };
  for (const [k, v] of Object.entries(customSpecies || {})) {
    dict[normalizeSpeciesToken(k)] = v;
  }

  const sumSide = (list) => {
    const counts = {};
    const unknown = [];
    for (const raw of list) {
      const sp = normalizeSpeciesToken(raw);
      const spec = dict[sp];
      if (!spec) {
        unknown.push(raw);
        continue;
      }
      for (const [el, n] of Object.entries(spec)) {
        counts[el] = (counts[el] || 0) + n;
      }
    }
    return { counts, unknown };
  };

  const L = sumSide(lhs);
  const R = sumSide(rhs);
  const unknownSpecies = [...new Set([...L.unknown, ...R.unknown])];
  const elements = [...new Set([...Object.keys(L.counts), ...Object.keys(R.counts)])].sort();
  const deltas = {};
  const imbalances = [];
  for (const el of elements) {
    const lv = L.counts[el] || 0;
    const rv = R.counts[el] || 0;
    const d = rv - lv;
    deltas[el] = d;
    if (d !== 0) {
      imbalances.push({
        element: el === 'Q' ? 'Q (charge)' : el,
        reactants: lv,
        products: rv,
        delta: d,
      });
    }
  }

  return {
    tool: 'check_reaction',
    balanced: unknownSpecies.length === 0 && imbalances.length === 0,
    unknownSpecies,
    reactantCounts: L.counts,
    productCounts: R.counts,
    deltas,
    imbalances,
    knownSpeciesCount: Object.keys(dict).length,
  };
}

/**
 * 5. Search the pruned, canonical-keyed, replay-verified lemma pack.
 */
export function lookupLemmas({ theory, query = '', limit = 10, maxNodes = 16 } = {}) {
  const pack = getLemmaPack();
  const q = String(query || '').toLowerCase().trim();
  const thFilter = theory ? resolveTheory(theory).name : null;
  const maxN = Number.isFinite(Number(maxNodes)) ? Number(maxNodes) : 16;
  const cap = Math.max(1, Math.min(100, Number(limit) || 10));

  const matches = [];
  for (const l of pack.lemmas) {
    if (thFilter && l.theory !== thFilter) continue;
    if (l.nodes > maxN) continue;
    if (q && !l.formatted.toLowerCase().includes(q) && !l.key.toLowerCase().includes(q)) continue;
    matches.push({
      key: l.key,
      theory: l.theory,
      formatted: l.formatted,
      nodes: l.nodes,
      steps: l.steps,
      origin: l.origin,
      citations: l.citations,
      goal: l.goal,
      certificate: l.certificate,
    });
    if (matches.length >= cap) break;
  }

  return {
    tool: 'lookup_lemmas',
    totalInPack: pack.lemmas.length,
    returned: matches.length,
    lemmas: matches,
  };
}

/**
 * 6. List built-in equational theories and compact lemma counts.
 */
export function listTheories() {
  const pack = getLemmaPack();
  const map = getTheoriesMap();
  const list = [...map.values()]
    .map((t) => ({
      name: t.name,
      symbols: Object.keys(t.signature || {}).length,
      axioms: (t.axioms || []).length,
      compactLemmas: pack.byTheory[t.name] || 0,
    }))
    .sort((a, b) => a.name.localeCompare(b.name));

  return {
    tool: 'list_theories',
    totalTheories: list.length,
    totalCompactLemmas: pack.lemmas.length,
    theories: list,
  };
}
