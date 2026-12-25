#!/usr/bin/env node
// scripts/build-lemmas.mjs — Build a pruned, collision-free, replay-verified lemma pack
// from the proved-theorems archive. Keys every lemma strictly by canonical
// `theoryName|equationKey(goal)` (never bare integer id, because 224 (theory, id) keys
// collide across colony resets in the raw archive).
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import {
  checkEquationProof,
  equationKey,
  formatEquation,
  termSize,
} from '../vendor/mk-theorems.js';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(__dirname, '..');
const ARCHIVE_DIR = process.argv[2] || '/home/antigravity/unpacked/archives';
const MAX_GOAL_NODES = Number(process.argv[3] || 16);
const OUT_FILE = path.join(ROOT, 'data', 'compact-lemmas.json');

const manifestPath = path.join(ARCHIVE_DIR, 'proved-theorems.json');
const manifest = JSON.parse(fs.readFileSync(manifestPath, 'utf8'));

// Build raw archive entries list & track exact (theory, id) reuse counts where unambiguous
const rawEntries = [];
for (let i = 0; ; i++) {
  const chunkPath = path.join(ARCHIVE_DIR, `proved-theorems-${String(i).padStart(3, '0')}.json`);
  if (!fs.existsSync(chunkPath)) break;
  const chunk = JSON.parse(fs.readFileSync(chunkPath, 'utf8'));
  for (const e of chunk.theorems || []) rawEntries.push(e);
}

const byCanonical = new Map();
const idOccurrences = new Map();
let totalScanned = 0;
let rejectedInvalid = 0;
let prunedSize = 0;

for (const e of rawEntries) {
  totalScanned++;
  const tn = e._theoryName;
  const idKey = `${tn}|${e.id}`;
  idOccurrences.set(idKey, (idOccurrences.get(idKey) || 0) + 1);
}

// Only count citation frequency for non-colliding (theory, id) keys so counts are honest
const citedCount = new Map();
for (const e of rawEntries) {
  const tn = e._theoryName;
  const seen = new Set();
  for (const s of e.lemmaSources || []) {
    const k = `${tn}|${s}`;
    if (idOccurrences.get(k) === 1 && !seen.has(k)) {
      seen.add(k);
      citedCount.set(k, (citedCount.get(k) || 0) + 1);
    }
  }
  const o = e.origin || {};
  const parents = [];
  if (o.parent != null) parents.push(o.parent);
  if (Array.isArray(o.parents)) parents.push(...o.parents);
  for (const p of parents) {
    const k = `${tn}|${p}`;
    if (idOccurrences.get(k) === 1 && !seen.has(k)) {
      seen.add(k);
      citedCount.set(k, (citedCount.get(k) || 0) + 1);
    }
  }
}

for (const e of rawEntries) {
  const nodes = termSize(e.goal[0]) + termSize(e.goal[1]);
  if (nodes > MAX_GOAL_NODES) {
    prunedSize++;
    continue;
  }
  const theory = manifest.theories[e.theory];
  const check = checkEquationProof(theory, e.goal, e.certificate);
  if (!check.confirm) {
    rejectedInvalid++;
    continue;
  }
  const eqKey = equationKey(e.goal);
  const canonical = `${e._theoryName}|${eqKey}`;
  const steps = (e.certificate && e.certificate.steps) || [];
  const idKey = `${e._theoryName}|${e.id}`;
  const citations = idOccurrences.get(idKey) === 1 ? (citedCount.get(idKey) || 0) : null;

  const existing = byCanonical.get(canonical);
  // If same canonical equation ever appears twice, keep the shorter proof certificate
  if (!existing || steps.length < existing.steps) {
    byCanonical.set(canonical, {
      key: canonical,
      theory: e._theoryName,
      goal: e.goal,
      formatted: formatEquation(e.goal),
      nodes,
      steps: steps.length,
      origin: (e.origin && e.origin.kind) || 'unknown',
      citations,
      certificate: e.certificate,
    });
  }
}

const lemmas = [...byCanonical.values()].sort((a, b) => {
  if (a.theory !== b.theory) return a.theory.localeCompare(b.theory);
  const ca = a.citations ?? -1;
  const cb = b.citations ?? -1;
  if (ca !== cb) return cb - ca;
  if (a.nodes !== b.nodes) return a.nodes - b.nodes;
  return a.steps - b.steps;
});

const byTheory = {};
for (const l of lemmas) {
  byTheory[l.theory] = (byTheory[l.theory] || 0) + 1;
}

const payload = {
  format: 'verify-math-lemmas/v1',
  keyScheme: 'theoryName|equationKey(goal)',
  maxGoalNodes: MAX_GOAL_NODES,
  sourceArchiveStats: {
    scanned: totalScanned,
    prunedBySize: prunedSize,
    rejectedInvalid,
    keptUniqueCanonical: lemmas.length,
    collidingRawIdsAvoided: [...idOccurrences.values()].filter((c) => c > 1).length,
  },
  byTheory,
  theories: manifest.theories,
  lemmas,
};

fs.mkdirSync(path.dirname(OUT_FILE), { recursive: true });
fs.writeFileSync(OUT_FILE, JSON.stringify(payload));
const bytes = fs.statSync(OUT_FILE).size;
console.log(JSON.stringify({
  outFile: OUT_FILE,
  bytes,
  mb: +(bytes / 1e6).toFixed(2),
  ...payload.sourceArchiveStats,
  byTheory,
}, null, 2));
