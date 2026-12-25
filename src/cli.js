#!/usr/bin/env node
// src/cli.js — Zero-dependency CLI for verify-math-mcp.
import {
  checkExpression,
  verifyProof,
  checkTolerance,
  checkReaction,
  lookupLemmas,
  listTheories,
} from './checker.js';

function printUsage() {
  console.log(`verify-math — deterministic LLM hallucination & math guardrail CLI

Usage:
  verify-math expr '<code string>' ['<varTypes JSON>']
  verify-math proof '<JSON: {"theory":"...","goal":[lhs,rhs],"certificate":{...}}>'
  verify-math tolerance '<JSON: {"mode":"abs|rel|rope|overlap|connect|hdi", ...}>'
  verify-math reaction '<equation string>'   (e.g. "4 Fe + 3 O2 -> 2 Fe2O3")
  verify-math lemmas [--theory NAME] [--query TEXT] [--limit N]
  verify-math theories
  verify-math demo
`);
}

function runDemo() {
  const cases = [
    {
      name: '1. Expression catch: division by literal zero',
      result: checkExpression({ code: 'q = x / 0', varTypes: { x: 'SCALAR' } }),
    },
    {
      name: '2. Expression catch: non-rotor used in rotor sandwich',
      result: checkExpression({ code: 'q = rot_fwd(w, v3)', varTypes: { w: 'VECTOR(3)', v3: 'VECTOR(3)' } }),
    },
    {
      name: '3. Proof replay: verified lemma from compact pack (Group)',
      result: verifyProof({
        theory: 'Group',
        goal: [['mul', ['mul', '?r', '?s'], ['mul', ['inv', '?s'], ['inv', '?r']]], 'e'],
      }),
    },
    {
      name: '4. Tolerance / ROPE: HDI straddling null band withholds decision',
      result: checkTolerance({ mode: 'hdi', hdiLo: 0.05, hdiHi: 0.2, mu: 0, sigma: 0.1 }),
    },
    {
      name: '5. Stoichiometry catch: unbalanced methane combustion',
      result: checkReaction({ equation: 'CH4 + O2 -> CO2 + H2O' }),
    },
    {
      name: '6. Stoichiometry pass: balanced ionic redox (Daniell cell)',
      result: checkReaction({ equation: 'Zn + Cu2+ -> Zn2+ + Cu' }),
    },
  ];
  console.log(JSON.stringify(cases, null, 2));
}

const [, , cmd, ...rest] = process.argv;

try {
  if (!cmd || cmd === '--help' || cmd === '-h') {
    printUsage();
    process.exit(0);
  }
  if (cmd === 'demo') {
    runDemo();
  } else if (cmd === 'theories') {
    console.log(JSON.stringify(listTheories(), null, 2));
  } else if (cmd === 'expr') {
    const code = rest[0];
    const varTypes = rest[1] ? JSON.parse(rest[1]) : {};
    const out = checkExpression({ code, varTypes });
    console.log(JSON.stringify(out, null, 2));
    process.exit(out.valid ? 0 : 1);
  } else if (cmd === 'proof') {
    const payload = JSON.parse(rest[0] || '{}');
    const out = verifyProof(payload);
    console.log(JSON.stringify(out, null, 2));
    process.exit(out.confirmed ? 0 : 1);
  } else if (cmd === 'tolerance') {
    const payload = JSON.parse(rest[0] || '{}');
    console.log(JSON.stringify(checkTolerance(payload), null, 2));
  } else if (cmd === 'reaction') {
    const eq = rest.join(' ');
    const out = checkReaction({ equation: eq });
    console.log(JSON.stringify(out, null, 2));
    process.exit(out.balanced ? 0 : 1);
  } else if (cmd === 'lemmas') {
    const opts = {};
    for (let i = 0; i < rest.length; i++) {
      if (rest[i] === '--theory') opts.theory = rest[++i];
      else if (rest[i] === '--query') opts.query = rest[++i];
      else if (rest[i] === '--limit') opts.limit = Number(rest[++i]);
      else if (rest[i] === '--max-nodes') opts.maxNodes = Number(rest[++i]);
    }
    console.log(JSON.stringify(lookupLemmas(opts), null, 2));
  } else {
    console.error(`Unknown command: ${cmd}`);
    printUsage();
    process.exit(2);
  }
} catch (err) {
  console.error(JSON.stringify({ error: err.message }, null, 2));
  process.exit(1);
}
