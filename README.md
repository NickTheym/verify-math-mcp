# verify-math-mcp

*Making a proof, checking it twice.*

Zero-dependency, deterministic verification toolkit and stdio **MCP server** for catching LLM math, type, proof, tolerance, and stoichiometry hallucinations in pure Node.js (`>= 18`). No coal, just replayable certificates.

## What's Inside

All 4 core engines are vendored verbatim (untouched) from the verified workbench and wrapped behind clean ESM interfaces with zero `globalThis.window` pollution:

1. **`check_expression`** (`vendor/dettok.js`) — Static typed BNF checker catching unbound symbols, arity/domain/convention mismatches, ambiguous tensor division, literal zero division, invalid matrix inverses, non-rotor arguments, and false constant `ASSERT(...)`.
2. **`verify_proof`** (`vendor/mk-theorems.js`) — Zero-trust equational proof replayer (`equational/v1`) across **21 built-in algebraic theories** (or custom theory objects). When `certificate` is omitted, looks up and replays from the bundled **2,168 compact lemmas**.
3. **`check_tolerance`** (`vendor/tolerance.js`) — Honest floating-point & ROPE comparison (`abs`, `rel`, `rope`, `overlap`, `connect`, `hdi`) keeping signed divergence and direction (`+1 HIGH`, `-1 LOW`, `0 EXACT`).
4. **`check_reaction`** (`vendor/clifford-patterns.js`) — Exact element and electric-charge (`Q`) conservation checker across **44 built-in species** (including common ions) plus `customSpecies`.
5. **`lookup_lemmas`** — Search the pruned, **collision-free** lemma pack (`data/compact-lemmas.json`, **1.34 MB**), keyed strictly by canonical `theory|equationKey(goal)` rather than raw integer IDs.
6. **`list_theories`** — List built-in theories, symbol/axiom counts, and bundled lemma counts.

## Quick Start

```bash
# Run the full test suite (includes replaying all 2,168 lemmas + MCP stdio round-trip)
npm test

# Run the built-in hallucination-catch demo
npm run demo

# CLI examples
node ./src/cli.js expr 'q = x / 0' '{"x":"SCALAR"}'
node ./src/cli.js reaction 'CH4 + O2 -> CO2 + H2O'
node ./src/cli.js reaction 'Zn + Cu2+ -> Zn2+ + Cu'
node ./src/cli.js tolerance '{"mode":"hdi","hdiLo":0.05,"hdiHi":0.2,"mu":0,"sigma":0.1}'
node ./src/cli.js lemmas --theory Group --limit 5
node ./src/cli.js theories
```

## MCP Client Configuration (stdio)

```json
{
  "mcpServers": {
    "verify-math": {
      "command": "node",
      "args": ["/path/to/verify-math-mcp/src/mcp-server.js"]
    }
  }
}
```

## Library Usage

```js
import {
  checkExpression,
  verifyProof,
  checkTolerance,
  checkReaction,
  lookupLemmas,
  listTheories,
} from './src/index.js';

checkExpression({ code: 'q = rot_fwd(r1, v3)', varTypes: { r1: 'ROTOR', v3: 'VECTOR(3)' } });
checkReaction({ equation: '4 Fe + 3 O2 -> 2 Fe2O3' });
checkTolerance({ mode: 'hdi', hdiLo: -0.05, hdiHi: 0.05, mu: 0, sigma: 0.1 });
verifyProof({ theory: 'Group', goal: [['mul', ['mul', '?r', '?s'], ['mul', ['inv', '?s'], ['inv', '?r']]], 'e'] });
```

## Rebuilding the Lemma Pack

```bash
npm run build:lemmas
# Optionally pass archive directory and max AST node count:
node ./scripts/build-lemmas.mjs /path/to/archives 16
```

Every lemma is replay-verified with `checkEquationProof` at build time and deduplicated under `theoryName|equationKey(goal)` (eliminating the 224 colliding raw `(theory, id)` keys from colony resets in the source archive).
