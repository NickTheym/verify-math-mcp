#!/usr/bin/env node
// src/mcp-server.js — Zero-dependency stdio MCP server (JSON-RPC 2.0, newline-delimited framing).
// Implements protocolVersion "2024-11-05": initialize, notifications/initialized, ping,
// tools/list, and tools/call. No external SDK dependencies required.
import readline from 'node:readline';
import {
  checkExpression,
  verifyProof,
  checkTolerance,
  checkReaction,
  lookupLemmas,
  listTheories,
} from './checker.js';

const SERVER_INFO = {
  name: 'verify-math-mcp',
  version: '0.1.0',
};
const PROTOCOL_VERSION = '2024-11-05';

const TOOLS = [
  {
    name: 'check_expression',
    description:
      'Statically validate a typed mathematical/functional expression using dettok. Catches unbound symbols, arity/domain/convention mismatches, ambiguous tensor division, literal division by zero, invalid matrix inverses, non-rotor arguments, and false constant ASSERTs.',
    inputSchema: {
      type: 'object',
      properties: {
        code: { type: 'string', description: 'Expression or program source lines to validate.' },
        varTypes: {
          type: 'object',
          description: 'Optional map of variable name -> type annotation (e.g. {"x":"SCALAR","v3":"VECTOR(3)","r1":"ROTOR"}).',
          additionalProperties: { type: 'string' },
        },
        defsText: { type: 'string', description: 'Optional custom token definitions override.' },
      },
      required: ['code'],
    },
  },
  {
    name: 'verify_proof',
    description:
      'Replay-verify an equational rewrite proof certificate against one of 21 built-in algebraic theories (or a custom theory object). If `certificate` is omitted, searches the 2,168 replay-verified compact lemmas keyed by canonical `theory|equationKey(goal)`.',
    inputSchema: {
      type: 'object',
      properties: {
        theory: {
          description: 'Built-in theory name (e.g. "Monoid", "Group", "Clifford", "Parity", "Grassmann", "Reactions", "Pathway", "RelationalDifferences", "SpacetimeWords", "UnaryArithmetic", "GroupWords") or a custom theory object {name, signature, axioms}.',
        },
        goal: {
          type: 'array',
          description: 'Two-element equation [lhsTerm, rhsTerm] in prefix array AST form, e.g. [["mul","e","?x"], "?x"].',
          minItems: 2,
          maxItems: 2,
        },
        certificate: {
          type: 'object',
          description: 'Optional equational/v1 proof certificate {rule:"equational/v1", steps:[...]}.',
        },
      },
      required: ['theory', 'goal'],
    },
  },
  {
    name: 'check_tolerance',
    description:
      'Honest floating-point comparison and ROPE (Region of Practical Equivalence) verification preserving signed divergence and direction (+1 HIGH, -1 LOW, 0 EXACT). Modes: abs, rel, rope, overlap, connect, hdi.',
    inputSchema: {
      type: 'object',
      properties: {
        mode: {
          type: 'string',
          enum: ['abs', 'rel', 'rope', 'overlap', 'connect', 'hdi'],
          description: 'Comparison mode.',
        },
        value: { type: 'number', description: 'Observed value (for abs, rel, and optional in-ROPE check).' },
        expected: { type: 'number', description: 'Expected value (for abs, rel).' },
        eps: { type: 'number', description: 'Absolute epsilon bound (for abs).' },
        tol: { type: 'number', description: 'Relative tolerance bound (for rel).' },
        mu: { type: 'number', description: 'ROPE center (for rope, hdi).' },
        sigma: { type: 'number', description: 'ROPE half-width > 0 (for rope, hdi).' },
        hdiLo: { type: 'number', description: 'Lower HDI bound (for hdi).' },
        hdiHi: { type: 'number', description: 'Upper HDI bound (for hdi).' },
        a: { description: 'Interval [lo,hi] or {lo,hi} (for overlap, connect).' },
        b: { description: 'Interval [lo,hi] or {lo,hi} (for overlap, connect).' },
      },
      required: ['mode'],
    },
  },
  {
    name: 'check_reaction',
    description:
      'Verify exact element-by-element atom and electric-charge conservation for a chemical reaction (44 built-in species including common ions, plus optional customSpecies). Accepts either an equation string (e.g. "4 Fe + 3 O2 -> 2 Fe2O3") or reactants/products arrays.',
    inputSchema: {
      type: 'object',
      properties: {
        equation: { type: 'string', description: 'Chemical equation string, e.g. "CH4 + 2 O2 -> CO2 + 2 H2O" or "Zn + Cu2+ -> Zn2+ + Cu".' },
        reactants: { type: 'array', items: { type: 'string' }, description: 'Alternative: list of reactant species.' },
        products: { type: 'array', items: { type: 'string' }, description: 'Alternative: list of product species.' },
        customSpecies: {
          type: 'object',
          description: 'Optional extra species map, e.g. {"h2o2":{"H":2,"O":2}}.',
        },
      },
    },
  },
  {
    name: 'lookup_lemmas',
    description:
      'Search the pruned, collision-free library of 2,168 replay-verified compact equational lemmas (keyed by canonical `theory|equationKey(goal)`).',
    inputSchema: {
      type: 'object',
      properties: {
        theory: { type: 'string', description: 'Optional theory name filter.' },
        query: { type: 'string', description: 'Optional substring filter on formatted equation or canonical key.' },
        limit: { type: 'integer', description: 'Maximum results (1..100, default 10).' },
        maxNodes: { type: 'integer', description: 'Maximum AST node count LHS+RHS (default 16).' },
      },
    },
  },
  {
    name: 'list_theories',
    description: 'List all built-in equational theories, their symbol/axiom counts, and how many compact verified lemmas are bundled for each.',
    inputSchema: {
      type: 'object',
      properties: {},
    },
  },
];

const HANDLERS = {
  check_expression: checkExpression,
  verify_proof: verifyProof,
  check_tolerance: checkTolerance,
  check_reaction: checkReaction,
  lookup_lemmas: lookupLemmas,
  list_theories: listTheories,
};

function send(obj) {
  process.stdout.write(`${JSON.stringify(obj)}\n`);
}

function handleRequest(msg) {
  if (!msg || typeof msg !== 'object') return;
  const { id, method, params } = msg;

  // Notifications have no id and require no response.
  if (id === undefined || id === null) return;

  try {
    if (method === 'initialize') {
      send({
        jsonrpc: '2.0',
        id,
        result: {
          protocolVersion: PROTOCOL_VERSION,
          capabilities: { tools: {} },
          serverInfo: SERVER_INFO,
        },
      });
    } else if (method === 'ping') {
      send({ jsonrpc: '2.0', id, result: {} });
    } else if (method === 'tools/list') {
      send({ jsonrpc: '2.0', id, result: { tools: TOOLS } });
    } else if (method === 'tools/call') {
      const name = params && params.name;
      const args = (params && params.arguments) || {};
      const fn = HANDLERS[name];
      if (!fn) {
        send({
          jsonrpc: '2.0',
          id,
          error: { code: -32601, message: `Unknown tool: ${name}` },
        });
        return;
      }
      try {
        const result = fn(args);
        send({
          jsonrpc: '2.0',
          id,
          result: {
            content: [{ type: 'text', text: JSON.stringify(result, null, 2) }],
            isError: false,
          },
        });
      } catch (toolErr) {
        send({
          jsonrpc: '2.0',
          id,
          result: {
            content: [{ type: 'text', text: JSON.stringify({ error: toolErr.message }) }],
            isError: true,
          },
        });
      }
    } else {
      send({
        jsonrpc: '2.0',
        id,
        error: { code: -32601, message: `Method not found: ${method}` },
      });
    }
  } catch (err) {
    send({
      jsonrpc: '2.0',
      id,
      error: { code: -32603, message: err.message || 'Internal error' },
    });
  }
}

const rl = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
rl.on('line', (line) => {
  const trimmed = line.trim();
  if (!trimmed) return;
  try {
    handleRequest(JSON.parse(trimmed));
  } catch (err) {
    send({ jsonrpc: '2.0', id: null, error: { code: -32700, message: `Parse error: ${err.message}` } });
  }
});
