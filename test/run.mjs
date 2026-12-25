// test/run.mjs — Comprehensive verification suite for verify-math-mcp.
// Zero dependencies (uses node:assert and node:child_process).
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { spawn, spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import {
  checkExpression,
  verifyProof,
  checkTolerance,
  checkReaction,
  lookupLemmas,
  listTheories,
} from '../src/index.js';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(__dirname, '..');
const CLI = path.join(ROOT, 'src', 'cli.js');
const MCP = path.join(ROOT, 'src', 'mcp-server.js');

let passed = 0;
async function test(name, fn) {
  await fn();
  passed++;
  console.log(`ok ${name}`);
}

// 1. No global window pollution from adapters
await test('no globalThis.window pollution', () => {
  assert.equal(globalThis.window, undefined);
});

// 2. checkExpression (dettok)
await test('expr: valid rotor sandwich passes', () => {
  const r = checkExpression({
    code: 'q = rot_fwd(r1, v3)',
    varTypes: { r1: 'ROTOR', v3: 'VECTOR(3)' },
  });
  assert.equal(r.valid, true);
  assert.equal(r.status, 'VALID');
  assert.equal(r.errors.length, 0);
});

await test('expr: catches literal zero division', () => {
  const r = checkExpression({ code: 'q = x / 0', varTypes: { x: 'SCALAR' } });
  assert.equal(r.valid, false);
  assert.ok(r.errors.length > 0);
});

await test('expr: catches non-rotor in rot_fwd', () => {
  const r = checkExpression({
    code: 'q = rot_fwd(w, v3)',
    varTypes: { w: 'VECTOR(3)', v3: 'VECTOR(3)' },
  });
  assert.equal(r.valid, false);
  assert.equal(r.errors[0].code, 'ERR_NOT_A_ROTOR');
});

await test('expr: catches non-square matrix inverse', () => {
  const r = checkExpression({ code: 'q = inv_mat(m)', varTypes: { m: 'MATRIX' } });
  assert.equal(r.valid, false);
  assert.equal(r.errors[0].code, 'ERR_NON_SQUARE_INV');
});

await test('expr: catches false constant ASSERT', () => {
  const r = checkExpression({ code: 'ASSERT(2 + 2 == 5)' });
  assert.equal(r.valid, false);
  assert.equal(r.errors[0].code, 'ERR_ASSERT_FAILED');
});

await test('expr: sidelines shape conflict with note', () => {
  const r = checkExpression({
    code: 'q = v3 + v4',
    varTypes: { v3: 'VECTOR(3)', v4: 'VECTOR(4)' },
  });
  assert.equal(r.valid, true);
  assert.equal(r.shapeNotes.length, 1);
});

// 3. listTheories + lookupLemmas + verifyProof (ALL 2,168 compact lemmas!)
await test('listTheories returns 21 theories and 2,168 compact lemmas', () => {
  const r = listTheories();
  assert.equal(r.totalTheories, 21);
  assert.equal(r.totalCompactLemmas, 2168);
});

await test('compact lemma pack has zero duplicate canonical keys', () => {
  const pack = JSON.parse(fs.readFileSync(path.join(ROOT, 'data', 'compact-lemmas.json'), 'utf8'));
  const keys = new Set(pack.lemmas.map((l) => l.key));
  assert.equal(keys.size, pack.lemmas.length);
});

await test('verifyProof replays ALL 2,168 compact lemmas with 0 failures', () => {
  const pack = JSON.parse(fs.readFileSync(path.join(ROOT, 'data', 'compact-lemmas.json'), 'utf8'));
  for (const l of pack.lemmas) {
    const r = verifyProof({ theory: l.theory, goal: l.goal, certificate: l.certificate });
    assert.equal(r.confirmed, true, `Failed replay for ${l.key}: ${r.detail}`);
  }
});

await test('verifyProof auto-loads verified certificate from pack when omitted', () => {
  const r = verifyProof({
    theory: 'Group',
    goal: [['mul', ['mul', '?r', '?s'], ['mul', ['inv', '?s'], ['inv', '?r']]], 'e'],
  });
  assert.equal(r.confirmed, true);
  assert.equal(r.source, 'compact-lemma-pack');
  assert.ok(r.steps >= 1);
});

await test('verifyProof rejects forged empty certificate for non-trivial goal', () => {
  const r = verifyProof({
    theory: 'Group',
    goal: [['mul', ['mul', '?r', '?s'], ['mul', ['inv', '?s'], ['inv', '?r']]], 'e'],
    certificate: { rule: 'equational/v1', steps: [] },
  });
  assert.equal(r.confirmed, false);
});

await test('verifyProof accepts custom theory object', () => {
  const custom = {
    name: 'TinyIdem',
    signature: { f: 1 },
    axioms: [[['f', ['f', '?x']], ['f', '?x']]],
  };
  const r = verifyProof({
    theory: custom,
    goal: [['f', ['f', '?a']], ['f', '?a']],
    certificate: {
      rule: 'equational/v1',
      steps: [{ axiom: 0, reverse: false, path: [], subst: { '?x': '?a' } }],
    },
  });
  assert.equal(r.confirmed, true);
});

await test('lookupLemmas filters by theory and respects limit', () => {
  const r = lookupLemmas({ theory: 'Clifford', query: 'rev', limit: 5 });
  assert.equal(r.returned, 5);
  assert.ok(r.lemmas.every((l) => l.theory === 'Clifford'));
});

// 4. checkTolerance (ElementalTolerance)
await test('tolerance: abs band detects inside and signed direction', () => {
  const inside = checkTolerance({ mode: 'abs', value: 1.0005, expected: 1.0, eps: 0.001 });
  assert.equal(inside.inside, true);
  assert.equal(inside.dir, 1);
  const outside = checkTolerance({ mode: 'abs', value: 0.9, expected: 1.0, eps: 0.01 });
  assert.equal(outside.inside, false);
  assert.equal(outside.dir, -1);
});

await test('tolerance: rel band refuses expected == 0', () => {
  assert.throws(() => checkTolerance({ mode: 'rel', value: 0.1, expected: 0, tol: 0.01 }));
});

await test('tolerance: hdi-rope accept/reject/undecided verdicts', () => {
  assert.equal(checkTolerance({ mode: 'hdi', hdiLo: -0.05, hdiHi: 0.05, mu: 0, sigma: 0.1 }).verdict, 'accept');
  assert.equal(checkTolerance({ mode: 'hdi', hdiLo: 0.5, hdiHi: 0.6, mu: 0, sigma: 0.1 }).verdict, 'reject');
  assert.equal(checkTolerance({ mode: 'hdi', hdiLo: 0.05, hdiHi: 0.2, mu: 0, sigma: 0.1 }).verdict, 'undecided');
});

await test('tolerance: rope overlap and connect', () => {
  const ov = checkTolerance({ mode: 'overlap', a: [0, 2], b: [1, 3] });
  assert.equal(ov.connected, true);
  assert.equal(ov.width, 1);
  const cn = checkTolerance({ mode: 'connect', a: [0, 2], b: [1, 3] });
  assert.equal(cn.strength, 0.5);
});

// 5. checkReaction (stoichiometry + charge conservation)
await test('reaction: balanced combustion passes', () => {
  const r = checkReaction({ equation: 'CH4 + 2 O2 -> CO2 + 2 H2O' });
  assert.equal(r.balanced, true);
  assert.equal(r.imbalances.length, 0);
});

await test('reaction: catches unbalanced combustion with exact deltas', () => {
  const r = checkReaction({ equation: 'CH4 + O2 -> CO2 + H2O' });
  assert.equal(r.balanced, false);
  assert.equal(r.deltas.H, -2);
  assert.equal(r.deltas.O, 1);
});

await test('reaction: ionic redox passes when atoms AND charge balance', () => {
  const r = checkReaction({ equation: 'Zn + Cu2+ -> Zn2+ + Cu' });
  assert.equal(r.balanced, true);
  assert.equal(r.reactantCounts.Q, 2);
  assert.equal(r.productCounts.Q, 2);
});

await test('reaction: catches charge imbalance even when atoms match', () => {
  const r = checkReaction({ equation: 'Zn + Cu2+ -> Zn + Cu' });
  assert.equal(r.balanced, false);
  assert.ok(r.imbalances.some((i) => i.element === 'Q (charge)' && i.delta === -2));
});

await test('reaction: flags unknown species cleanly and supports customSpecies', () => {
  const bad = checkReaction({ equation: '2 H2O2 -> 2 H2O + O2' });
  assert.equal(bad.balanced, false);
  assert.deepEqual(bad.unknownSpecies, ['h2o2']);
  const good = checkReaction({
    equation: '2 H2O2 -> 2 H2O + O2',
    customSpecies: { h2o2: { H: 2, O: 2 } },
  });
  assert.equal(good.balanced, true);
});

// 6. CLI subprocess tests (exit codes & JSON output)
await test('cli: valid expression exits 0, invalid exits 1', () => {
  const ok = spawnSync(process.execPath, [CLI, 'expr', 'ASSERT(2 * 3 == 6)'], { encoding: 'utf8' });
  assert.equal(ok.status, 0);
  assert.equal(JSON.parse(ok.stdout).valid, true);

  const bad = spawnSync(process.execPath, [CLI, 'expr', 'q = x / 0', '{"x":"SCALAR"}'], { encoding: 'utf8' });
  assert.equal(bad.status, 1);
  assert.equal(JSON.parse(bad.stdout).valid, false);
});

await test('cli: balanced reaction exits 0, unbalanced exits 1', () => {
  const ok = spawnSync(process.execPath, [CLI, 'reaction', '4 Fe + 3 O2 -> 2 Fe2O3'], { encoding: 'utf8' });
  assert.equal(ok.status, 0);
  assert.equal(JSON.parse(ok.stdout).balanced, true);

  const bad = spawnSync(process.execPath, [CLI, 'reaction', 'Fe + O2 -> Fe2O3'], { encoding: 'utf8' });
  assert.equal(bad.status, 1);
  assert.equal(JSON.parse(bad.stdout).balanced, false);
});

// 7. Full MCP stdio JSON-RPC 2.0 round-trip
await test('mcp: initialize, tools/list, tools/call (all 6 tools), and error paths', async () => {
  const requests = [
    { jsonrpc: '2.0', id: 1, method: 'initialize', params: { protocolVersion: '2024-11-05', capabilities: {}, clientInfo: { name: 'test', version: '0.1' } } },
    { jsonrpc: '2.0', method: 'notifications/initialized' },
    { jsonrpc: '2.0', id: 2, method: 'ping' },
    { jsonrpc: '2.0', id: 3, method: 'tools/list' },
    { jsonrpc: '2.0', id: 4, method: 'tools/call', params: { name: 'check_expression', arguments: { code: 'q = x / 0', varTypes: { x: 'SCALAR' } } } },
    { jsonrpc: '2.0', id: 5, method: 'tools/call', params: { name: 'verify_proof', arguments: { theory: 'Monoid', goal: [['mul', ['mul', 'e', '?y'], 'e'], '?y'] } } },
    { jsonrpc: '2.0', id: 6, method: 'tools/call', params: { name: 'check_tolerance', arguments: { mode: 'hdi', hdiLo: -0.02, hdiHi: 0.02, mu: 0, sigma: 0.1 } } },
    { jsonrpc: '2.0', id: 7, method: 'tools/call', params: { name: 'check_reaction', arguments: { equation: '2 SO2 + O2 + 2 H2O -> 2 H2SO4' } } },
    { jsonrpc: '2.0', id: 8, method: 'tools/call', params: { name: 'lookup_lemmas', arguments: { theory: 'Parity', limit: 3 } } },
    { jsonrpc: '2.0', id: 9, method: 'tools/call', params: { name: 'list_theories', arguments: {} } },
    { jsonrpc: '2.0', id: 10, method: 'tools/call', params: { name: 'no_such_tool', arguments: {} } },
    { jsonrpc: '2.0', id: 11, method: 'tools/call', params: { name: 'check_tolerance', arguments: { mode: 'bogus' } } },
  ];

  const stdout = await new Promise((resolve, reject) => {
    const child = spawn(process.execPath, [MCP], { stdio: ['pipe', 'pipe', 'pipe'] });
    let out = '';
    let err = '';
    child.stdout.on('data', (d) => (out += d.toString()));
    child.stderr.on('data', (d) => (err += d.toString()));
    child.on('error', reject);
    child.on('close', (code) => {
      if (code !== 0) reject(new Error(`MCP exited ${code}: ${err}`));
      else resolve(out);
    });
    for (const req of requests) child.stdin.write(JSON.stringify(req) + '\n');
    child.stdin.write('{not valid json\n');
    child.stdin.end();
  });

  const replies = stdout.trim().split('\n').map((l) => JSON.parse(l));
  const byId = new Map(replies.filter((r) => r.id != null).map((r) => [r.id, r]));

  assert.equal(byId.get(1).result.protocolVersion, '2024-11-05');
  assert.equal(byId.get(1).result.serverInfo.name, 'verify-math-mcp');
  assert.deepEqual(byId.get(2).result, {});
  assert.equal(byId.get(3).result.tools.length, 6);

  const parseTool = (id) => JSON.parse(byId.get(id).result.content[0].text);
  assert.equal(parseTool(4).valid, false);
  assert.equal(parseTool(5).confirmed, true);
  assert.equal(parseTool(6).verdict, 'accept');
  assert.equal(parseTool(7).balanced, true);
  assert.equal(parseTool(8).returned, 3);
  assert.equal(parseTool(9).totalTheories, 21);

  assert.equal(byId.get(10).error.code, -32601);
  assert.equal(byId.get(11).result.isError, true);
  assert.ok(replies.some((r) => r.error && r.error.code === -32700));
});

console.log(`\nALL ${passed} TESTS PASSED`);
