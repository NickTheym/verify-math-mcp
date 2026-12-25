// E651 — Clifford pattern matching: one algebra as common language across domains.
// Checked finite shadows, classified in src/clifford-patterns.md. Patterns:
//  P1 exchange split: gp product = symmetric (dot/scalar) + antisymmetric (wedge/bivector);
//     matrix split A = sym + antisym is its linear root; GENERIC thermo dynamics needs
//     exactly L antisymmetric (reversible) + M symmetric PSD (entropy production).
//  P2 parity: even versors (rotors) vs odd versors (reflections) in Pin(3) = the molecular
//     point-group operations; R and -R act identically (Spin double cover, double groups).
//  P3 commuting exponentials: same-plane rotors compose by adding angles; Gibbs weights of
//     commuting Hamiltonians multiply. Noncommuting generators are the named failure mode.
//  P4 fermionic Fock/CAR: a_i on occupation subsets obeys {a_i,a_j^dagger}=delta_ij — the
//     same algebra as Slater determinants (chemistry), the E650 SO(10) spinor, and
//     Jordan-Wigner qubits (computation).
//  P5 ring spectra + conservation: cycle Fourier modes (Huckel 2cos vs deconstruction sin,
//     E650); atom-count vector invariant under Reactions mix, preserved by the
//     Pathway -> Reactions order-forgetting quotient.
// Everything here is numeric with tolerance-checked exactness on stated cases — the finite identities are the claims (E701).
// Run: quick() boolean; details() measured numbers.
function popcount(x) { let n = 0; while (x) { n += x & 1; x >>= 1; } return n; }
function gpSign(a, b) { let n = 0; for (let i = 0; i < 3; i++) if ((a >> i) & 1) for (let j = 0; j < 3; j++) if (((b >> j) & 1) && i > j) n++; return n % 2 === 0 ? 1 : -1; }
const mv = (o = {}) => { const v = new Float64Array(8); if (o.s !== undefined) v[0] = o.s; if (o.v) { v[1] = o.v[0]; v[2] = o.v[1]; v[4] = o.v[2]; } if (o.b) { v[3] = o.b[0]; v[5] = o.b[1]; v[6] = o.b[2]; } if (o.p) v[7] = o.p; return v; };
export function gpMul(A, B) { const C = new Float64Array(8); for (let a = 0; a < 8; a++) if (A[a] !== 0) for (let b = 0; b < 8; b++) if (B[b] !== 0) C[a ^ b] += gpSign(a, b) * A[a] * B[b]; return C; }
const mvAdd = (A, B, s = 1) => A.map((x, i) => x + s * B[i]);
const mvScale = (A, s) => A.map((x) => x * s);
const mvErr = (A, B) => Math.max(...A.map((x, i) => Math.abs(x - B[i])));
const mvNorm = (A) => Math.hypot(...A);
const vecOf = (V) => [V[1], V[2], V[4]];
export function mvReverse(V) { const R = new Float64Array(V); R[3] *= -1; R[5] *= -1; R[6] *= -1; R[7] *= -1; return R; }
export function rotorFromBivector(b, theta) { const n = Math.hypot(...b); if (n === 0) return mv({ s: 1 }); const B = mv({ b: b.map((x) => x / n) }); return mvAdd(mv({ s: Math.cos(theta / 2) }), mvScale(B, Math.sin(theta / 2))); }
export function sandwichVec(R, v) { return vecOf(gpMul(gpMul(R, mv({ v })), mvReverse(R))); }
function mvExp(G, terms = 60) { let sum = mv({ s: 1 }), term = mv({ s: 1 }); for (let k = 1; k < terms; k++) { term = mvScale(gpMul(term, G), 1 / k); sum = mvAdd(sum, term); } return sum; }
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
function rodrigues(axis, theta, v) { const k = axis.map((x) => x / Math.hypot(...axis)), c = Math.cos(theta), s = Math.sin(theta), cr = cross(k, v), d = dot(k, v); return v.map((x, i) => x * c + cr[i] * s + k[i] * d * (1 - c)); }

// ---- P1: symmetric/antisymmetric split of the geometric product ----
export function gpExchangeSplit(a, b) {
  const ab = gpMul(mv({ v: a }), mv({ v: b })), ba = gpMul(mv({ v: b }), mv({ v: a }));
  const sym = mvScale(mvAdd(ab, ba), 0.5), anti = mvScale(mvAdd(ab, ba, -1), 0.5);
  return { dotFromSym: sym[0], dotErr: Math.abs(sym[0] - dot(a, b)), symOtherGrades: Math.max(...sym.slice(1).map(Math.abs)), antiScalar: Math.abs(anti[0]), antiVecErr: Math.max(Math.abs(anti[1]), Math.abs(anti[2]), Math.abs(anti[4])), antiBiv: [anti[3], anti[5], anti[6]], wedgeErr: Math.max(Math.abs(anti[3] - (a[0] * b[1] - a[1] * b[0])), Math.abs(anti[5] - (a[0] * b[2] - a[2] * b[0])), Math.abs(anti[6] - (a[1] * b[2] - a[2] * b[1]))) };
}
export function matrixSplit(A) {
  const n = A.length, sym = A.map((r, i) => r.map((x, j) => (x + A[j][i]) / 2)), anti = A.map((r, i) => r.map((x, j) => (x - A[j][i]) / 2));
  let err = 0, symErr = 0, antiErr = 0;
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { err = Math.max(err, Math.abs(sym[i][j] + anti[i][j] - A[i][j])); symErr = Math.max(symErr, Math.abs(sym[i][j] - sym[j][i])); antiErr = Math.max(antiErr, Math.abs(anti[i][j] + anti[j][i])); }
  return { sym, anti, err, symErr, antiErr };
}
// GENERIC finite shadow: reversible L (antisymmetric, L s = 0 degeneracy) + irreversible M (sym PSD, M e = 0): energy conserved exactly, entropy production s^T M s >= 0.
export function genericShadow() {
  const w = [0.3, -0.7, 1.1], s = w.slice(), e = [1, 2, -0.5];
  const cr = (v) => cross(w, v);
  const v0 = (() => { const t = cross(e, [1, 0, 0]); const u = Math.hypot(...t) > 0.5 ? t : cross(e, [0, 1, 0]); const n = Math.hypot(...u); return u.map((x) => x / n); })();
  const M = v0.map((r) => v0.map((c) => r * c));
  const Me = M.map((row) => dot(row, e)), Ls = cr(s), Le = cr(e), Ms = M.map((row) => dot(row, s));
  const xdot = e.map((_, i) => Le[i] + Ms[i]);
  return { energyRate: dot(e, xdot), energyFromReversible: dot(e, Le), entropyRate: dot(s, xdot), entropyFromReversible: dot(s, Le), MpsdMinQuad: dot(s, Ms), v0perpE: Math.abs(dot(v0, e)), MeErr: Math.max(...Me.map(Math.abs)), LsErr: Math.max(...Ls.map(Math.abs)) };
}

// ---- P2: Pin(3) versors = molecular point-group operations; Spin double cover ----
export function reflectionVec(n, v) { const N = mv({ v: n.map((x) => x / Math.hypot(...n)) }); return vecOf(mvScale(gpMul(gpMul(N, mv({ v })), N), -1)); }
export function twoReflectionRotor(nFirst, nSecond) {
  const u = nFirst.map((x) => x / Math.hypot(...nFirst)), w = nSecond.map((x) => x / Math.hypot(...nSecond));
  const R = gpMul(mv({ v: w }), mv({ v: u })); // reflections applied first u then w: versor w*u (odd*odd = even rotor)
  const axis = cross(u, w), phi = Math.acos(Math.min(1, Math.max(-1, dot(u, w))));
  const tests = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [0.3, -0.6, 0.74]];
  let err = 0;
  for (const t of tests) { const tn = t.map((x) => x / Math.hypot(...t)); err = Math.max(err, Math.max(...sandwichVec(R, tn).map((x, i) => Math.abs(x - rodrigues(axis, 2 * phi, tn)[i])))); }
  const seqErr = Math.max(...tests.map((t) => { const tn = t.map((x) => x / Math.hypot(...t)); const seq = reflectionVec(w, reflectionVec(u, tn)); return Math.max(...sandwichVec(R, tn).map((x, i) => Math.abs(x - seq[i]))); }));
  return { rotorErrVsRodrigues: err, rotorErrVsTwoReflections: seqErr, scalarPart: R[0], bivector: [R[3], R[5], R[6]] };
}
export function spinDoubleCover() {
  const Rfull = rotorFromBivector([1, 0, 0], 2 * Math.PI);
  let maxErr = 0;
  for (const th of [0.4, 1.1, 2.3]) { const R = rotorFromBivector([0, 1, 0], th), negR = mvScale(R, -1); for (const v of [[1, 0, 0], [0.2, 0.9, -0.4]]) { const a = sandwichVec(R, v), b = sandwichVec(negR, v); maxErr = Math.max(maxErr, ...a.map((x, i) => Math.abs(x - b[i]))); } }
  const idErr = Math.max(...[[1, 0, 0], [0, 1, 0], [0, 0, 1], [0.3, -0.6, 0.74]].flatMap((v0) => { const v = v0.map((x) => x / Math.hypot(...v0)); return sandwichVec(Rfull, v).map((x, i) => Math.abs(x - v[i])); }));
  return { fullTurnRotorScalar: Rfull[0], fullTurnOtherMax: Math.max(...Rfull.slice(1).map(Math.abs)), negRotorActionErr: maxErr, fullTurnIdentityErr: idErr };
}

// ---- P3: commuting exponentials (one-parameter families) ----
export function commutingExponential() {
  const B = [1, 0, 0];
  const same = mvErr(gpMul(rotorFromBivector(B, 0.7), rotorFromBivector(B, 1.9)), rotorFromBivector(B, 2.6));
  const G1 = mvScale(mv({ b: [0.5, 0, 0] }), 1), G2 = mvScale(mv({ b: [0, 0.4, 0] }), 1); // generators (bivector * angle/2 folded in)
  const e12 = mvExp(G1), e23 = mvExp(G2), prod = gpMul(e12, e23), sumExp = mvExp(mvAdd(G1, G2));
  const noncomm = mvNorm(mvAdd(prod, sumExp, -1));
  const H1 = mv({ b: [0.3, 0, 0] }), H2 = mv({ b: [0.8, 0, 0] });
  const commErr = mvNorm(mvAdd(gpMul(H1, H2), gpMul(H2, H1), -1));
  const expAddErr = mvNorm(mvAdd(gpMul(mvExp(H1), mvExp(H2)), mvExp(mvAdd(H1, H2)), -1));
  return { samePlaneRotorAddErr: same, noncommutingExpErr: noncomm, samePlaneGeneratorCommErr: commErr, samePlaneExpAddErr: expAddErr };
}

// ---- P4: fermionic Fock CAR + Jordan-Wigner + exchange symmetry ----
function matMul(A, B) { const n = A.length, C = Array.from({ length: n }, () => Array(n).fill(0)); for (let i = 0; i < n; i++) for (let k = 0; k < n; k++) if (A[i][k] !== 0) for (let j = 0; j < n; j++) C[i][j] += A[i][k] * B[k][j]; return C; }
function anticommErr(A, B, expect) { const n = A.length, AB = matMul(A, B), BA = matMul(B, A); let e = 0; for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) e = Math.max(e, Math.abs(AB[i][j] + BA[i][j] - (i === j ? expect : 0))); return e; }
export function fockCAR(n = 3) {
  const d = 1 << n, ops = [];
  for (let i = 0; i < n; i++) {
    const ad = Array.from({ length: d }, () => Array(d).fill(0)), a = Array.from({ length: d }, () => Array(d).fill(0));
    for (let mask = 0; mask < d; mask++) {
      const below = mask & ((1 << i) - 1), sign = popcount(below) % 2 === 0 ? 1 : -1;
      if (!(mask & (1 << i))) ad[mask | (1 << i)][mask] = sign; else a[mask & ~(1 << i)][mask] = sign;
    }
    ops.push({ ad, a });
  }
  let car = 0, aa = 0;
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { car = Math.max(car, anticommErr(ops[i].a, ops[j].ad, i === j ? 1 : 0)); aa = Math.max(aa, anticommErr(ops[i].a, ops[j].a, 0)); }
  return { n, dim: d, carErr: car, aaErr: aa };
}
const cMat = (rows) => rows.map((r) => r.map(([re, im]) => ({ re, im })));
const cMul = (A, B) => { const n = A.length, C = Array.from({ length: n }, () => Array.from({ length: n }, () => ({ re: 0, im: 0 }))); for (let i = 0; i < n; i++) for (let k = 0; k < n; k++) for (let j = 0; j < n; j++) { C[i][j].re += A[i][k].re * B[k][j].re - A[i][k].im * B[k][j].im; C[i][j].im += A[i][k].re * B[k][j].im + A[i][k].im * B[k][j].re; } return C; };
const cKron = (A, B) => { const C = []; for (const ra of A) for (const rb of B) { const row = []; for (const a of ra) for (const b of rb) row.push({ re: a.re * b.re - a.im * b.im, im: a.re * b.im + a.im * b.re }); C.push(row); } return C; };
const cDag = (A) => A.map((r, i) => r.map((_, j) => ({ re: A[j][i].re, im: -A[j][i].im })));
function cAnticommErr(A, B, expect) { const AB = cMul(A, B), BA = cMul(B, A); let e = 0; for (let i = 0; i < A.length; i++) for (let j = 0; j < A.length; j++) { const re = AB[i][j].re + BA[i][j].re - (i === j ? expect : 0), im = AB[i][j].im + BA[i][j].im; e = Math.max(e, Math.hypot(re, im)); } return e; }
export function jordanWigner(n = 3) {
  const I = cMat([[[1, 0], [0, 0]], [[0, 0], [1, 0]]]), Z = cMat([[[1, 0], [0, 0]], [[0, 0], [-1, 0]]]), sp = cMat([[[0, 0], [1, 0]], [[0, 0], [0, 0]]]); // (X+iY)/2
  const ops = [];
  for (let j = 0; j < n; j++) { let M = null; for (let k = 0; k < n; k++) { const F = k < j ? Z : k === j ? sp : I; M = M === null ? F : cKron(M, F); } ops.push(M); }
  let car = 0, aa = 0;
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { car = Math.max(car, cAnticommErr(ops[i], cDag(ops[j]), i === j ? 1 : 0)); aa = Math.max(aa, cAnticommErr(ops[i], ops[j], 0)); }
  return { n, dim: ops[0].length, carErr: car, aaErr: aa };
}
export function swapSymmetry() {
  const swap = [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]].map((r) => r.map((x) => ({ re: x, im: 0 })));
  const apply = (v) => swap.map((row) => row.reduce((s, x, j) => s + x.re * v[j], 0));
  const sing = [0, 1, -1, 0].map((x) => x / Math.SQRT2), trip = [0, 1, 1, 0].map((x) => x / Math.SQRT2);
  const eS = Math.max(...apply(sing).map((x, i) => Math.abs(x + sing[i]))), eT = Math.max(...apply(trip).map((x, i) => Math.abs(x - trip[i])));
  return { singletSwapEigenvalue: -1, singletErr: eS, tripletSwapEigenvalue: 1, tripletErr: eT };
}

// ---- P5a: ring Fourier spectra — Huckel cycle (chemistry) vs deconstruction ring (E650) ----
export function huckelRing(n) {
  const levels = Array.from({ length: n }, (_, k) => 2 * Math.cos(2 * Math.PI * k / n)).sort((a, b) => a - b);
  const round6 = levels.map((x) => Math.round(x * 1e9) / 1e9);
  return { n, levels: round6, pairingErr: Math.max(...round6.map((x, i) => Math.abs(x + round6[n - 1 - i]))) };
}

// ---- P5b: atom-count invariant (chemistry monoid) ----
export const SPECIES = { ch4: { C: 1, H: 4 }, o2: { O: 2 }, co2: { C: 1, O: 2 }, h2o: { H: 2, O: 1 }, n2: { N: 2 }, nh3: { N: 1, H: 3 }, co: { C: 1, O: 1 }, h2: { H: 2 }, ch3oh: { C: 1, H: 4, O: 1 }, hcl: { H: 1, Cl: 1 }, cl2: { Cl: 2 } };
export const GROUND_REACTIONS = [ // [reactants, products] species multisets — the ground axioms of Reactions/Pathway (mk-theorems E577/E594)
  [['ch4', 'o2', 'o2'], ['co2', 'h2o', 'h2o']],
  [['n2', 'h2', 'h2', 'h2'], ['nh3', 'nh3']],
  [['ch4', 'h2o'], ['co', 'h2', 'h2', 'h2']],
  [['co', 'h2', 'h2'], ['ch3oh']],
  [['h2', 'cl2'], ['hcl', 'hcl']]
];
function atomSum(list) { const s = {}; for (const sp of list) for (const [el, c] of Object.entries(SPECIES[sp])) s[el] = (s[el] || 0) + c; return s; }
export function atomBalance() {
  const per = GROUND_REACTIONS.map(([r, p]) => { const a = atomSum(r), b = atomSum(p), els = new Set([...Object.keys(a), ...Object.keys(b)]); return [...els].every((el) => (a[el] || 0) === (b[el] || 0)); });
  const els = ['C', 'H', 'O', 'N', 'Cl'];
  const shuffled = atomSum(['o2', 'ch4', 'o2']), straight = atomSum(['ch4', 'o2', 'o2']);
  return { reactions: per, allBalanced: per.every(Boolean), mixCommPreserves: els.every((el) => (shuffled[el] || 0) === (straight[el] || 0)) };
}

// ---- Thermodynamics: MaxEnt = Gibbs; dS = dU/T along reversible path (k = 1 units) ----
export function gibbsWeights(E, beta) { const w = E.map((e) => Math.exp(-beta * e)), Z = w.reduce((s, x) => s + x, 0); return { p: w.map((x) => x / Z), Z }; }
const entropyOf = (p) => -p.reduce((s, x) => s + x * Math.log(x), 0);
const meanE = (E, p) => E.reduce((s, x, i) => s + x * p[i], 0);
export function maxEntGibbs() {
  const E = [0, 1, 2.5], beta = 0.7, { p } = gibbsWeights(E, beta);
  const d = [E[2] - E[1], E[0] - E[2], E[1] - E[0]]; // mean-preserving, sum-zero direction
  const S0 = entropyOf(p), Sp = entropyOf(p.map((x, i) => x + 0.01 * d[i])), Sm = entropyOf(p.map((x, i) => x - 0.01 * d[i]));
  const S_T = (T) => entropyOf(gibbsWeights(E, 1 / T).p), U_T = (T) => meanE(E, gibbsWeights(E, 1 / T).p);
  const T = 1.3, h = 1e-4, dSdT = (S_T(T + h) - S_T(T - h)) / (2 * h), dUdT = (U_T(T + h) - U_T(T - h)) / (2 * h);
  return { beta, p: p.map((x) => +x.toFixed(6)), entropyPlusErr: Sp - S0, entropyMinusErr: Sm - S0, isMaxent: Sp < S0 && Sm < S0, dSdT, dUoverT: dUdT / T, reversibleRelErr: Math.abs(dSdT - dUdT / T) / Math.abs(dUdT / T) };
}

export function bottShadow() {
  const C = (n, k) => { let r = 1; for (let i = 0; i < k; i++) r = r * (n - i) / (i + 1); return Math.round(r); };
  const dimCl = (n) => 2 ** n;
  return { dimRatio8: dimCl(11) / dimCl(3), gradeSum11: Array.from({ length: 12 }, (_, k) => C(11, k)).reduce((s, x) => s + x, 0), dimCl11: dimCl(11) };
}

// ---- E652 extensions: electromagnetism (grade-2 field), astrophysics (Kepler bivector), elements ----
// EM: the field tensor F is the grade-2 bivector of Cl(1,3) (6 components: 3 electric + 3 magnetic).
// Finite shadow in 3-vector form: boost along x mixes E,B transversely; the two invariants
// I1 = E^2-B^2 and I2 = E.B are preserved; a plane wave is the null case I1=I2=0 with Poynting E x B.
export function emBivectorInvariants() {
  const E = [1, 2, -0.5], B = [0.3, -1, 2], beta = 0.6, gam = 1 / Math.sqrt(1 - beta * beta);
  const bxE = [0, -beta * E[2], beta * E[1]], bxB = [0, -beta * B[2], beta * B[1]];
  const Ep = [E[0], gam * (E[1] + bxB[1]), gam * (E[2] + bxB[2])];
  const Bp = [B[0], gam * (B[1] - bxE[1]), gam * (B[2] - bxE[2])];
  const I1 = (v, w) => dot(v, v) - dot(w, w), I2 = (v, w) => dot(v, w);
  const Ew = [0, 1, 0], Bw = [0, 0, 1], Sx = cross(Ew, Bw);
  return { I1Err: Math.abs(I1(Ep, Bp) - I1(E, B)), I2Err: Math.abs(I2(Ep, Bp) - I2(E, B)), nullI1: I1(Ew, Bw), nullI2: I2(Ew, Bw), poynting: Sx.map((x) => +x.toFixed(12)), grade2dim: 6 };
}
// Astrophysics: orbital angular momentum is a bivector L = r ^ p; for a Kepler central force it is
// conserved (and the Laplace-Runge-Lenz vector too). RK4 eccentric orbit, mu=1: drift measured, virial averaged.
export function keplerBivector() {
  const mu = 1, a = 1.3, ecc = 0.4, r0 = a * (1 - ecc), v0 = Math.sqrt(mu * (2 / r0 - 1 / a));
  let r = [r0, 0, 0], v = [0, v0, 0];
  const Lof = (r, v) => cross(r, v);
  const Aof = (r, v) => { const L = Lof(r, v), rn = Math.hypot(...r); const pxL = cross(v, L); return pxL.map((x, i) => x - mu * r[i] / rn); };
  const acc = (r) => { const rn = Math.hypot(...r); return r.map((x) => -mu * x / (rn ** 3)); };
  const L0 = Lof(r, v), A0 = Aof(r, v), Tperiod = 2 * Math.PI * a ** 1.5, dt = 0.004, steps = Math.floor(2 * Tperiod / dt);
  let maxLDrift = 0, maxADrift = 0, sumK = 0, sumV = 0, cntV = 0;
  const deriv = (r, v) => [v, acc(r)];
  for (let s = 0; s < steps; s++) {
    const k1 = deriv(r, v);
    const r2 = r.map((x, i) => x + 0.5 * dt * k1[0][i]), v2 = v.map((x, i) => x + 0.5 * dt * k1[1][i]);
    const k2 = deriv(r2, v2);
    const r3 = r.map((x, i) => x + 0.5 * dt * k2[0][i]), v3 = v.map((x, i) => x + 0.5 * dt * k2[1][i]);
    const k3 = deriv(r3, v3);
    const r4 = r.map((x, i) => x + dt * k3[0][i]), v4 = v.map((x, i) => x + dt * k3[1][i]);
    const k4 = deriv(r4, v4);
    r = r.map((x, i) => x + dt / 6 * (k1[0][i] + 2 * k2[0][i] + 2 * k3[0][i] + k4[0][i]));
    v = v.map((x, i) => x + dt / 6 * (k1[1][i] + 2 * k2[1][i] + 2 * k3[1][i] + k4[1][i]));
    const L = Lof(r, v), A = Aof(r, v);
    maxLDrift = Math.max(maxLDrift, ...L.map((x, i) => Math.abs(x - L0[i])));
    maxADrift = Math.max(maxADrift, ...A.map((x, i) => Math.abs(x - A0[i])));
    if (s * dt > Tperiod) { sumK += 0.5 * dot(v, v); sumV += -mu / Math.hypot(...r); cntV++; }
  }
  const avgK = sumK / cntV, avgV = sumV / cntV;
  return { maxLDrift, maxADrift, L0: L0.map((x) => +x.toFixed(6)), virialRelErr: Math.abs(2 * avgK + avgV) / Math.abs(avgV), periods: 2 };
}
// Chemistry+: binary tetrahedral group = 24 Hurwitz unit quaternions. They are the even-Cl(3)
// rotors (scalar+bivector) above the tetrahedral rotation group T (order 12) of point-group
// chemistry: sandwich actions give 12 rotations, each exactly twice (q and -q) — P2 made finite.
export function binaryTetrahedral() {
  const qs = [];
  for (let i = 0; i < 4; i++) for (const s of [1, -1]) { const q = [0, 0, 0, 0]; q[i] = s; qs.push(q); }
  for (let m = 0; m < 16; m++) qs.push([0, 1, 2, 3].map((i) => (m & (1 << i) ? 0.5 : -0.5)));
  const key = (q) => q.map((x) => Math.round(x * 2)).join(',');
  const set = new Set(qs.map(key));
  const qmul = (p, q) => [p[0] * q[0] - dot(p.slice(1), q.slice(1)), p[0] * q[1] + q[0] * p[1] + p[2] * q[3] - p[3] * q[2], p[0] * q[2] + q[0] * p[2] + p[3] * q[1] - p[1] * q[3], p[0] * q[3] + q[0] * p[3] + p[1] * q[2] - p[2] * q[1]];
  let closed = true;
  for (const p of qs) for (const q of qs) if (!set.has(key(qmul(p, q)))) closed = false;
  const actionKey = (q) => { const qc = [q[0], -q[1], -q[2], -q[3]]; const cols = [[1, 0, 0], [0, 1, 0], [0, 0, 1]].map((v) => { const t = qmul(qmul(q, [0, ...v]), qc); return t.slice(1).map((x) => Math.round(x * 1e6) / 1e6).join(','); }); return cols.join('|'); };
  const actions = new Map();
  for (const q of qs) { const k = actionKey(q); actions.set(k, (actions.get(k) || 0) + 1); }
  const norms = qs.map((q) => Math.hypot(...q));
  return { count: qs.length, closed, distinctActions: actions.size, preimageCounts: [...new Set(actions.values())], normErr: Math.max(...norms.map((x) => Math.abs(x - 1))) };
}
// Chemistry++: extended element set + 3 more balanced reactions (rust, photosynthesis, contact process).
export const EXT_SPECIES = { ...SPECIES, fe: { Fe: 1 }, fe2o3: { Fe: 2, O: 3 }, c6h12o6: { C: 6, H: 12, O: 6 }, s: { S: 1 }, so2: { S: 1, O: 2 }, h2so4: { H: 2, S: 1, O: 4 }, na: { Na: 1 }, k: { K: 1 }, ca: { Ca: 1 }, mg: { Mg: 1 }, zn: { Zn: 1 }, cu: { Cu: 1 }, al: { Al: 1 }, na1: { Na: 1, Q: 1 }, k1: { K: 1, Q: 1 }, ca2: { Ca: 1, Q: 2 }, mg2: { Mg: 1, Q: 2 }, zn2: { Zn: 1, Q: 2 }, cu2: { Cu: 1, Q: 2 }, al3: { Al: 1, Q: 3 }, fe2: { Fe: 1, Q: 2 }, h1: { H: 1, Q: 1 }, oh: { O: 1, H: 1, Q: -1 }, cl1: { Cl: 1, Q: -1 }, so4: { S: 1, O: 4, Q: -2 }, em: { Q: -1 }, nacl: { Na: 1, Cl: 1 }, naoh: { Na: 1, O: 1, H: 1 }, cuso4: { Cu: 1, S: 1, O: 4 }, cao: { Ca: 1, O: 1 }, caoh2: { Ca: 1, O: 2, H: 2 }, mgo: { Mg: 1, O: 1 }, al2o3: { Al: 2, O: 3 } };
export const EXT_REACTIONS = [
  [['fe', 'fe', 'fe', 'fe', 'o2', 'o2', 'o2'], ['fe2o3', 'fe2o3']],
  [[...Array(6).fill('co2'), ...Array(6).fill('h2o')], ['c6h12o6', ...Array(6).fill('o2')]],
  [['so2', 'so2', 'o2', 'h2o', 'h2o'], ['h2so4', 'h2so4']],
  [['zn','cu2'], ['zn2','cu']],
  [['zn'], ['zn2','em','em']],
  [['cu2','em','em'], ['cu']],
  [['mg','cu2'], ['mg2','cu']],
  [['fe2','zn'], ['zn2','fe']],
  [['na','na','h2o','h2o'], ['na1','na1','oh','oh','h2']],
  [['k','k','h2o','h2o'], ['k1','k1','oh','oh','h2']],
  [['h1','h1','em','em'], ['h2']],
  [['cl1','cl1'], ['cl2','em','em']],
  [['h2o','h2o'], ['h2','h2','o2']],
  [['nacl','nacl','h2o','h2o'], ['naoh','naoh','h2','cl2']],
  [['cuso4','cuso4','h2o','h2o'], ['cu','cu','h2so4','h2so4','o2']],
  [['mg','mg','o2'], ['mgo','mgo']],
  [['al','al','al','al','o2','o2','o2'], ['al2o3','al2o3']],
  [['cao','h2o'], ['caoh2']]
];
export function extendedElements() {
  const sumWith = (map, list) => { const s = {}; for (const sp of list) for (const [el, c] of Object.entries(map[sp])) s[el] = (s[el] || 0) + c; return s; };
  const per = EXT_REACTIONS.map(([r, p]) => { const a = sumWith(EXT_SPECIES, r), b = sumWith(EXT_SPECIES, p), els = new Set([...Object.keys(a), ...Object.keys(b)]); return [...els].every((el) => (a[el] || 0) === (b[el] || 0)); });
  const els = [...new Set(Object.values(EXT_SPECIES).flatMap((o) => Object.keys(o).filter((k) => k !== 'Q')))].sort(); // E668: Q is the charge ledger, not an element
  const qPer = EXT_REACTIONS.map(([r, p]) => { const a = sumWith(EXT_SPECIES, r), b = sumWith(EXT_SPECIES, p); return (a.Q || 0) === (b.Q || 0); }); // E668 charge conservation per reaction (electrons em carry Q-1)
  return { reactions: per, allBalanced: per.every(Boolean), chargeBalanced: qPer.every(Boolean), elements: els, elementCount: els.length };
}

// E668 periodic organization: the 14 Elements-theory elements filed by Z with their electron configurations (embedded subset of the full Madelung machinery in periodic-table.js ptPosition/ptConfigStr, which this file cannot import because the suite loads it standalone via blob; probe-verified against ptPosition: period/block/group agree for all 14, configurations token-identical for 13). E669 multi-configuration slots (user insight): where (n+1)s and nd subshells are near-degenerate in energy, one periodic slot admits multiple allowed configurations — Cu: filled-3d-stabilized 3d10 4s1 (ground) vs ideal-Madelung 3d9 4s2 (the fill ptConfigStr keeps, per its own disclosure); in solids the balance is tipped by the environment (band formation on crystal growth, nucleation barriers that can trap a metastable polymorph/configuration). The slot invariants (Z, period, group) are configuration-independent — both Cu fillings give group 11 (9+2 = 10+1) — which is why the organization checks below run on invariants, and why Cu reads as a chosen minimum among allowed configurations, not an exception to the fill rule. Underlying theory: subshell capacities 2(2l+1) (Pauli occupation — the same Fock counting as P4), Aufbau fill order, period = outermost shell, block = subshell being filled, group = valence pattern (s-block group = valence electrons; p-block group = 10 + valence).
export const PT_ELEMENTS = [
  ['H', 1, '1s1'], ['C', 6, '1s2 2s2 2p2'], ['N', 7, '1s2 2s2 2p3'], ['O', 8, '1s2 2s2 2p4'],
  ['Na', 11, '1s2 2s2 2p6 3s1'], ['Mg', 12, '1s2 2s2 2p6 3s2'], ['Al', 13, '1s2 2s2 2p6 3s2 3p1'], ['S', 16, '1s2 2s2 2p6 3s2 3p4'], ['Cl', 17, '1s2 2s2 2p6 3s2 3p5'],
  ['K', 19, '1s2 2s2 2p6 3s2 3p6 4s1'], ['Ca', 20, '1s2 2s2 2p6 3s2 3p6 4s2'],
  ['Fe', 26, '1s2 2s2 2p6 3s2 3p6 3d6 4s2'], ['Cu', 29, '1s2 2s2 2p6 3s2 3p6 3d10 4s1', ['1s2 2s2 2p6 3s2 3p6 3d9 4s2']], ['Zn', 30, '1s2 2s2 2p6 3s2 3p6 3d10 4s2'] // E669: Cu carries its alternate allowed configuration (ideal Madelung 3d9 4s2, the ptConfigStr fill) — see periodicTable multiConfig
];
export function periodicTable() {
  const cap = { s: 2, p: 6, d: 10, f: 14 };
  const rank = { '1s': 0, '2s': 1, '2p': 2, '3s': 3, '3p': 4, '4s': 5, '3d': 6, '4p': 7 }; // Madelung (n+l, then n) fill order over the shells present here
  const els = PT_ELEMENTS.map(([sym, Z, cfgStr, alts]) => {
    const toks = [...cfgStr.matchAll(/(\d)([spdf])(\d+)/g)].map((m) => ({ n: +m[1], l: m[2], c: +m[3] }));
    const electrons = toks.reduce((a, t) => a + t.c, 0);
    const period = Math.max(...toks.map((t) => t.n));
    const last = toks.reduce((a, t) => (rank[t.n + t.l] > rank[a.n + a.l] ? t : a));
    const block = last.l;
    let group = null;
    if (block === 's') group = Z === 1 ? 1 : last.c;
    else if (block === 'p') group = 12 + last.c;
    else { const ns = toks.find((t) => t.n === period && t.l === 's'); group = last.c + (ns ? ns.c : 0); }
    const outer = toks.filter((t) => t.n === period && (t.l === 's' || t.l === 'p')).reduce((a, t) => a + t.c, 0);
    const valenceOK = block === 's' ? group === outer : block === 'p' ? group === 10 + outer : true; // d-block: no simple valence=group law, filed not forced
    const capOK = toks.every((t) => t.c <= cap[t.l]);
    const altOK = !alts || alts.every((a) => [...a.matchAll(/(\d)([spdf])(\d+)/g)].reduce((s2, m) => s2 + +m[3], 0) === Z); // E669 alternate allowed configurations must still sum to Z (same slot, same electron count)
    return { sym, Z, config: cfgStr, alternates: alts || [], multiConfig: !!(alts && alts.length), period, block, group, valence: outer, electronsOK: electrons === Z && altOK, capOK, valenceOK, anomalous: sym === 'Cu' };
  });
  const byBlock = {}; for (const e of els) byBlock[e.block] = (byBlock[e.block] || 0) + 1;
  const sorted = [...els].sort((a, b) => a.Z - b.Z).every((e, i, arr) => i === 0 || arr[i - 1].Z < e.Z);
  return { count: els.length, elements: els, byBlock, anomalous: els.filter((e) => e.anomalous).map((e) => e.sym), allOk: sorted && els.every((e) => e.electronsOK && e.capOK && e.valenceOK) };
}
// E668 electrochemical series: standard reduction potentials E0 (V, 25C tabulated values) organize the metals into the activity series — the periodic table's group/period trends made quantitative (easier to oxidize = more negative E0 = stronger reducing agent: K > Ca > Na > Mg > Al > Zn > Fe > H > Cu). Cell EMF for a galvanic pair = E0(cathode reduction) - E0(anode reduction). Finite arithmetic shadow: values are the standard textbook table, not derived.
export function electrochem() {
  const E0 = { K: -2.930, Ca: -2.868, Na: -2.713, Mg: -2.372, Al: -1.676, Zn: -0.763, Fe: -0.447, H: 0.0, Cu: 0.337, O2: 1.229, Cl2: 1.358 };
  return {
    potentials: E0,
    series: Object.keys(E0).sort((x, y) => E0[x] - E0[y]), // activity series, strongest reductant first
    daniell: E0.Cu - E0.Zn, // Zn + Cu2+ -> Zn2+ + Cu, E0cell = +1.100 V
    mgCu: E0.Cu - E0.Mg, // Mg + Cu2+ displacement, +2.709 V
    feZn: E0.Fe - E0.Zn, // Zn reduces Fe2+ (galvanic protection), +0.316 V
    waterSplit: E0.O2 - E0.H // electrolysis of water decomposition voltage, 1.229 V
  };
}

export function details() {
  return {
    gpSplit: gpExchangeSplit([1, 2, 3], [4, -1, 0.5]),
    matrixSplitErrs: (() => { const r = matrixSplit([[1, 2, 3], [0, 4, 5], [6, 7, 8]]); return { err: r.err, symErr: r.symErr, antiErr: r.antiErr }; })(),
    generic: genericShadow(),
    twoReflections: twoReflectionRotor([1, 0, 0], [1 / Math.SQRT2, 1 / Math.SQRT2, 0]),
    reflection: { fixErr: Math.max(...reflectionVec([0, 0, 1], [1, 0, 0]).map((x, i) => Math.abs(x - [1, 0, 0][i]))), negErr: Math.max(...reflectionVec([0, 0, 1], [0, 0, 1]).map((x, i) => Math.abs(x - [0, 0, -1][i]))) },
    spinCover: spinDoubleCover(),
    commutingExp: commutingExponential(),
    fock: fockCAR(3),
    jordanWigner3: jordanWigner(3),
    swap: swapSymmetry(),
    huckel6: huckelRing(6),
    atoms: atomBalance(),
    maxEnt: maxEntGibbs(),
    bott: bottShadow(),
    em: emBivectorInvariants(),
    kepler: keplerBivector(),
    binaryTet: binaryTetrahedral(),
    extended: extendedElements(),
    periodic: periodicTable(),
    electrochem: electrochem()
  };
}

export function quick() {
  const d = details();
  const ok =
    d.gpSplit.dotErr < 1e-12 && d.gpSplit.symOtherGrades < 1e-12 && d.gpSplit.wedgeErr < 1e-12 && d.gpSplit.antiVecErr < 1e-12 &&
    d.matrixSplitErrs.err === 0 && d.matrixSplitErrs.symErr === 0 && d.matrixSplitErrs.antiErr === 0 &&
    Math.abs(d.generic.energyRate) < 1e-12 && Math.abs(d.generic.energyFromReversible) < 1e-12 && Math.abs(d.generic.entropyFromReversible) < 1e-12 && d.generic.entropyRate > 0 && Math.abs(d.generic.entropyRate - d.generic.MpsdMinQuad) < 1e-12 && d.generic.MeErr < 1e-12 && d.generic.LsErr < 1e-12 &&
    d.twoReflections.rotorErrVsRodrigues < 1e-9 && d.twoReflections.rotorErrVsTwoReflections < 1e-9 &&
    d.reflection.fixErr < 1e-12 && d.reflection.negErr < 1e-12 &&
    Math.abs(d.spinCover.fullTurnRotorScalar + 1) < 1e-12 && d.spinCover.fullTurnOtherMax < 1e-12 && d.spinCover.negRotorActionErr < 1e-12 && d.spinCover.fullTurnIdentityErr < 1e-9 &&
    d.commutingExp.samePlaneRotorAddErr < 1e-12 && d.commutingExp.samePlaneExpAddErr < 1e-9 && d.commutingExp.noncommutingExpErr > 0.05 &&
    d.fock.carErr === 0 && d.fock.aaErr === 0 && d.fock.dim === 8 &&
    d.jordanWigner3.carErr < 1e-12 && d.jordanWigner3.aaErr < 1e-12 &&
    d.swap.singletErr < 1e-12 && d.swap.tripletErr < 1e-12 &&
    JSON.stringify(d.huckel6.levels) === JSON.stringify([-2, -1, -1, 1, 1, 2]) && d.huckel6.pairingErr < 1e-9 &&
    d.atoms.allBalanced === true && d.atoms.mixCommPreserves === true &&
    d.maxEnt.isMaxent === true && d.maxEnt.reversibleRelErr < 1e-6 &&
    d.bott.dimRatio8 === 256 && d.bott.gradeSum11 === d.bott.dimCl11 &&
    d.em.I1Err < 1e-12 && d.em.I2Err < 1e-12 && d.em.nullI1 === 0 && d.em.nullI2 === 0 && d.em.grade2dim === 6 &&
    d.kepler.maxLDrift < 1e-6 && d.kepler.maxADrift < 1e-5 && d.kepler.virialRelErr < 0.02 &&
    d.binaryTet.count === 24 && d.binaryTet.closed === true && d.binaryTet.distinctActions === 12 && JSON.stringify(d.binaryTet.preimageCounts) === JSON.stringify([2]) && d.binaryTet.normErr < 1e-12 &&
    d.extended.allBalanced === true && d.extended.elementCount === 14 && d.extended.chargeBalanced === true && d.periodic.allOk === true && d.periodic.count === 14 && Math.abs(d.electrochem.daniell - 1.1) < 1e-9 && Math.abs(d.electrochem.waterSplit - 1.229) < 1e-9;
  return ok;
}
