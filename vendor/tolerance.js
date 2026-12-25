/* ElementalTolerance — the FP-dust band standard: +/- epsilon, directed.
 *
 * Holder order: dust gets a tolerance BAND (±epsilon), never exact === on
 * computed floats — and the DIRECTION of the divergence is recorded, because
 * it carries diagnostic information a symmetric pass/fail throws away.
 *
 * Why the sign matters (measured live, 2026-12-02):
 *   reynolds(1,0.1,1e-6) = 100000.00000000001  div +1.46e-11  dir +1 (HIGH)
 *   carothers(0.9)        = 10.000000000000002  div +1.78e-15  dir +1 (HIGH)
 *   1 - 0.9               = 0.09999999999999998 div -2.78e-17  dir -1 (LOW)
 * The subtraction reads LOW (0.9 stores a hair high), and its reciprocal
 * therefore reads HIGH — one root cause, opposite signs at different stages.
 * A bare inside/outside verdict passes all three and records nothing; the
 * directed band records the causal trail: persistent one-sided drift across
 * a face would signal systematic bias (wrong constant, unit slip, wrong
 * operation order), while symmetric ± scatter signals noise. Tally dirs per
 * face before interpreting — a single dir is data, not a verdict.
 *
 * Rules: band() takes an ABSOLUTE eps (always valid). bandRel() takes a
 * RELATIVE tol and REFUSES expected == 0 (relative-against-zero can never
 * pass — use band() there). Both return the band object:
 *   {value, expected, eps, lo, hi, inside, div, dir}
 * div = value - expected (signed), dir = sign(div): +1 reads HIGH, -1 LOW,
 * 0 bit-identical. Boundary checks are exact comparisons — the band, not
 * the comparison, absorbs the dust. Zero dependencies; loads first.
 *
 * ROPE (regions of practical equivalence) is this band with its center
 * stated: ROPE(mu,sigma) = [mu-sigma,mu+sigma]; in-ROPE IS band-inside,
 * the gate indicator IS Theta(eps-delta), and overlap/connect are
 * closed-interval arithmetic on ROPEs. No Bayesian machinery is filed —
 * only the interval geometry the band already owns. */
(function () {
  "use strict";
  var T = {};
  var fin = function (x) { return typeof x === "number" && isFinite(x); };
  T.dirOf = function (value, expected) { // +1 HIGH, -1 LOW, 0 bit-identical
    if (!fin(value) || !fin(expected)) throw new Error("ElementalTolerance: dirOf needs finite value, expected");
    var d = value - expected;
    return d > 0 ? 1 : (d < 0 ? -1 : 0);
  };
  T.band = function (value, expected, eps) { // absolute-epsilon band
    if (!fin(value) || !fin(expected)) throw new Error("ElementalTolerance: band needs finite value, expected");
    if (!(eps > 0 && fin(eps))) throw new Error("ElementalTolerance: band needs eps > 0");
    var lo = expected - eps, hi = expected + eps, d = value - expected;
    return { value: value, expected: expected, eps: eps, lo: lo, hi: hi,
      inside: value >= lo && value <= hi, div: d,
      dir: d > 0 ? 1 : (d < 0 ? -1 : 0) };
  };
  T.bandRel = function (value, expected, tol) { // relative-tolerance band
    if (!fin(value) || !fin(expected)) throw new Error("ElementalTolerance: bandRel needs finite value, expected");
    if (!(tol > 0 && fin(tol))) throw new Error("ElementalTolerance: bandRel needs tol > 0");
    if (expected === 0) throw new Error("ElementalTolerance: bandRel refuses expected == 0 (relative-against-zero never passes; use band)");
    return T.band(value, expected, tol * Math.abs(expected));
  };
  T.close = function (value, expected, tol) { return T.bandRel(value, expected, tol === undefined ? 1e-9 : tol).inside; };
  T.closeAbs = function (value, expected, eps) { return T.band(value, expected, eps === undefined ? 1e-12 : eps).inside; };
  T.describe = function (b) { // one-line audit string, divergence and direction included
    if (!b || !fin(b.value) || !fin(b.expected) || !fin(b.eps)) throw new Error("ElementalTolerance: describe needs a band object");
    var where = b.inside ? "INSIDE" : "OUTSIDE";
    var dir = b.dir > 0 ? "+1 HIGH" : (b.dir < 0 ? "-1 LOW" : "0 EXACT");
    return where + " value=" + b.value + " expected=" + b.expected + " ±" + b.eps + " div=" + b.div + " dir=" + dir;
  };
  /* ---- ROPE: the band with its center stated ----
   * rope(mu,sigma) files the interval; inRope executes the membership;
   * ropeIndicator executes the Theta gate; ropeOverlap/ropeConnect execute
   * the interval arithmetic. Closed intervals throughout: a shared endpoint
   * is non-empty (width 0, strength 0), matching the band's edges-inside rule. */
  T.rope = function (mu, sigma) { // ROPE(mu,sigma) = [mu-sigma,mu+sigma]
    if (!fin(mu) || !(sigma > 0 && fin(sigma))) throw new Error("ElementalTolerance: rope needs finite mu, sigma > 0");
    return { mu: mu, sigma: sigma, lo: mu - sigma, hi: mu + sigma, width: 2 * sigma };
  };
  T.inRope = function (value, mu, sigma) { // in-ROPE membership IS band-inside
    return T.band(value, mu, sigma).inside;
  };
  T.ropeIndicator = function (delta, eps) { // Theta(eps-delta): 1 iff delta <= eps, boundary counts as inside
    if (!fin(delta) || !(eps > 0 && fin(eps))) throw new Error("ElementalTolerance: ropeIndicator needs finite delta, eps > 0");
    return delta <= eps ? 1 : 0;
  };
  var asInterval = function (I, name) { // {lo,hi} or [lo,hi], closed, lo <= hi
    var lo, hi;
    if (Array.isArray(I)) { lo = I[0]; hi = I[1]; }
    else if (I && fin(I.lo) && fin(I.hi)) { lo = I.lo; hi = I.hi; }
    else throw new Error("ElementalTolerance: " + name + " needs {lo,hi} or [lo,hi]");
    if (!(lo <= hi)) throw new Error("ElementalTolerance: " + name + " needs lo <= hi");
    return { lo: lo, hi: hi };
  };
  T.ropeOverlap = function (A, B) { // closed-interval overlap; a shared endpoint is non-empty with width 0
    var a = asInterval(A, "ropeOverlap A"), b = asInterval(B, "ropeOverlap B");
    var lo = Math.max(a.lo, b.lo), hi = Math.min(a.hi, b.hi);
    var empty = lo > hi;
    return { lo: lo, hi: hi, width: empty ? 0 : hi - lo, empty: empty, connected: !empty };
  };
  T.ropeConnect = function (A, B) { // connected iff overlap non-empty; strength = overlap width / A's (own) width
    var a = asInterval(A, "ropeConnect A");
    var own = a.hi - a.lo;
    if (!(own > 0)) throw new Error("ElementalTolerance: ropeConnect needs A's width > 0 (a ROPE, not a point)");
    var o = T.ropeOverlap(a, B);
    return { connected: o.connected, strength: o.width / own, overlap: o };
  };
  /* HDI + ROPE decision: the credible interval is an input (quantiles are
   * not closed-form, never filed here), the ROPE is filed above. Fully
   * inside -> accept the practical null; fully outside (disjoint) ->
   * reject; straddling -> undecided (withhold). Boundary counts as inside,
   * matching the band's edges-inside rule. */
  T.hdiRopeDecision = function (hdiLo, hdiHi, mu, sigma) {
    if (!(fin(hdiLo) && fin(hdiHi) && hdiLo <= hdiHi)) throw new Error("ElementalTolerance: hdiRopeDecision needs hdiLo <= hdiHi");
    var rope = T.rope(mu, sigma);
    if (hdiLo >= rope.lo && hdiHi <= rope.hi) return { verdict: "accept", hdi: [hdiLo, hdiHi], rope: rope };
    var o = T.ropeOverlap({ lo: hdiLo, hi: hdiHi }, rope);
    if (!o.connected) return { verdict: "reject", hdi: [hdiLo, hdiHi], rope: rope };
    return { verdict: "undecided", hdi: [hdiLo, hdiHi], rope: rope };
  };
  T.demo = function () {
    var b = T.bandRel(100000.00000000001, 1e5, 1e-9);
    return ["tolerance: ±eps bands, divergence directed", T.describe(b)];
  };
  T.selfTest = function () {
    var out = [];
    var need = function (name, cond, extra) { if (!cond) throw new Error("ElementalTolerance FAIL " + name + (extra ? " — " + extra : "")); out.push("ok " + name + (extra ? " " + extra : "")); };
    var needThrow = function (name, fn) { var t = false; try { fn(); } catch (e) { t = true; } need(name + "-refuses", t); };
    /* absolute band geometry */
    var b = T.band(10.000000000000002, 10, 1e-9);
    need("band-inside", b.inside === true && b.lo === 10 - 1e-9 && b.hi === 10 + 1e-9, "carothers dust inside ±1e-9");
    need("band-dir-high", b.dir === 1 && b.div > 0, "div=" + b.div);
    var bl = T.band(0.09999999999999998, 0.1, 1e-9);
    need("band-dir-low", bl.inside === true && bl.dir === -1 && bl.div < 0, "div=" + bl.div);
    var be = T.band(3, 3, 1e-12);
    need("band-exact", be.inside === true && be.dir === 0 && be.div === 0, "bit-identical reads 0");
    need("band-outside", T.band(11, 10, 1e-9).inside === false, "genuinely out reads OUTSIDE");
    need("band-boundary", T.band(10 + 1e-9, 10, 1e-9).inside === true, "edges count as inside");
    /* relative band + the zero refusal */
    var r = T.bandRel(100000.00000000001, 1e5, 1e-9);
    need("bandrel-reynolds", r.inside === true && r.dir === 1 && Math.abs(r.div - 1.4551915228366852e-11) / 1.4551915228366852e-11 < 1e-6, "reads HIGH div=" + r.div);
    needThrow("bandrel-zero", function () { T.bandRel(1e-12, 0, 1e-9); });
    needThrow("band-eps", function () { T.band(1, 1, 0); });
    needThrow("band-nonnumeric", function () { T.band("1", 1, 1e-9); });
    /* shorthand parity */
    need("close-parity", T.close(100000.00000000001, 1e5, 1e-9) === true && T.close(11, 10, 1e-9) === false, "relative shorthand");
    need("closeabs-parity", T.closeAbs(0.09999999999999998, 0.1, 1e-9) === true && T.closeAbs(0.2, 0.1, 1e-9) === false, "absolute shorthand");
    /* dir + describe carry the sign */
    need("dirof", T.dirOf(2, 1) === 1 && T.dirOf(1, 2) === -1 && T.dirOf(1, 1) === 0, "+1/-1/0");
    var d = T.describe(T.bandRel(100000.00000000001, 1e5, 1e-9));
    need("describe", d.indexOf("INSIDE") === 0 && d.indexOf("+1 HIGH") > 0 && d.indexOf("div=") > 0, d.slice(0, 80));
    needThrow("describe-shape", function () { T.describe({ value: 1 }); });
    /* ROPE: the band with its center stated — tie-in locks prove identity, not resemblance */
    var rp = T.rope(5, 0.5);
    need("rope-interval", rp.lo === 4.5 && rp.hi === 5.5 && rp.width === 1 && rp.mu === 5 && rp.sigma === 0.5, "ROPE(5,0.5) = [4.5,5.5]");
    need("rope-is-band", (function () { var r2 = T.rope(1e5, 1e-4), b2 = T.band(100000.00000000001, 1e5, 1e-4);
      return r2.lo === b2.lo && r2.hi === b2.hi; })(), "the ROPE interval IS the band interval");
    need("inrope-is-inside", T.inRope(100000.00000000001, 1e5, 1e-4) === true && T.inRope(11, 10, 1e-4) === false &&
      T.inRope(100000.00000000001, 1e5, 1e-4) === T.band(100000.00000000001, 1e5, 1e-4).inside, "in-ROPE reads HIGH inside");
    need("rope-indicator", T.ropeIndicator(0.05, 0.1) === 1 && T.ropeIndicator(0.2, 0.1) === 0 && T.ropeIndicator(0.1, 0.1) === 1, "Theta gate, boundary counts as inside");
    var ov = T.ropeOverlap({ lo: 0, hi: 2 }, { lo: 1, hi: 3 });
    need("rope-overlap", ov.connected === true && ov.empty === false && ov.lo === 1 && ov.hi === 2 && ov.width === 1, "overlap [1,2] width 1");
    var dis = T.ropeOverlap([0, 1], [2, 3]);
    need("rope-disjoint", dis.connected === false && dis.empty === true && dis.width === 0, "disjoint reads empty");
    var tch = T.ropeOverlap([0, 1], [1, 2]);
    need("rope-touch", tch.connected === true && tch.empty === false && tch.width === 0 && tch.lo === 1, "a shared endpoint is non-empty, strength 0");
    var cn = T.ropeConnect({ lo: 0, hi: 2 }, { lo: 1, hi: 3 });
    need("rope-connect", cn.connected === true && cn.strength === 0.5, "overlap 1 / own 2");
    var cn0 = T.ropeConnect([0, 2], [0, 1]);
    need("rope-contained", cn0.connected === true && cn0.strength === 0.5, "contained overlap 1 / own 2");
    needThrow("rope-sigma", function () { T.rope(1, 0); });
    needThrow("rope-indicator-eps", function () { T.ropeIndicator(0.1, 0); });
    needThrow("rope-inverted", function () { T.ropeOverlap({ lo: 2, hi: 1 }, [0, 1]); });
    needThrow("rope-point", function () { T.ropeConnect([1, 1], [0, 2]); });
    /* HDI + ROPE: the credible interval decides against the practical null */
    need("hdi-accept", T.hdiRopeDecision(-0.05, 0.05, 0, 0.1).verdict === "accept", "HDI inside the ROPE accepts");
    need("hdi-boundary", T.hdiRopeDecision(-0.1, 0.1, 0, 0.1).verdict === "accept", "edges count as inside");
    need("hdi-reject", T.hdiRopeDecision(0.5, 0.6, 0, 0.1).verdict === "reject", "disjoint HDI rejects");
    need("hdi-undecided", T.hdiRopeDecision(0.05, 0.2, 0, 0.1).verdict === "undecided", "straddling withholds");
    needThrow("hdi-inverted", function () { T.hdiRopeDecision(0.2, 0.1, 0, 0.1); });
    return out;
  };
  window.FirstAI = window.FirstAI || {};
  window.FirstAI.ElementalTolerance = T;
})();
