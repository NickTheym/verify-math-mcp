// src/index.js — Public ESM API for verify-math-mcp.
export {
  checkExpression,
  verifyProof,
  checkTolerance,
  checkReaction,
  lookupLemmas,
  listTheories,
} from './checker.js';

export { dettok, tolerance } from './adapters.js';
export { EXT_SPECIES, SPECIES, GROUND_REACTIONS, EXT_REACTIONS } from '../vendor/clifford-patterns.js';
export {
  readTheory,
  readEquation,
  equationKey,
  formatEquation,
  checkEquationProof,
} from '../vendor/mk-theorems.js';
