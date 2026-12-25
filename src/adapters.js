// src/adapters.js — Realm-safe, global-free ESM adapters for vendored IIFE modules.
// Keeps vendor/dettok.js and vendor/tolerance.js completely untouched while avoiding
// any globalThis.window pollution or cross-realm Array.isArray issues.
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const VENDOR_DIR = path.resolve(__dirname, '..', 'vendor');

function loadFirstAIModule(filename, exportName) {
  const fullPath = path.join(VENDOR_DIR, filename);
  const code = fs.readFileSync(fullPath, 'utf8');
  const fakeWindow = { FirstAI: {} };
  // Execute inside the current JS realm with a local `window` binding only.
  const factory = new Function('window', `${code}\nreturn window.FirstAI.${exportName};`);
  const mod = factory(fakeWindow);
  if (!mod) throw new Error(`Failed to load ${exportName} from ${filename}`);
  return mod;
}

export const dettok = loadFirstAIModule('dettok.js', 'dettok');
export const tolerance = loadFirstAIModule('tolerance.js', 'ElementalTolerance');
