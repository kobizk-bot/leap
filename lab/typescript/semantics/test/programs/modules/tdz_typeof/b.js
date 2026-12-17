import { later } from './a.js';
let out;
try { out = typeof later; } catch (e) { out = e.constructor.name; }
export const t = out;
