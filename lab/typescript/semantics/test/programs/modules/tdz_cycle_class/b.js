import { Shape } from './a.js';
let r;
try { r = typeof Shape; } catch (e) { r = e.constructor.name; }
export const probe = r;
