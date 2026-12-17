import { value } from './a.js';
let seen;
try { seen = value; } catch (e) { seen = e.constructor.name; }
export const early = seen;
