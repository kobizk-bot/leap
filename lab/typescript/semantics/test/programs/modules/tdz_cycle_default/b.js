import d from './a.js';
export function check() { try { return d; } catch (e) { return e.constructor.name; } }
export const early = check();
console.log(early);
