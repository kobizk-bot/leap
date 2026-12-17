import * as a from './a.js';
const out = ['x' in a, typeof a.f, Reflect$has(a)];
function Reflect$has(o) { return Object.getOwnPropertyNames(o).length; }
try { out.push(a.x); } catch (e) { out.push(e.constructor.name); }
try { out.push(Object.keys(a)); } catch (e) { out.push(e.constructor.name); }
try { Object.getOwnPropertyDescriptor(a, 'x'); } catch (e) { out.push(e.constructor.name); }
out.push(Object.getOwnPropertyDescriptor(a, 'f').enumerable);
export const probe = out;
