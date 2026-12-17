import * as ns from './namespace_spread/lib.js';
export function main() { const o = { ...ns }; return [Object.keys(o), o.b, Object.entries(ns).length, JSON.stringify(ns)]; }
