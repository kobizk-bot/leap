import d, * as ns from './default_and_namespace/lib.js';
export function main() { return [d, ns.default, Object.keys(ns)]; }
