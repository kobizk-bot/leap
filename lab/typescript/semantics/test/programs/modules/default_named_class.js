import K, { make } from './default_named_class/lib.js';
export function main() { return [K.name, make() instanceof K]; }
