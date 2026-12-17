import { lib } from './namespace_reexport/mid.js';
import * as direct from './namespace_reexport/lib.js';
export function main() { return [lib === direct, lib.v, Object.keys(lib)]; }
