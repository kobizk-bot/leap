import { 'a-b' as ab, 'with space' as ws } from './string_export_names/lib.js';
import * as ns from './string_export_names/lib.js';
export function main() { return [ab, ws, ns['a-b'], Object.keys(ns)]; }
