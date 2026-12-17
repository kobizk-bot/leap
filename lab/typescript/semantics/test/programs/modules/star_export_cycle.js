import * as a from './star_export_cycle/a.js';
export function main() { return [Object.keys(a), a.fromA, a.fromB]; }
