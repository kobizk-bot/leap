import { state, advance } from './import_in_closure_live/lib.js';
const read = () => state;
export function main() { const a = read(); advance(); return [a, read()]; }
