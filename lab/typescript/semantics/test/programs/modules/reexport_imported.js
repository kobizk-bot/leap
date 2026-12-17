import { counter, bump } from './reexport_imported/mid.js';
export function main() { bump(); return counter; }
