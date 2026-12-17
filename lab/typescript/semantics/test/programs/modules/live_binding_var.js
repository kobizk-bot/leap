import { v, set } from './live_binding_var/lib.js';
export function main() { set('changed'); return v; }
