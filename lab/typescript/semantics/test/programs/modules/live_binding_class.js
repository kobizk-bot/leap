import { C, replace } from './live_binding_class/lib.js';
export function main() { const a = new C().kind; replace(); return [a, new C().kind]; }
