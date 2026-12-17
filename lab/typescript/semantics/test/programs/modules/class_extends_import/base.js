export default class Base { name() { return 'base'; } }
export function mixin(o) { return o instanceof Base; }
