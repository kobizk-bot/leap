export function main() { const o = { get a() { return 1; }, b: 2 }; Object.freeze(o); let r; try { o.b = 3; r = "no error"; } catch (e) { r = e.name; } return [Object.isFrozen(o), o.a, o.b, r]; }
