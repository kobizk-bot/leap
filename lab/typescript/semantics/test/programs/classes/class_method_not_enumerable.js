class A { m() { return 1; } static s() {} }
export function main() { const a = new A(); a.own = 1; return [{ ...A.prototype }, { ...a }, { ...A }]; }
