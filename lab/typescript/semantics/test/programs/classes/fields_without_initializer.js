class A { x; ["y"]; }
export function main() { const a = new A(); return [a.x, "x" in a, "y" in a]; }
