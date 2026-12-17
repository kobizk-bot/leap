export function main() { let n = 0; class A { [(n = n + 1, "f")] = n; } new A(); const b = new A(); return [n, b.f]; }
