export function main() { try { throw {a: true}; } catch ({a}) { return a; } }
