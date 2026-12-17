export function main() { function F(x) { this.x = x; } return new F(...[true]); }
