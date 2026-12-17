function* g() { yield 1; yield "two"; }
export function main() { for (const x of g()) console.log("value", x); return 0; }
