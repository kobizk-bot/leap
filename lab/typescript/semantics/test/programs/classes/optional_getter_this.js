export function main() { const o = { tag: "o", get g() { return this.tag; } }; return [o?.g, o?.["g"]]; }
