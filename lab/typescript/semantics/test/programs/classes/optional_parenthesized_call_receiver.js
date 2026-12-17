export function main() { const o = {value: 9, read() { return this.value; }}; return [(o?.read)(), (o.read)?.()]; }
