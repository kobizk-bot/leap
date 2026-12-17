export function main() { const key = 'read'; const o = {value: 9, read() { return this.value; }}; return [o?.[key](), o[key]?.(), o?.[key]?.()]; }
