class Reader { value = 8; get read() { return function() { return this.value; }; } }
export function main() { const r = new Reader(); return [r?.read(), r.read?.()]; }
