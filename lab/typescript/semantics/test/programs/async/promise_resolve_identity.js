export function main() { const p = Promise.resolve(1); return [Promise.resolve(p) === p, Promise.reject(1) === Promise.reject(1)]; }
