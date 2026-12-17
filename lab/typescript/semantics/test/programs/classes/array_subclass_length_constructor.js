class Buffer extends Array { get size() { return this.length; } }
export function main() { const b = new Buffer(3); b[1] = 'x'; return [b.size, b[0], b[1], b instanceof Buffer]; }
