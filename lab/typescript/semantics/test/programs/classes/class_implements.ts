interface Readable { read(): number }
class Source implements Readable { read(): number { return 12; } }
export function main() { const s: Readable = new Source(); return s.read(); }
