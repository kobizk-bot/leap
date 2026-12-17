function Base(x) { this.x = x; }
Base.prototype.get = function () { return this.x; };
class D extends Base { constructor() { super(9); } twice() { return super.get() * 2; } }
export function main() { const d = new D(); return [d.get(), d.twice(), d instanceof Base]; }
