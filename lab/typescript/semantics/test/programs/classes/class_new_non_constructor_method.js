class A { m() {} static s() {} }
export function main() { const out = []; try { new (new A().m)(); out[0] = "no error"; } catch (e) { out[0] = e.name; } try { new A.s(); out[1] = "no error"; } catch (e) { out[1] = e.name; } const o = { f() {} }; try { new o.f(); out[2] = "no error"; } catch (e) { out[2] = e.name; } return out; }
