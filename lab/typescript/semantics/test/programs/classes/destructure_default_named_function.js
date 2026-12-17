export function main() { let f, g; [f = function () {}] = []; ({ g = () => 1 } = {}); return [f.name, g.name]; }
