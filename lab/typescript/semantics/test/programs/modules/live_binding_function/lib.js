export function f() { return 'first'; }
export function swap() { f = function () { return 'second'; }; }
