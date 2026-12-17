const child = {stored: 11, get value() { return (() => super.valueOf().stored)(); }};
export function main() { return child.value; }
