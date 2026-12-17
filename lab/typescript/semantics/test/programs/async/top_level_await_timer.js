const v = await new Promise(r => setTimeout(() => r("late"), 2));
export function main() { return v; }
