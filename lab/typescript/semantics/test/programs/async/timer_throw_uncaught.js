export function main() { setTimeout(() => { throw new TypeError("late"); }, 1); setTimeout(() => console.log("never"), 2); return "returned"; }
