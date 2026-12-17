export function main() { const pair = {left: 1, right: 2}; [pair.left, pair.right] = [pair.right, pair.left]; return pair; }
