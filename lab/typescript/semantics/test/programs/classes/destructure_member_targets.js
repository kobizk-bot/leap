export function main() { const obj = {}; const arr = []; [obj.x, arr[0], obj["y"]] = [1, 2, 3]; return [obj, arr]; }
