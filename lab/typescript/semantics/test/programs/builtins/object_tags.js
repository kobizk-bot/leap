export function main() {
  const f=Object.prototype.toString;return [f.call(undefined),f.call(null),f.call(1),f.call(true),f.call("a"),f.call([]),f.call(function(){}),f.call(new Error()),f.call({})];
}
