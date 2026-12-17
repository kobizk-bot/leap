export function main() {
  const o={x:1};return [o.hasOwnProperty("x"),o.propertyIsEnumerable("x"),o.propertyIsEnumerable("toString"),Object.prototype.hasOwnProperty.call("ab",0)];
}
