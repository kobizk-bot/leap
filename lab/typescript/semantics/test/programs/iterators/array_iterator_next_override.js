export function main() {
  const proto = Object.getPrototypeOf([].values());
  const next = proto.next;
  let calls = 0;
  proto.next = function () { calls++; return next.call(this); };
  const r = [...[1, 2, 3]];
  proto.next = next;
  return [r, calls];
}
