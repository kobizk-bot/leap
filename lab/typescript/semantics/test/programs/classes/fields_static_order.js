export function main() {
  const log = [];
  class A { static x = (log[log.length] = "x", 1); static m() {} static y = (log[log.length] = "y:" + A.x, 2); }
  log[log.length] = "after";
  return [log, A.x, A.y];
}
