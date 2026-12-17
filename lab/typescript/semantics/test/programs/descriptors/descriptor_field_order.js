export function main() {
  const log = []; const d = {}; for (const k of ["enumerable", "configurable", "value", "writable", "get", "set"]) {Object.defineProperty(d, k, {get: function(){log.push(k); return undefined;}});} try {Object.defineProperty({}, "x", d);} catch(e) {} return log;
}
