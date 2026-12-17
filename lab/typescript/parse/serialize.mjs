export function numberBits(value) {
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, value, false);
  return view.getBigUint64(0, false).toString(16).padStart(16, '0');
}

export function serializeString(value) {
  let result = '"';
  for (let i = 0; i < value.length; i++) result += value.charCodeAt(i).toString(16).padStart(4, '0');
  return result + '"';
}

/** The value encoding of JS.serialize, with eight levels of object nesting. */
function serializeAt(value, depth) {
  if (value === undefined) return 'u';
  if (value === null) return 'null';
  if (typeof value === 'boolean') return String(value);
  if (typeof value === 'number') return Number.isNaN(value) ? 'n:nan' : 'n:' + numberBits(value);
  if (typeof value === 'string') return serializeString(value);
  if (typeof value === 'symbol') return 'symbol:' + (value.description === undefined ? 'u' : serializeString(value.description));
  if (depth === 0) return '…';
  if (Array.isArray(value)) {
    const elems = [];
    for (let i = 0; i < value.length; i++) {
      const desc = Object.getOwnPropertyDescriptor(value, i);
      elems.push(desc === undefined ? '' : Object.hasOwn(desc, 'value') ? serializeAt(desc.value, depth - 1) : 'accessor');
    }
    return '[' + elems.join(',') + ']';
  }
  if (typeof value === 'function') return 'function';
  if (value instanceof Error) return 'error:' + serializeAt(value.name, depth - 1);
  if (typeof value === 'object') return '{' + Object.keys(value).map(k => {
    const desc = Object.getOwnPropertyDescriptor(value, k);
    return serializeString(k) + ':' + (Object.hasOwn(desc, 'value') ? serializeAt(desc.value, depth - 1) : 'accessor');
  }).join(',') + '}';
  throw new Error(`unsupported serialization type: ${typeof value}`);
}

export function serialize(value) {
  return serializeAt(value, 8);
}
