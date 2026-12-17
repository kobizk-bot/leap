import * as outer from './namespace_get_namespace_export/outer.js';
export function main() { return [Object.keys(outer), outer.inner.deep, outer.inner === outer.again]; }
