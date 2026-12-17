import * as a from './namespace_identity/lib.js';
import * as b from './namespace_identity/lib.js';
import { self, ns } from './namespace_identity/other.js';
export function main() { return [a === b, a === ns, self.ns === ns]; }
