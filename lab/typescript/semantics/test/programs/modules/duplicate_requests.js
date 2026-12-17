import { id as a } from './duplicate_requests/lib.js';
import { id as b } from './duplicate_requests/../duplicate_requests/lib.js';
import * as n1 from './duplicate_requests/lib.js';
import * as n2 from './duplicate_requests/./lib.js';
export function main() { return [a === b, n1 === n2]; }
