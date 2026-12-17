import { inner } from './import_namespace_through_named/outer.js';
import * as direct from './import_namespace_through_named/inner.js';
export function main() { return [inner === direct, inner.k]; }
