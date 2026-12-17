import { shared } from './star_export_same_binding/mid.js';
import * as mid from './star_export_same_binding/mid.js';
export function main() { return [shared, Object.keys(mid)]; }
