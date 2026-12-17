import * as mid from './star_export/mid.js';
import { a, b } from './star_export/mid.js';
export function main() { return [a, b, Object.keys(mid), 'default' in mid]; }
