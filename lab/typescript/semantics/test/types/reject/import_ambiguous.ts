// expect: 2:1: the export 'x' is ambiguous: several 'export *' declarations provide it
import { x } from '../modules/ambiguous.ts';

export const y: number = x;
