import * as self from './self_import.js';
import { value as mine } from './self_import.js';
export const value = 'v';
export function main() { return [self.value, mine, self.main === main, Object.keys(self)]; }
