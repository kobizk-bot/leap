import { left } from './evaluation_order_diamond/left.js';
import { right } from './evaluation_order_diamond/right.js';
import { count } from './evaluation_order_diamond/base.js';
export function main() { return [left, right, count]; }
