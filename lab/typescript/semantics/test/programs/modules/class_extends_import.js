import Base, { mixin } from './class_extends_import/base.js';
class Derived extends Base { name() { return 'derived:' + super.name(); } }
export function main() { return [new Derived().name(), mixin(new Derived())]; }
