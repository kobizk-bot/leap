class Base { static label = 'base'; static get nameTag() { return this.label; } }
class Child extends Base { static label = 'child'; }
export function main() { return [Base.nameTag, Child.nameTag]; }
