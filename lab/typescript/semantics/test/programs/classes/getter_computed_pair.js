const key = 'amount';
class Account { balance = 1; get [key]() { return this.balance; } set [key](v) { this.balance = v; } }
export function main() { const a = new Account(); a.amount += 4; return [a.amount, Object.keys(a)]; }
