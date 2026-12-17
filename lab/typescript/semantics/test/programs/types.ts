interface Box<T> { value: T }
type Truth = boolean;
export function main(): Truth { const x: Box<boolean> = {value: true}; return (x as Box<boolean>).value satisfies Truth; }
