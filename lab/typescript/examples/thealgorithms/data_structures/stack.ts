/* Stack data-structure. It's work is based on the LIFO method (last-IN-first-OUT).
 * It means that elements added to the stack are placed on the top and only the
 * last element (from the top) can be reached. After we get access to the last
 * element, it pops from the stack.
 * This is a class-based implementation of a Stack.
 */
export class Stack {
  private stack: number[] = []
  private limit: number

  /**
   * constructor of the stack, can set a limit, if not provided there is no limit to the stack.
   * @param {number} [limit=Number.MAX_VALUE] the limit of the stack
   * @ensures this.stack.length === 0 && same(this.limit, limit)
   */
  constructor(limit: number) {
    this.limit = limit
  }

  /**
   * @function push
   * @description - adds a new element to the stack
   * @param {T} value - the new value to add
   * @requires this.stack.length < 4294967295 && this.stack.length + 1 <= this.limit
   * @ensures same(this.stack, [...old(this.stack), value]) && same(this.limit, old(this.limit))
   */
  push(value: number) {
    if (this.length() + 1 > this.limit) {
      throw new Error('Stack Overflow')
    }

    this.stack.push(value)
  }

  /**
   * @function pop
   * @description - remove an element from the top
   * @throws will throw an error if the stack is empty
   * @return {T} removed element
   * @requires this.stack.length > 0
   * @ensures same([...this.stack, result], old(this.stack)) && same(this.limit, old(this.limit))
   */
  pop(): number {
    if (this.length() !== 0) {
      return this.stack.pop() as number
    }

    throw new Error('Stack Underflow')
  }

  /**
   * @function length
   * @description - number of elements in the stack
   * @return {number} the number of elements in the stack
   * @spec
   */
  length(): number {
    return this.stack.length
  }

  /**
   * @function isEmpty
   * @description - check if the stack is empty
   * @return {boolean} returns true if the stack is empty, otherwise false
   * @spec
   */
  isEmpty(): boolean {
    return this.length() === 0
  }

  /**
   * @function top
   * @description - return the last element in the stack without removing it
   * @return {T | null} return the last element or null if the stack is empty
   * @ensures this.stack.length === 0 ? result === null : result !== null && same(result, this.stack[this.stack.length - 1])
   */
  top(): number | null {
    if (this.length() !== 0) {
      return this.stack[this.length() - 1]
    }

    return null
  }
}
