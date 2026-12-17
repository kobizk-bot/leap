/** Mulberry32: a program's stream depends only on the campaign seed and its index. */
export function random(seed) {
  let state = seed >>> 0;
  return {
    int(limit) {
      state = (state + 0x6d2b79f5) >>> 0;
      let x = Math.imul(state ^ (state >>> 15), state | 1);
      x ^= x + Math.imul(x ^ (x >>> 7), x | 61);
      return ((x ^ (x >>> 14)) >>> 0) % limit;
    },
    pick(items) { return items[this.int(items.length)]; },
  };
}

export const atoms = [
  'undefined', 'null', 'false', 'true', '0', '-0', '1', '-1', '0.5', '-0.5',
  '1.5', '-1.5', 'NaN', 'Infinity', '-Infinity', '5e-324', '-5e-324',
  '2.2250738585072014e-308', '1.7976931348623157e308', '9007199254740991',
  '9007199254740992', '4294967295', '2147483648', '1e21', '1e-7',
  '""', '"0"', '"-0"', '" 0x10 "', '"1.5"', '"NaN"', '"a"',
  '"\\ud800"', '"\\udfff"', '"a\\ud800b"', '"\\ud83d\\ude00"', '"\\u2028"',
  '[]', '[,]', '[1,,3]', '[null]', '({})', '({x:1})',
  '({valueOf(){return 2;}})', '({toString(){return "3";}})',
  '({[Symbol.toPrimitive](hint){return hint === "string" ? "key" : 4;}})',
  'Symbol()', 'Symbol("x")', 'Symbol.for("x")', '(function f(){return 1;})',
];
const binary = ['+', '-', '*', '/', '%', '<', '>', '<=', '>=', '===', '!==', '==', '!=', '&', '|', '^', '<<', '>>', '>>>', 'in', 'instanceof', '&&', '||', '??'];
const unary = ['+', '-', '!', '~', 'typeof ', 'void '];

const regexpAtoms = ['a', 'b', 'A', '1', '.', '\\d', '\\w', '\\W', '\\s', '[ab]', '[^a]', '[a-z]', '[\\w-]',
  '\\u{1F600}', '\\ud83d', 'ſ', '\\k<n>', '\\1', '\\b', '\\B', '^', '$', '[\\q{ab|c}]', '[[a-z]--b]',
  '\\p{L}', '\\P{Lu}', '{', '}', ']', '\\c', '\\0', '\\x41', '(?i:a)', '(?-i:b)'];

/** A random pattern of at most `depth` nested groups, some of them invalid under some flags. */
function regexpPattern(r, depth) {
  const term = () => {
    if (depth > 0 && r.int(3) === 0) {
      const inner = regexpPattern(r, depth - 1);
      return r.pick([`(${inner})`, `(?:${inner})`, `(?<n>${inner})`, `(?=${inner})`, `(?<=${inner})`, `(?!${inner})`, `(?<!${inner})`]);
    }
    return r.pick(regexpAtoms);
  };
  const quantifier = () => r.pick(['', '', '', '*', '+', '?', '*?', '+?', '{2}', '{0,2}', '{1,}?']);
  const alternative = () => Array.from({ length: 1 + r.int(3) }, () => term() + quantifier()).join('');
  return Array.from({ length: 1 + r.int(2) }, alternative).join('|');
}

function numberLiteral(r) {
  const bits = new DataView(new ArrayBuffer(8));
  bits.setUint32(0, r.int(0x100000000)); bits.setUint32(4, r.int(0x100000000));
  const n = bits.getFloat64(0);
  return Object.is(n, -0) ? '-0' : String(n);
}

/** Depth bounds expression evaluation; every leaf is finite and creates bounded objects. */
export function expression(r, depth) {
  if (depth === 0 || r.int(4) === 0) return r.int(4) === 0 ? numberLiteral(r) : r.pick(atoms);
  const e = () => expression(r, depth - 1);
  switch (r.int(9)) {
    case 0: case 1: case 2: return `(${e()} ${r.pick(binary)} ${e()})`;
    case 3: return `(${r.pick(unary)}(${e()}))`;
    case 4: return `(${e()} ? ${e()} : ${e()})`;
    case 5: return `(${e()}, ${e()})`;
    case 6: return `[${e()},,${e()}]`;
    case 7: return `({a:${e()}, [${r.pick(['"x"', '0', 'Symbol.for("k")'])}]:${e()}})`;
    default: return `${r.pick(['Number', 'String', 'Boolean', 'Object.is', 'Number.isFinite', 'Number.isNaN'])}(${e()},${e()})`;
  }
}

// Each scenario supplies a bounded grammar production, with expressions and decisions from its stream.
export const scenarios = {
  expressions(r) { return `return [${expression(r, 3)}, ${expression(r, 3)}];`; },
  coercion(r) {
    const a = r.pick(atoms), b = r.pick(atoms), op = r.pick(binary);
    return `let log=[]; let a={valueOf(){log.push("v");return ${a};},toString(){log.push("s");return ${b};}}; let value; try {value=a ${op} ${expression(r, 1)};} catch(e){value=e.name;} return [value,log];`;
  },
  primitiveHint(r) {
    return `let log=[]; const x={[Symbol.toPrimitive](h){log.push(h);return ${r.pick(atoms)};}}; let a; try {a=${r.pick(['x + 1', '`${x}`', 'x < 1', 'Number(x)', 'String(x)', '({[x]:1})'])};}catch(e){a=e.name;}return [a,log];`;
  },
  descriptors(r) {
    const flag = () => r.pick(['true','false']);
    return `let n=0;const o={};Object.defineProperty(o,"x",{${r.pick([`value:${r.pick(atoms)},writable:${flag()}`, 'get(){return ++n;},set(v){n=v;}'])},enumerable:${flag()},configurable:${flag()}});let a;try{o.x=${r.pick(atoms)};a=o.x;Object.defineProperty(o,"x",{value:7});}catch(e){a=e.name;}return [a,n,Object.getOwnPropertyDescriptors(o),Object.keys(o)];`;
  },
  descriptorOrder(r) {
    return `let log=[];const d={};for(const k of ["enumerable","configurable","value","writable","get","set"])Object.defineProperty(d,k,{get(){log.push(k);return ${r.pick(['undefined', 'false', '1'])};}});try{Object.defineProperty({},"x",d);}catch(e){log.push(e.name);}return log;`;
  },
  prototypeSetter(r) {
    return `let log=[];let p={set x(v){log.push(v);},get x(){return ${r.pick(atoms)};}};let o=Object.create(p);${r.pick(['o.x=3;', 'Object.defineProperty(o,"x",{value:3});', 'Object.assign(o,{x:3});', 'Object.freeze(o);try{o.x=3;}catch(e){log.push(e.name);}'])}return [o.x,log,Object.hasOwn(o,"x")];`;
  },
  arrayLength(r) {
    return `let a=[1,,3,4];Object.defineProperty(a,"${r.int(4)}",{configurable:false${r.int(2)?',writable:false':''}});let log=[];const n={valueOf(){log.push("v");return ${r.pick(['0','1','2','3','4','-0','1.5','NaN','"2"'])};}};try{Object.defineProperty(a,"length",{value:n,writable:${r.pick(['true','false'])}});}catch(e){log.push(e.name);}return [a,log,Object.getOwnPropertyDescriptor(a,"length")];`;
  },
  arrayMethods(r) {
    const method = r.pick(['at','includes','indexOf','lastIndexOf','slice','splice','fill','concat','join','toReversed','with','toSpliced']);
    const args = { at:`${r.int(9)-4}`, includes:r.pick(atoms), indexOf:r.pick(atoms), lastIndexOf:r.pick(atoms), slice:`${r.int(9)-4},${r.int(9)-4}`, splice:`${r.int(9)-4},${r.int(5)},${r.pick(atoms)}`, fill:`${r.pick(atoms)},${r.int(5)-2},${r.int(6)}`, concat:`[${r.pick(atoms)},,2]`, join:'"|"', toReversed:'', with:`${r.int(8)-4},${r.pick(atoms)}`, toSpliced:`${r.int(5)-2},${r.int(3)},${r.pick(atoms)}` };
    return `const a=[${r.pick(atoms)},,${r.pick(atoms)},${r.pick(atoms)}];let v;try{v=a.${method}(${args[method]});}catch(e){v=e.name;}return [v,a];`;
  },
  arrayCallbacks(r) {
    return `let a=[1,,3,4],log=[];let v=a.${r.pick(['map','filter','find','findIndex','findLast','findLastIndex','every','some','forEach','flatMap'])}((x,i)=>{log.push([x,i]);${r.pick(['a[1]=2;', 'a.length=2;', 'a[3]=9;', ''])}return ${r.pick(['x+i','x>2','[x,,i]','false'])};});return [v,log,a];`;
  },
  arrayReduce(r) {
    return `let log=[];const a=[,${r.pick(atoms)},,${r.pick(atoms)}];const v=a.${r.pick(['reduce','reduceRight'])}((s,x,i)=>{log.push(i);return s+x;}${r.int(2)?`,${r.pick(atoms)}`:''});return [v,log];`;
  },
  arrayFrom(r) {
    return `let log=[];let a={length:${r.int(5)},get 0(){log.push(0);this[1]=9;return 3;},1:4};const b=Array.from(a,(x,i)=>{log.push(i);a.length=${r.int(5)};return x;});return [b,log,Array.of(${r.pick(atoms)},${r.pick(atoms)})];`;
  },
  closures(r) {
    const kind = r.pick(['let','var','const']);
    return `let fs=[];${kind==='const'?`for(const i of [0,1,2])`:`for(${kind} i=0;i<3;i++)`}{${r.pick(['fs.push(()=>i);','fs.push(function(){return i;});','let j=i;fs.push(()=>[i,j]);'])}}return fs.map(f=>f());`;
  },
  loopCompletion(r) {
    const c = r.pick(['break outer','continue outer','break inner','continue inner','break','continue']);
    return `let log=[];outer:for(let i=0;i<3;i++){inner:for(let j=0;j<3;j++){try{log.push([i,j]);if(j===${r.int(3)})${c};}finally{log.push("f");}}}return log;`;
  },
  loopKinds(r) {
    return `let i=0,log=[];${r.pick(['while(i++<3){log.push(i);}', 'do {log.push(i++);}while(i<3);', 'for(i=0;i<3;i++){if(i===1)continue;log.push(i);}', 'for(let [x=4,...xs] of [[,1],[2,3]])log.push([x,xs]);', 'let x;for(x of [1,2,3])log.push(x);'])}return log;`;
  },
  recursion(r) {
    return `function f(n,x){if(n===0)return x;return f(n-1,${r.pick(['x+1','!x','[x]','String(x)','x/2'])});}return f(${r.int(5)},${r.pick(atoms)});`;
  },
  finallyCompletion(r) {
    const abrupt = () => r.pick([`return ${r.pick(atoms)};`, `throw ${r.pick(atoms)};`, 'log.push("normal");']);
    return `let log=[];function f(){try{log.push("try");${abrupt()}}catch(e){log.push(["catch",typeof e]);${abrupt()}}finally{log.push("finally");${abrupt()}}}let v;try{v=f();}catch(e){v=["thrown",e];}return [v,log];`;
  },
  switchFallthrough(r) {
    return `let log=[];switch(${r.pick(['0','1','2','3','NaN','"1"'])}){case (log.push("a"),0):log.push(0);${r.int(2)?'break;':''}default:log.push("d");case (log.push("b"),1):log.push(1);${r.int(2)?'break;':''}case (log.push("c"),2):log.push(2);}return log;`;
  },
  destructuring(r) {
    return `let log=[];const src={get a(){log.push("a");return ${r.pick(atoms)};},get b(){log.push("b");return 2;},[Symbol.for("k")]:3};let {a:x=(log.push("default"),7),...rest}=src;let [y=8,,...ys]=[${r.pick(atoms)},,3,4];return [x,rest,y,ys,rest[Symbol.for("k")],log];`;
  },
  destructuringAssign(r) {
    return `let x=0,y=0,rest,log=[];const o={set x(v){log.push(v);}};([o.x,x=${r.int(8)},...rest]=[${r.pick(atoms)},undefined,3]);({a:y=9,...rest}={a:${r.pick(atoms)},b:4});return [x,y,rest,log];`;
  },
  parameters(r) {
    return `let x=1;function f(a=${r.pick(['x','()=>x','arguments[1]'])},...rest){${r.pick(['var x=2;', 'let x=2;', 'var a=3;'])}return [typeof a==="function"?a():a,rest,[...arguments],f.length];}return [f(undefined,4),f(${r.pick(atoms)})];`;
  },
  argumentsObject(r) {
    return `function f(a){let log=[];Object.defineProperty(arguments,"0",{get(){log.push(0);return ${r.pick(atoms)};},configurable:${r.pick(['true','false'])}});arguments.length=${r.int(4)};return [[...arguments],a,log,Object.getOwnPropertyNames(arguments)];}return f(1,2,3);`;
  },
  classes(r) {
    return `let log=[];class A{ x=${r.int(5)}; constructor(v){this.v=v;log.push("A");} get y(){return this.x+this.v;}set y(v){this.v=v;}m(){return this.y;}static z=3;static m(){return this.z;}}class B extends A{x=${r.int(5)};yfield=super.y;constructor(v){super(v);log.push("B");}m(){return ${r.pick(['super.m()','(()=>super.y)()','super.y','super["m"]()'])};}static z=4;static n(){return super.m();}}const b=new B(${r.int(5)});${r.int(2)?'b.y=7;':''}return [b,b.m(),B.n(),log,Object.getPrototypeOf(B)===A];`;
  },
  classKeys(r) {
    return `let n=0,log=[];const key=()=>{log.push(++n);return "k"+n;};class A{[key()]=${r.int(5)};static [key()]=${r.int(5)};[key()](){return n;}get [key()](){return n;}}const a=new A();const b=new A();return [log,Object.keys(a),Object.keys(b),Object.keys(A),Object.getOwnPropertyNames(A.prototype)];`;
  },
  derivedReturn(r) {
    return `class A{constructor(){return ${r.pick(['{}','[]','1','undefined','null'])};}}class B extends A{ x=1;constructor(){${r.pick(['super();return undefined;', 'return {};', 'return null;', 'super();return 1;', 'super();super();', 'return this;'])}}}try{return new B();}catch(e){return e.name;}`;
  },
  classNames(r) {
    return `const C=class ${r.pick(['Named',''])}{static get self(){return ${r.pick(['this','C'])};}m(){return this.constructor.name;}};const o={f:function(){},a:()=>0,get x(){return 1;},set x(v){}};return [C.name,new C().m(),C.self===C,o.f.name,o.a.name,Object.getOwnPropertyDescriptor(o,"x").get.name];`;
  },
  optionalChain(r) {
    return `let n=0;const o=${r.pick(['null','undefined','({x:{v:2,m(){return this.v;}}})'])};let value;try{value=${r.pick(['o?.x.m(++n)','o?.[++n]?.m?.(++n)','(o?.x).m(++n)','o?.x?.m?.(++n)'])};}catch(e){value=e.name;}return [value,n];`;
  },
  iteratorClose(r) {
    return `let log=[],i=0;const xs={[Symbol.iterator](){log.push("iter");return this;},next(){log.push("next");return {value:++i,done:i>3};},return(){log.push("close");${r.pick(['return {};','return 1;','throw new RangeError();'])}}};try{${r.pick(['for(const x of xs){log.push(x);break;}', 'for(const x of xs){throw new TypeError();}', 'const [x]=xs;log.push(x);', 'const [x=(function(){throw new TypeError();})()]=xs;log.push(x);'])}}catch(e){log.push(e.name);}return log;`;
  },
  iteratorProtocol(r) {
    return `let i=0,log=[];const xs={[Symbol.iterator](){return {next(){log.push("n");return {get done(){log.push("d");return i++>=${r.int(4)};},get value(){log.push("v");return i;}};},return(){log.push("r");return {};}};}};let a;try{${r.pick(['a=[...xs];','a=Array.from(xs);','const [x,,...rest]=xs;a=[x,rest];','a=[];for(const x of xs)a.push(x);'])}}catch(e){a=e.name;}return [a,log];`;
  },
  iteratorAbrupt(r) {
    return `let n=0,log=[];const xs={[Symbol.iterator](){return this;},next(){if(++n>3)return {done:true};return {get done(){${r.pick(['throw new TypeError();','return false;'])}},get value(){throw new RangeError();}};},return(){log.push("close");return {};}};try{${r.pick(['const [a]=xs;', 'for(const a of xs)break;', 'Array.from(xs);','[...xs];'])}}catch(e){log.push(e.name);}return log;`;
  },
  mapSet(r) {
    const a = r.pick(atoms), b = r.pick(atoms);
    return `const a=${a},b=${b};const m=new Map([[a,1],[b,2],[-0,3],[NaN,4]]);const s=new Set([a,b,-0,NaN]);m.set(a,5);s.add(b);const before=[m.size,s.size,m.get(a),s.has(a)];m.delete(b);s.delete(a);return [before,[...m],[...s],m.has(b),s.has(b)];`;
  },
  collectionMutation(r) {
    return `const x=new ${r.pick(['Map([[1,1],[2,2],[3,3]])','Set([1,2,3])'])};let log=[];x.forEach((v,k)=>{log.push([v,k]);if(k===1){${r.pick(['x.delete(2);','x.clear();','x.delete(1);'])}} ${r.pick(['x.add?x.add(4):x.set(4,4);',''])}});return [log,[...x]];`;
  },
  iteratorMutation(r) {
    return `const x=new ${r.pick(['Map([[1,1],[2,2]])','Set([1,2])'])};const it=x.${r.pick(['keys','values','entries'])}();let a=it.next();x.delete(2);${r.pick(['x.clear();',''])}x.add?x.add(3):x.set(3,3);return [a,it.next(),it.next(),it.next()];`;
  },
  symbols(r) {
    return `const a=Symbol(${r.pick(['','undefined','""','"x"','"\\ud800"'])}),b=Symbol.for("x");const o={[a]:1,[b]:2,x:3};const p={...o};const {x,...rest}=o;return [a.description,Symbol.keyFor(b),String(a),Object.getOwnPropertySymbols(p).map(s=>s.description),rest[a],[...Object.getOwnPropertyNames(o),...Object.getOwnPropertySymbols(o)].map(k=>typeof k==="symbol"?k.description:k)];`;
  },
  spread(r) {
    return `let log=[];const a={get x(){log.push("x");return ${r.pick(atoms)};},[Symbol.for("s")]:2};Object.defineProperty(a,"hidden",{value:3});const b={before:0,...a,after:4};function f(...xs){return xs;}return [b,b[Symbol.for("s")],f(...[1,,3]),[..."a\\ud800\\ud83d\\ude00"],log];`;
  },
  strings(r) {
    const s = r.pick(['""','"ababa"','"a\\ud800b\\udfff"','"\\ud83d\\ude00x"','" \\ufeffx\\u2028 "']);
    const method = r.pick(['at','charAt','charCodeAt','codePointAt','slice','substring','includes','startsWith','endsWith','indexOf','lastIndexOf','split','padStart','padEnd','repeat','trim','trimStart','trimEnd']);
    const args = {at:r.int(9)-4,charAt:r.int(7)-2,charCodeAt:r.int(7)-2,codePointAt:r.int(7)-2,slice:`${r.int(9)-4},${r.int(9)-4}`,substring:`${r.int(9)-4},${r.int(9)-4}`,substr:`${r.int(9)-4},${r.int(7)-2}`,includes:'"a",1',startsWith:'"a",1',endsWith:'"a",3',indexOf:'"a",1',lastIndexOf:'"a",3',split:r.pick(['undefined','""','"a",2','"b",0']),replace:r.pick(['"a","$$$&$`$\'"','"a",(x,i)=>String(i)']),replaceAll:'"a","x"',padStart:'7,"xy"',padEnd:'7,"xy"',repeat:r.int(4),trim:'',trimStart:'',trimEnd:'',isWellFormed:'',toWellFormed:''};
    return `const s=${s};return s.${method}(${args[method]});`;
  },
  numbers(r) {
    const n = r.pick(atoms.slice(0,25));
    return `const x=${n};return [Number(x),String(x),Number.isInteger(x),Number.isSafeInteger(x),isFinite(x),isNaN(x),parseInt(String(x),${r.pick([0,2,8,10,16,32])}),parseFloat(String(x))];`;
  },
  numberFormatting(r) {
    return `const n=${r.pick(['0','-0','1.25','1.005','2.55','1e21','1e-7','1.7976931348623157e308','5e-324','NaN','Infinity'])};return [n.toFixed(${r.int(8)}),n.toString(),Number.isSafeInteger(n)];`;
  },
  exactMath(r) {
    const method = r.pick(['abs','floor','ceil','round','trunc','sign','max','min']);
    return `return Math.${method}(${r.pick(atoms)},${r.pick(atoms)},${r.pick(atoms)});`;
  },
  objectKeys(r) {
    return `const o={b:1,"2":2,"01":3,"0":4,a:5,[Symbol.for("x")]:6};Object.defineProperty(o,"a",{enumerable:${r.pick(['true','false'])}});return [Object.keys(o),Object.values(o),Object.entries(o),Object.getOwnPropertyNames(o),Object.fromEntries([["__proto__",7],["a",1],["a",2]])];`;
  },
  integrity(r) {
    return `const o=${r.pick(['[1,,3]','({x:1,get y(){return 2;}})','function f(){}'])};Object.${r.pick(['freeze','seal','preventExtensions'])}(o);let log=[];try{o.x=3;}catch(e){log.push(e.name);}try{Object.defineProperty(o,"x",{value:4});}catch(e){log.push(e.name);}return [log,Object.isExtensible(o),Object.isSealed(o),Object.isFrozen(o),Object.getOwnPropertyDescriptors(o)];`;
  },
  json(r) {
    const v = r.pick(['[undefined,NaN,-0,Infinity,,"\\ud800"]','({a:1,b:undefined,c:[1,2]})','({toJSON(k){return [k,2];}})']);
    return `let log=[];const s=JSON.stringify(${v},${r.pick(['undefined','["a","c"]','function(k,v){log.push(k);return typeof v==="number"?v+1:v;}'])},${r.pick(['undefined','2','"--"'])});let p;try{p=JSON.parse(s,(k,v)=>{log.push(k);return v;});}catch(e){p=e.name;}return [s,p,log];`;
  },
  functionCalls(r) {
    return `const o={x:${r.int(8)},f(a=2,...xs){return [this.x,a,xs];}};return [o.f.call({x:9},undefined,3),o.f.apply({x:4},[1,2]),o.f.length,o.f.name,(()=>this)()];`;
  },
  errors(r) {
    const name = r.pick(['Error','TypeError','RangeError','ReferenceError','SyntaxError','SyntaxError']);
    return `const e=new ${name}(${name==='AggregateError'?'[1,2],':''}"message",{cause:${r.pick(atoms)}});return [e.name,e.cause,e instanceof Error,Object.keys(e),Object.getOwnPropertyDescriptor(e,"cause"),${name==='AggregateError'?'e.errors':'Object.getPrototypeOf(e) === '+name+'.prototype'}];`;
  },
  stringCodes(r) {
    return `return [String.fromCharCode(${r.int(131072)},${r.pick(['-1','NaN','Infinity','65536'])}),String.fromCodePoint(${r.pick(['0','55296','1114111','1114112','-1','0.5','NaN'])})];`;
  },
  setOperations(r) {
    return `const a=new Set([1,2,NaN,-0]),b=new Set([2,3,NaN]);const x=a.${r.pick(['union','intersection','difference','symmetricDifference','isSubsetOf','isSupersetOf','isDisjointFrom'])}(b);return [x instanceof Set?[...x]:x,[...a],[...b]];`;
  },
  groups(r) {
    return `let log=[];const xs=[1,2,3,4];const x=${r.pick(['Object','Map'])}.groupBy(xs,(v,i)=>{log.push([v,i]);return ${r.pick(['v%2','Symbol.for("k")','"__proto__"','-0','NaN'])};});return [x instanceof Map?[...x]:[Object.getPrototypeOf(x)===null,Object.getOwnPropertyNames(x),Object.getOwnPropertySymbols(x).map(k=>x[k])],log];`;
  },
  receiverOrder(r) {
    return `let log=[];let o={get x(){log.push("get");return ${r.pick(atoms)};},set x(v){log.push(["set",v]);}};let v;try{v=${r.pick(['o.x++','++o.x','o.x+=2','o["x"]*=3','o.x>>>=1'])};}catch(e){v=e.name;}return [v,log];`;
  },
  arrayElisions(r) {
    return `let log=[],i=0;const xs={[Symbol.iterator](){return this;},next(){return {done:i++>=3,get value(){log.push("value");return i;}};},return(){log.push("return");return {};}};${r.pick(['const [,x]=xs;', 'const [,,]=xs;', 'let x;[,x]=xs;', 'let rest;[,...rest]=xs;', 'for(const [,x] of [xs])log.push(x);'])}return log;`;
  },
  floatingArithmetic(r) {
    const x=numberLiteral(r), y=numberLiteral(r);
    return `return [${x}+(${y}),${x}-(${y}),${x}*(${y}),${x}/(${y}),${x}%(${y}),String(${x}),Math.round(${x}),Math.floor(${y})];`;
  },
  membership(r) {
    return `let log=[];const o={x:1,[Symbol.for("x")]:2};const k={toString(){log.push("key");return "x";}};let v;try{v=${r.pick(['k in o','k in null','Symbol.for("x") in o','[] instanceof Array','o instanceof Object','1 instanceof 2','({}) instanceof ({[Symbol.hasInstance](v){log.push(v.x);return 3;}})'])};}catch(e){v=e.name;}return [v,log];`;
  },
  nestedPatterns(r) {
    return `let log=[];function f([a=7,{b:c=8,...rest}={},...tail]=[]){return [a,c,rest,tail];}let [x,[y=4,...ys]=[],...xs]=[${r.pick(['undefined','1','null'])},[undefined,2],3];return [f([undefined,{b:${r.pick(atoms)},d:2},3]),x,y,ys,xs];`;
  },
  nestedAssignment(r) {
    return `let x,y,z,rest;const o={};([x=3,[o.y=4,...rest],...z]=[undefined,[${r.pick(atoms)},2,3],4]);({a:{b:y=5}={}}={a:{b:${r.pick(atoms)}}});return [x,o.y,rest,z,y];`;
  },
  template(r) {
    return 'let log=[];const v='+r.pick(atoms)+';let s;try{s=`a${v}b\\ud800${v}`;}catch(e){s=e.name;}return [s,log];';
  },
  shortCircuit(r) {
    return `let n=0;let a=${r.pick(atoms)};let x=a ${r.pick(['&&','||','??'])} (++n);let y=a?++n:--n;return [x,y,n];`;
  },
  compound(r) {
    return `let x=${r.pick(atoms)};let y;try{y=(x ${r.pick(['+=','-=','*=','/=','%=','&=','|=','^=','<<=','>>=','>>>='])} ${r.pick(atoms)});}catch(e){y=e.name;}return [x,y];`;
  },
  shadowing(r) {
    return `let log=[];let x=1;{${r.pick(['var y=2;', 'let x=2;', 'const x=2;'])}log.push(x);}function f(){return g();function g(){return x;}}log.push(f());try{const z=1;z=2;}catch(e){log.push(e.name);}return [log,typeof y];`;
  },
  catchPattern(r) {
    return `let log=[];try{try{throw ${r.pick(['{}','null','({a:undefined,b:2})','[1,2]'])};}catch({a=7,...rest}){log.push([a,rest]);${r.pick(['throw new RangeError();','return [a,rest];',''])}}}catch(e){log.push(e.name);}finally{log.push("f");${r.int(2)?'return log;':''}}return log;`;
  },
  labeledBlocks(r) {
    return `let log=[];outer:{inner:{log.push(1);${r.pick(['break inner;','break outer;',''])}log.push(2);}log.push(3);}return log;`;
  },
  arraySort(r) {
    return `const a=[4,,1,3,1,2];let b=a.${r.pick(['sort','toSorted'])}(${r.pick(['undefined','(a,b)=>a-b','(a,b)=>b-a'])});return [a,b];`;
  },
  arrayGeneric(r) {
    return `let log=[];const p={get 1(){log.push(1);return 2;}};const a=Object.create(p);a.length=3;a[0]=1;let b=Array.prototype.${r.pick(['map','filter','slice','includes','find','flatMap'])}.call(a,${r.pick(['x=>x','x=>[x]','undefined'])});return [b,log];`;
  },
  nativeSubclass(r) {
    return `class C extends ${r.pick(['Array','Map','Set','String','Error','Object'])}{x=2;constructor(){super();this.y=3;}}const c=new C();return [c,c.x,c.y,c instanceof C,Object.getPrototypeOf(c)===C.prototype];`;
  },
  classSymbols(r) {
    return `const k=Symbol("m");class A{[k](){return this.x;}get x(){return 3;}static [k](){return 4;}}class B extends A{[k](){return super[k]()+1;}get x(){return ${r.int(6)};}}return [new B()[k](),B[k](),Object.getOwnPropertyDescriptor(A.prototype,k),Object.getOwnPropertyDescriptor(A.prototype,"x").get.name];`;
  },
  stringWrapper(r) {
    return `let o=new String(${r.pick(['"ab"','"\\ud800"','"\\ud83d\\ude00"','""'])});let log=[];try{Object.defineProperty(o,"0",{value:${r.pick(['"a"','"b"','undefined'])}});}catch(e){log.push(e.name);}return [o,Object.keys(o),Object.getOwnPropertyDescriptors(o),[...o],log];`;
  },
  mapConstructorClose(r) {
    return `let n=0,log=[];const xs={[Symbol.iterator](){return this;},next(){return {value:${r.pick(['1','({get 0(){throw new TypeError();}})','[1,2]'])},done:n++>=1};},return(){log.push("close");return {};}};let m;try{m=new Map(xs);}catch(e){m=e.name;}return [m instanceof Map?[...m]:m,log];`;
  },
  regexps(r) {
    const flags = r.pick(['', 'g', 'i', 'gi', 'y', 'gy', 'm', 'gs', 'u', 'gu', 'iu', 'gv', 'iv', 'd', 'gd', 'gimsuyd']);
    const subject = r.pick(['""', '"ab"', '"aAbB12"', '"a\\nb_c"', '"abab ba"', '"x\\ud83d\\ude00y"', '"ſKk"', '"aaa"']);
    const operation = r.pick(['show(re.exec(s))', 're.test(s)', '(m=>m&&[...m])(s.match(re))', '[...s.matchAll(re)].map(show)',
      's.replace(re,"<$&|$1|$<n>|$`|$\'>")', 's.replace(re,(...a)=>JSON.stringify(a))', 's.split(re)', 's.split(re,2)',
      's.search(re)', '[re.source,String(re),re.flags]']);
    return `let re;try{re=new RegExp(${JSON.stringify(regexpPattern(r, 2))},"${flags}");}catch(e){return ["new",e.name];}const s=${subject};const show=m=>m&&[[...m],m.index,m.groups&&{...m.groups}];return [${operation},re.lastIndex];`;
  },
  tdz(r) {
    return `let log=[];try{${r.pick(['let x=x;', 'const [x=x]=[];', 'let {x=x}={};', 'for(let x of [x])log.push(x);', 'switch(0){case 0:log.push(x);break;case 1:let x=1;}', 'function f(a=b,b=2){return a;}f();'])}}catch(e){log.push(e.name);}return log;`;
  },
};

export const families = Object.keys(scenarios);
export function generate(seed, index) {
  const r = random((seed ^ Math.imul(index + 1, 0x9e3779b1)) >>> 0);
  const family = families[index % families.length];
  const body = scenarios[family](r);
  const source = `export function main() {\n  const out = [];\n  try { out.push((() => { ${body} })()); } catch (e) { out.push(["throw", e.name]); }\n  try { out.push(${expression(r, 2)}); } catch (e) { out.push(["throw", e.name]); }\n  return out;\n}\n`;
  return { seed, index, family, source };
}
