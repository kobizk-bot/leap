//! `lean-rt stats LEAN_PATH MODULE...`: load the IR of the modules' import closure and count it.
//! `lean-rt dump LEAN_PATH MODULE... -- NAME...`: print the IR of the named declarations.
//! `lean-rt own LEAN_PATH MODULE... -- NAME...`: check the ownership discipline of the named declarations (all
//! without names), print the violations.
#![forbid(unsafe_code)]
use lean_rt::images::Images;
use lean_rt::ir::*;
use lean_rt::name::to_string as name_to_string;
use lean_rt::obj::*;
use lean_rt::typed::Value;
use lean_rt::views::{IrDeclView, Name};

struct NoHost;
impl lean_rt::interp::Host for NoHost {
    fn can_hold_local_handles(&self) -> bool { false }
    fn ext_tag(_: &mut lean_rt::interp::Rt<Self>, _: Ref<'_>) -> lean_rt::interp::R<usize> {
        lean_rt::interp::trap("external object")
    }
    fn ext_proj<'a>(_: &mut lean_rt::interp::Rt<Self>, _: Ref<'a>, _: usize) -> lean_rt::interp::R<Ref<'a>> {
        lean_rt::interp::trap("external object")
    }
    fn ext_sproj(_: &mut lean_rt::interp::Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> lean_rt::interp::R<u64> {
        lean_rt::interp::trap("external object")
    }
}

fn show(o: Ref<'_>) -> String {
    match o.object_kind() {
        ObjKind::Scalar => format!("{}", o.unbox()),
        ObjKind::String => format!("{:?}", o.str()),
        ObjKind::Ctor(t) => {
            let fs: Vec<String> = o.children().map(show).collect();
            format!("(#{t} {})", fs.join(" "))
        }
        _ => format!("<tag {}>", o.tag()),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args[1] == "run" {
        let search = args[2].split(':').map(Into::into).collect();
        let rest = &args[3..];
        let split = rest.iter().position(|a| a == "--").unwrap();
        let roots: Vec<_> = rest[..split].iter().map(|m| Obj::<lean_rt::views::Name>::of_str(m).persist()).collect();
        let t = std::time::Instant::now();
        let images = lean_rt::images::Images::imported(search, &roots, &mut |_| None).unwrap_or_else(|e| panic!("{e}"));
        let (mut rt, _im) = lean_rt::load::load(NoHost, images, &[], |_| {}).unwrap_or_else(|e| panic!("{e}"));
        eprintln!("loaded {} functions in {:?}", rt.fns.len(), t.elapsed());
        rt.trace = std::env::var("LEAN_RT_TRACE").is_ok();
        if rest[split + 1] == "--missing" {
            for f in rt.fns.iter() {
                if let (lean_rt::interp::Kind::Missing, Some(h)) = (&f.kind, &f.head) {
                    println!("{} {:?}", head_string(h), h.ext);
                }
            }
            return;
        }
        let target = Obj::<Name>::of_str(&rest[split + 1]);
        let f = rt.find_name(target.borrow()).expect("no such function");
        let vs: Vec<Value> = rest[split + 2..]
            .iter()
            .map(|a| match a.parse::<usize>() {
                Ok(n) => Value::Obj(Obj::scalar(n)),
                Err(_) if a == "_" => Value::Obj(Obj::scalar(0)),
                Err(_) => Value::Obj(Obj::string(a)),
            })
            .collect();
        let t = std::time::Instant::now();
        match rt.call_values(f, vs) {
            Ok(r) => println!("{}", show(r.borrow())),
            Err(e) => println!("trap: {}", e.0),
        }
        eprintln!("finished in {:?}", t.elapsed());
        return;
    }
    let args: Vec<String> = std::env::args().collect();
    let search = args[2].split(':').map(Into::into).collect();
    let rest = &args[3..];
    let split = rest.iter().position(|a| a == "--").unwrap_or(rest.len());
    let roots: Vec<_> = rest[..split].iter().map(|m| Obj::<lean_rt::views::Name>::of_str(m).persist()).collect();
    let t = std::time::Instant::now();
    let im = Images::imported(search, &roots, &mut |_| None).unwrap_or_else(|e| panic!("{e}"));
    let mut decls = 0;
    let mut externs = 0;
    let mut by_name = std::collections::HashMap::new();
    for m in im.modules() {
        if let Some(ds) = Images::ir_decls(m) {
            for d in ds.iter() {
                decls += 1;
                let name = match d.view() {
                    IrDeclView::Fdecl(x) => x.f(),
                    IrDeclView::Extern(x) => { externs += 1; x.f() }
                };
                by_name.insert(lean_rt::name::to_string(name), d);
            }
        }
    }
    eprintln!("{} modules, {decls} IR declarations ({externs} extern) in {:?}", im.modules().len(), t.elapsed());
    if args[1] == "entries" {
        let i = im.modules().len() - 1;
        let show = |root: Ref<'_>, what: &str| {
            let es = root.field(4);
            for k in 0..es.array_size() {
                let p = es.array_get(k);
                let name = p.field(0).downcast::<Name>().expect("extension name");
                println!("{what} {} {}", name_to_string(name), p.field(1).array_size());
            }
        };
        show(im.modules()[i].ir.root(), "ir");
        let parts = im.olean(i).unwrap();
        for (k, p) in parts.iter().enumerate() {
            show(p.root(), ["olean", "server", "private"][k]);
        }
    }
    if args[1] == "externs" {
        let mut v: Vec<_> = by_name.iter().filter(|(_, d)| matches!(d.view(), IrDeclView::Extern(_))).collect();
        v.sort_by_key(|(n, _)| (*n).clone());
        for (_, &d) in v {
            let h = decode_head(d);
            println!("{} {:?}", head_string(&h), h.ext.unwrap());
        }
    }
    if args[1] == "decode" {
        struct R;
        impl Resolve for R {
            fn fun(&mut self, _: Ref<'_, Name>) -> u32 {
                0
            }
        }
        let (mut n, mut instrs, mut structs) = (0, 0usize, 0);
        fn count(b: &Block, c: &mut usize, s: &mut usize) {
            *c += b.instrs.len() + 1;
            for i in &b.instrs {
                if let Instr::VDecl(_, Ty::Struct | Ty::Union, _) = i {
                    *s += 1;
                }
            }
            if let Term::Case(_, _, _, alts) = &*b.term {
                for (_, _, a) in alts {
                    count(a, c, s);
                }
            }
        }
        for &d in by_name.values() {
            let h = decode_head(d);
            if h.ext.is_none() {
                let c = decode_code(&h, &mut R);
                count(&c.body, &mut instrs, &mut structs);
                for j in &c.jps {
                    count(&j.body, &mut instrs, &mut structs);
                }
                n += 1;
            }
        }
        eprintln!("decoded {n} bodies, {instrs} instructions, {structs} struct/union values in {:?}", t.elapsed());
    }
    if args[1] == "own" {
        struct Names(Vec<String>, std::collections::HashMap<String, u32>);
        impl Resolve for Names {
            fn fun(&mut self, name: Ref<'_, Name>) -> u32 {
                let n = name_to_string(name);
                if let Some(&i) = self.1.get(&n) { return i; }
                self.0.push(n.clone());
                self.1.insert(n, self.0.len() as u32 - 1);
                self.0.len() as u32 - 1
            }
        }
        let mut all: Vec<&String> = rest[split + 1..].iter().collect();
        if all.is_empty() {
            all = by_name.iter().filter(|(_, d)| matches!(d.view(), IrDeclView::Fdecl(_))).map(|(n, _)| n).collect();
            all.sort();
        }
        let (mut bad, mut partly, t) = (0, 0, std::time::Instant::now());
        for n in &all {
            let Some(&d) = by_name.get(*n) else { println!("{n}: no IR"); continue };
            let h = decode_head(d);
            if h.ext.is_some() || lean_rt::ownership::exempt(n) { continue; }
            let mut names = Names(Vec::new(), Default::default());
            let c = decode_code(&h, &mut names);
            let params = |g: u32| by_name.get(&names.0[g as usize]).map(|&d| decode_head(d).params);
            let name = |g: u32| names.0[g as usize].clone();
            match lean_rt::ownership::check(&c, &h.params, &params, &name) {
                Ok(true) => if all.len() <= 100 { println!("{n}: ok") },
                Ok(false) => { partly += 1; println!("{n}: partly checked: its paths exceed the budget") }
                Err(e) => { bad += 1; println!("{n}: {e}") }
            }
        }
        eprintln!("{bad} of {} declarations with violations, {partly} partly checked, in {:?}", all.len(), t.elapsed());
    }
    if args[1] == "dump" {
        for n in &rest[split + 1..] {
            match by_name.get(n) {
                Some(&d) => {
                    let h = decode_head(d);
                    println!("{}", head_string(&h));
                    if h.ext.is_none() {
                        struct R;
                        impl Resolve for R {
                            fn fun(&mut self, _: Ref<'_, lean_rt::views::Name>) -> u32 {
                                0
                            }
                        }
                        let c = decode_code(&h, &mut R);
                        println!("{:#?}", c.body);
                    } else {
                        println!("  extern {:?}", h.ext);
                    }
                }
                None => println!("-- {n}: no IR"),
            }
        }
    }
}
