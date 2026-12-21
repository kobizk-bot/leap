//! The fixtures of the artifact encodings `FORMAT` records, each written by its production writer: every case of the
//! encoding, so that a change to the bytes any of them writes is a change to the format. The kernel section's are the
//! kernel worker's (`kernel::worker`'s tests).
#![forbid(unsafe_code)]
use crate::artifact::{DirectImport, Header, Import, Origin, Section, assert_format, path, store};
use crate::env::{Block, Const, Env, Hints, Kind, RecRule, Store};
use crate::expr::{BI, E, KVal};
use crate::name::Name;

#[test]
fn container() {
    let dir = std::env::temp_dir().join(format!("leap-format-container-{}", std::process::id()));
    let header = Header { module: "Format.Container".into(), origin: Origin::StandIn, base: [5; 32],
        direct: vec![DirectImport { module: "A".into(), public: true, all: false, meta: false },
            DirectImport { module: "Bé".into(), public: false, all: true, meta: true }] };
    let manifest = vec![Import { module: "A".into(), hash: [1; 32], stand_in: false }, Import { module: "Bé".into(), hash: [2; 32], stand_in: true }];
    let region = vec![9u8; 4096 + 3];
    let ir_region = vec![7u8; 4096 + 1];
    let states_region = vec![5u8; 16];
    let cold_region = vec![3u8; 4096 + 2];
    let sections: [(Section, &[u8]); 8] = [
        (Section::Constants, b"c"), (Section::Records, b""), (Section::Entries, &region),
        (Section::Module, b"{}"), (Section::Kernel, b"kernel"),
        (Section::Ir, &ir_region), (Section::States, &states_region), (Section::ColdEntries, &cold_region),
    ];
    let hash = store(&dir, &header, &manifest, &sections).unwrap();
    let bytes = std::fs::read(path(&dir, &hash)).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    assert_format("container", &bytes);
}

#[test]
fn entries() {
    use lean_rt::obj::*;
    let name = lean_rt::name::mk_num(Obj::<lean_rt::views::Name>::of_str("Format.entries"), 3).erase();
    let bytes = Obj::<lean_rt::containers::ByteArray>::of_slice(&[1u8, 2, 3]).erase();
    let mut fields = Obj::ctor(
        2,
        [name.clone(), Obj::string("λ entry"), Obj::<lean_rt::containers::Int>::of_int(num_bigint::BigInt::from(-3) << 90).erase()],
        12,
    );
    fields.set_scalar_field::<u64>(3, 0, 0x0123_4567_89ab_cdef);
    fields.set_scalar_field::<u32>(3, 8, 77);
    let thunk = lean_rt::prims::sys::pure_thunk(Obj::string("forced"));
    let cell = Obj::new_cell(Obj::scalar(4));
    let mk_ext = |ext: &str, v: usize| {
        Obj::ctor(0, [Obj::<lean_rt::views::Name>::of_str(ext).erase(), Obj::array([Obj::scalar(v)].into_iter())], 0)
    };
    let ext_entries = Obj::array([
        mk_ext("Lean.Meta.simpExtension", 1),
        mk_ext(crate::elab::lean_meta::SPEC_CACHE_EXT, 2),
        mk_ext("Lean.Compiler.LCNF.monoExt", 3),
        mk_ext("_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt", 4),
        mk_ext("Lean.Compiler.inlineAttrs", 5),
        mk_ext("Lean.declRangeExt", 6),
        mk_ext("Lean.docStringExt", 7),
        mk_ext("_private.Lean.DocString.Extension.0.Lean.moduleDocExt", 8),
        mk_ext("Lean.versoDocStringExt", 9),
        mk_ext("Lean.Meta.completionBlackListExt", 10),
        mk_ext("Lean.IR.declMapExt", 11),
    ].into_iter());
    let (hot, cold, _, decl_map) = crate::elab::lean_meta::split_entries(ext_entries.borrow(), true);
    let split = Obj::ctor(0, [hot, cold.unwrap_or_else(|| Obj::scalar(0)), decl_map.unwrap_or_else(|| Obj::scalar(0))], 0);
    let root = Obj::array([fields, bytes, thunk, cell, Obj::scalar(7), name, Obj::string(""), split].into_iter());
    let compacted = lean_rt::region::compact(root.borrow(), 0x5a5a_0000_0000, &mut |_| unreachable!("no externals")).unwrap();
    assert_format("entries", &compacted.bytes);
}

#[test]
fn constants() {
    let mut st = Store::empty();
    let n = |st: &mut Store, s: &str| st.names.of(s);
    let (u, v) = (n(&mut st, "u"), n(&mut st, "v"));
    let (lu, lv) = (st.lv.param(u), st.lv.param(v));
    let su = st.lv.succ(lu);
    let max = st.lv.max_raw(su, lv);
    let imax = st.lv.imax_raw(lv, max);
    let sort = st.sort(imax);
    let prop = st.prop();
    let nat = n(&mut st, "Nat");
    let nat_ty = st.cnst(nat, &[]);
    let big = st.ex.bignats.intern(num_bigint::BigUint::from(1u8) << 100);
    let big = st.mk(E::BigNat(big));
    let text = st.ex.strs.intern("ü literal".into());
    let text = st.mk(E::Str(text));
    let small = st.nat_lit(42);
    let key = st.names.num(nat, 7);
    let i = n(&mut st, "i");
    let kv = st.kv(&[(key, KVal::Str("s".into())), (nat, KVal::Bool(true)), (u, KVal::Name(nat)),
        (v, KVal::Nat(num_bigint::BigUint::from(1u8) << 70)), (i, KVal::Int((-5).into()))]);
    let x = n(&mut st, "x");
    let b0 = st.bvar(0);
    let body = st.mk(E::Let(x, nat_ty, small, b0, true));
    let proj = st.proj(nat, 1, b0);
    let app = st.app(proj, big);
    let app = st.app(app, text);
    let lam = st.lam(x, BI::Implicit, nat_ty, body);
    let pi = st.pi(x, BI::Inst, nat_ty, sort);
    let pi = st.pi(x, BI::StrictImplicit, nat_ty, pi);
    let annotated = st.mdata(kv, app);
    let c = |name, lparams: &[Name], ty, kind| Const { name, lparams: lparams.to_vec(), ty, kind, unsafe_: false };
    let (ind, mk, rec) = (n(&mut st, "Format.T"), n(&mut st, "Format.T.mk"), n(&mut st, "Format.T.rec"));
    let mut consts = vec![
        c(n(&mut st, "Format.ax"), &[u, v], pi, Kind::Axiom),
        c(n(&mut st, "Format.def"), &[u], nat_ty, Kind::Def { value: lam, hints: Hints::Regular(3), all: Block::Alone, partial: false }),
        c(n(&mut st, "Format.abbrev"), &[], nat_ty, Kind::Def { value: annotated, hints: Hints::Abbrev, all: Block::Alone, partial: true }),
        c(n(&mut st, "Format.opaqueHints"), &[], nat_ty, Kind::Def { value: small, hints: Hints::Opaque, all: Block::Mutual(vec![nat, x]), partial: false }),
        c(n(&mut st, "Format.thm"), &[], prop, Kind::Thm { value: prop.into(), all: Block::Alone }),
        c(n(&mut st, "Format.opaque"), &[], nat_ty, Kind::Opaque { value: small, all: Block::Alone }),
        c(n(&mut st, "Quot"), &[u], sort, Kind::Quot(0)),
        c(n(&mut st, "Quot.mk"), &[u], sort, Kind::Quot(1)),
        c(n(&mut st, "Quot.lift"), &[u, v], sort, Kind::Quot(2)),
        c(n(&mut st, "Quot.ind"), &[u], sort, Kind::Quot(3)),
        c(ind, &[u], sort, Kind::Induct { nparams: 1, nindices: 0, all: vec![ind], ctors: vec![mk], is_rec: true, reflexive: true, nnested: 2 }),
        c(mk, &[u], pi, Kind::Ctor { induct: ind, cidx: 0, nparams: 1, nfields: 2 }),
        c(rec, &[u, v], pi, Kind::Rec { all: vec![ind], nparams: 1, nindices: 0, nmotives: 1, nminors: 1,
            rules: vec![RecRule { ctor: mk, nfields: 2, rhs: lam }], k: true }),
    ];
    consts[5].unsafe_ = true;
    let bytes = crate::build::write::Writer::checkpoint(&st, &consts.iter().collect::<Vec<_>>(), &Env::new(Vec::new()));
    assert_format("constants", &bytes);
}

#[test]
fn records() {
    let mut names = crate::name::Names::new();
    let mut recs = Vec::new();
    let mut expected_jsonl = String::new();
    for line in include_str!("format_fixtures/records.jsonl").lines() {
        let record = crate::record::Record::from_json(&mut names, &crate::json::J::parse(line)).unwrap_or_else(|e| panic!("{line}: {e:?}"));
        expected_jsonl.push_str(&record.to_json(&names).to_string());
        expected_jsonl.push('\n');
        recs.push(record);
    }
    let bytes = crate::record_bin::encode(&names, &recs);
    let mut names2 = crate::name::Names::new();
    let roundtrip = crate::record_bin::decode(&mut names2, &bytes).expect("decode binary records fixture");
    let mut got_jsonl = String::new();
    for r in &roundtrip {
        got_jsonl.push_str(&r.to_json(&names2).to_string());
        got_jsonl.push('\n');
    }
    assert_eq!(got_jsonl, expected_jsonl);
    assert_format("records", &bytes);
}

#[test]
fn module() {
    let mut names = crate::name::Names::new();
    let data: crate::build::module_data::ModuleData = serde_json::from_str(include_str!("format_fixtures/module.json")).unwrap();
    let entries = data.parser.as_array().unwrap().iter().map(|e| crate::parse::state::entry_of(&mut names, e).unwrap()).collect();
    let parse = crate::parse::state::Module { imports: data.imports.clone(), entries };
    let data = crate::build::module_data::ModuleData { parser: crate::build::equiv::parser_entries(&names, &parse), ..data };
    assert_format("module", &serde_json::to_vec(&data).unwrap());
}
