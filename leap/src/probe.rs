//! Smoke tests of the engine on the Mathlib environment.
use crate::expr::Expr;
use crate::meta::Meta;

pub fn run(m: &mut Meta) {
    let goals = [
        ("Field", "Real"),
        ("Ring", "Int"),
        ("CommRing", "Rat"),
        ("TopologicalSpace", "Real"),
        ("AddCommMonoid", "Nat"),
        ("Inhabited", "Nat"),
        ("NormedField", "Complex"),
        ("LinearOrder", "Real"),
        ("MetricSpace", "Real"),
        ("CompleteLattice", "ENNReal"),
    ];
    for (c, t) in goals {
        let cn = m.n(c);
        let tn = m.n(t);
        let Some(ci) = m.env.get(&m.st, cn) else { println!("no class {c}"); continue };
        let nl = ci.lparams.len();
        let us: Vec<_> = (0..nl).map(|_| m.new_lmvar()).collect();
        let cls = m.st.cnst(cn, &us);
        let ty = m.st.cnst(tn, &[]);
        let goal = m.st.app(cls, ty);
        let before = crate::instr::count();
        let r = m.synth_instance(goal);
        let after = crate::instr::count();
        match r {
            Ok(Some(v)) => {
                let v = m.instantiate_mvars(v);
                println!("{c} {t}: {} ({} M instr)", show(m, v, 6), (after - before) / 1_000_000);
            }
            Ok(None) => println!("{c} {t}: none ({} M instr)", (after - before) / 1_000_000),
            Err(e) => println!("{c} {t}: error {e:?}"),
        }
    }
}

pub fn show(m: &Meta, e: Expr, depth: u32) -> String {
    crate::pp::pp(m, e, depth)
}
