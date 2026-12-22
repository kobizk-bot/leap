//! Lean's `Meta/StringLitProof`: kernel-cheap proofs about `String` literals.
use super::Elab;
use crate::core::Core;
use crate::expr::Expr;
use crate::level::Level;
use num_bigint::BigUint;

impl<C: Core> Elab<C> {
    /// `toExpr` of a `List Char`.
    pub(super) fn char_list_to_expr(&mut self, cs: &[char]) -> Expr {
        let ch = self.m.n("Char");
        let ch = self.m.st().cnst(ch, &[]);
        let of_nat = self.m.n("Char.ofNat");
        let of_nat = self.m.st().cnst(of_nat, &[]);
        let nil = self.m.n("List.nil");
        let nil = self.m.st().cnst(nil, &[Level(0)]);
        let cons = self.m.n("List.cons");
        let cons = self.m.st().cnst(cons, &[Level(0)]);
        let mut l = self.m.st().app(nil, ch);
        for &c in cs.iter().rev() {
            let n = self.mk_raw_nat(BigUint::from(c as u32));
            let c = self.m.st().app(of_nat, n);
            l = self.m.st().apps(cons, &[ch, c, l]);
        }
        l
    }

    /// `mkStringLitNeProof s₁ s₂`: `String.Internal.ofList_ne_ofList l₁ l₂ i (Eq.refl false)`, a proof of
    /// `String.ofList l₁ ≠ String.ofList l₂` for distinct literals, `i` the first position where they differ (the
    /// length of the shorter one when it is a prefix of the other).
    pub(super) fn mk_string_lit_ne_proof(&mut self, s1: &str, s2: &str) -> Expr {
        let l1: Vec<char> = s1.chars().collect();
        let l2: Vec<char> = s2.chars().collect();
        let i = l1.iter().zip(&l2).take_while(|(a, b)| a == b).count();
        let l1 = self.char_list_to_expr(&l1);
        let l2 = self.char_list_to_expr(&l2);
        let i = self.mk_raw_nat(BigUint::from(i));
        let h = self.eq_refl_false();
        let ne = self.m.n("String.Internal.ofList_ne_ofList");
        let ne = self.m.st().cnst(ne, &[]);
        self.m.st().apps(ne, &[l1, l2, i, h])
    }

    /// `stringLitCode s`: the value of `String.Internal.code s`.
    pub(super) fn string_lit_code(s: &str) -> BigUint {
        s.chars().rev().fold(BigUint::from(0u32), |n, c| BigUint::from(c as u32) + 1u32 + n * 2097152u32)
    }

    /// `mkStringLitCodeProof s`: the numeral `stringLitCode s` and a proof
    /// `String.Internal.code_ofList l n (Eq.refl n)` of `String.Internal.code s = n`.
    pub(super) fn mk_string_lit_code_proof(&mut self, s: &str) -> (Expr, Expr) {
        let n = self.mk_raw_nat(Self::string_lit_code(s));
        let nat = self.m.n("Nat");
        let nat = self.m.st().cnst(nat, &[]);
        let refl = self.m.n("Eq.refl");
        let one = self.m.st().lv.one();
        let refl = self.m.st().cnst(refl, &[one]);
        let h = self.m.st().apps(refl, &[nat, n]);
        let cs: Vec<char> = s.chars().collect();
        let l = self.char_list_to_expr(&cs);
        let code = self.m.n("String.Internal.code_ofList");
        let code = self.m.st().cnst(code, &[]);
        (n, self.m.st().apps(code, &[l, n, h]))
    }

    /// `Eq.refl false : false = false`.
    pub(super) fn eq_refl_false(&mut self) -> Expr {
        let bool_t = self.m.n("Bool");
        let bool_t = self.m.st().cnst(bool_t, &[]);
        let ff = self.m.n("Bool.false");
        let ff = self.m.st().cnst(ff, &[]);
        let refl = self.m.n("Eq.refl");
        let one = self.m.st().lv.one();
        let refl = self.m.st().cnst(refl, &[one]);
        self.m.st().apps(refl, &[bool_t, ff])
    }
}
