impl Context {
    pub(crate) fn get(&self, text: &str) -> Option<Name> {
        position(text).and_then(|i| self.names[i])
    }
}

/// The spellings checking resolves.
pub(crate) const FIXED: [&str; 25] = [
    // `nbe::Known`.
    "Nat", "Nat.zero", "Nat.succ", "String", "String.ofList", "Char", "Char.ofNat", "List", "List.nil", "List.cons",
    "Bool.true", "Bool.false", crate::nbe::EAGER_REDUCE_NAME, "And",
    // The reserved signatures (`builtins::expected_type`) and the quotient's prerequisites.
    "True", "Bool", "Eq", "Nonempty", "Iff", "Quot", "Quot.mk",
    // The binder annotation gadgets (`inductive::Gadgets`).
    "outParam", "semiOutParam", "optParam", "autoParam",
];

mod tests {
    /// Each spelling is dotted components, none empty, without quoting or numeric components, so its display string
    /// is that of exactly one structural name.
    #[test]
    fn a_spelling_displays_one_structural_name() {
        for spelling in super::SPELLINGS {
            assert!(!spelling.contains(['«', '»', '#']), "{spelling}");
            assert!(spelling.split('.').all(|part| !part.is_empty()), "{spelling}");
        }
    }

    /// Every builtin `nbe::Known` resolves is a spelling: one that were not would be absent in a job's context and
    /// present on the parser.
    #[test]
    fn every_known_builtin_is_a_spelling() {
        crate::nbe::Known::resolved(|text| {
            assert!(super::SPELLINGS.binary_search(&text).is_ok(), "{text}");
            None
        });
    }

    /// [`SPELLINGS`] is [`FIXED`] sorted, with no spelling twice, as its binary search needs.
    #[test]
    fn spellings_are_the_fixed_ones_sorted_and_distinct() {
        assert!(super::SPELLINGS.windows(2).all(|w| w[0] < w[1]));
        let mut fixed = super::FIXED;
        fixed.sort();
        assert_eq!(fixed, super::SPELLINGS);
    }

    /// The names `fixed_artifact_name` accepts today, which the protected names are with the context spellings: 50
    /// in all. Each protected recursor's inductive is protected too.
    const FIXED_ARTIFACT_NAMES: [&str; 45] = [
        "False", "True", "True.intro", "Eq", "Eq.refl", "Nat", "Nat.zero", "Nat.succ", "Bool", "Bool.false", "Bool.true",
        "Nonempty", "Nonempty.intro", "Iff", "Iff.intro", "propext", "Classical.choice", "Quot", "Quot.mk", "Quot.lift",
        "Quot.ind", "Quot.sound", "Lean.trustCompiler", "String", "String.ofList", "Char", "Char.ofNat", "List",
        "List.nil", "List.cons", "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.div", "Nat.mod", "Nat.gcd", "Nat.beq",
        "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight", "eagerReduce",
    ];

    #[test]
    fn protected_names_are_the_spellings_and_the_fixed_artifact_names() {
        use super::*;
        let fixed = FIXED_ARTIFACT_NAMES;
        assert_eq!(fixed.iter().collect::<rustc_hash::FxHashSet<_>>().len(), fixed.len());
        assert!(fixed.iter().all(|name| crate::builtins::fixed_artifact_name(name)));
        assert!(SPELLINGS.iter().all(|s| crate::builtins::fixed_artifact_name(s) == fixed.contains(s)));
        let protected: rustc_hash::FxHashSet<&str> = SPELLINGS.iter().copied().chain(fixed).collect();
        assert_eq!(protected.len(), 50);
        let mut env = Environment::new();
        for &text in &protected {
            assert!(text.len() <= 18, "tracked display length bound exceeded by {text}");
            assert!(is_tracked_display(text), "{text}");
            let n = env.name(text);
            assert!(is_protected(&env, n), "{text}");
            let recursor = text.rsplit_once('.').filter(|(_, last)| *last == "rec" || last.strip_prefix("rec_").is_some_and(|k| k.parse::<u32>().is_ok()));
            if let Some((parent, _)) = recursor {
                assert!(protected.contains(parent), "{text}");
            }
        }
        for text in ["Nat.foo", "leapX", "Bool.rec.x"] {
            let n = env.name(text);
            assert!(!is_protected(&env, n), "{text}");
        }
    }
}
