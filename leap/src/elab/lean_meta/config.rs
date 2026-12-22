//! Lean's key for the `Meta.Config` flags relevant to definitional equality and weak-head reduction.
#![forbid(unsafe_code)]
use super::*;
use lean_rt::views::MetaConfig;

pub(super) fn key_in(c: Ref<MetaConfig>) -> u64 {
    // Config's twenty-one fields, in declaration order.
    const SHIFTS: [u8; 21] = [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 17, 16, 12, 13, 19, 14, 15, 22, 21, 23, 24];
    let values = [
        u64::from(c.fo_approx()),
        u64::from(c.ctx_approx()),
        u64::from(c.quasi_pattern_approx()),
        u64::from(c.const_approx()),
        u64::from(c.is_def_eq_stuck_ex()),
        u64::from(c.unification_hints()),
        u64::from(c.proof_irrelevance()),
        u64::from(c.assign_synthetic_opaque()),
        u64::from(c.offset_cnstrs()),
        u64::from(c.transparency()),
        u64::from(c.eta_struct()),
        u64::from(c.univ_approx()),
        u64::from(c.iota()),
        u64::from(c.beta()),
        u64::from(c.proj()),
        u64::from(c.zeta()),
        u64::from(c.zeta_delta()),
        u64::from(c.zeta_unused()),
        u64::from(c.zeta_have()),
        u64::from(c.can_unfold_predicate_config() != 0),
        u64::from(c.string_lit_to_ctor()),
    ];
    values.into_iter().zip(SHIFTS).fold(0, |key, (value, shift)| key | value << shift)
}

lean_rt::prim! {
    /// `Config.toKey (c : @&)`.
    fn key[C: Core](rt: MetaHost<C>) for lean_rt::overrides::BasicConfigToKey => (c) -> u64 {
        Ok(key_in(c))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(key::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn configuration_keys_match_lean_for_all_modes_and_flag_bits() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            set_imports(&["Lean".into()]);
            let mut layer = Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let to_key = fun(rt, "_private.Lean.Meta.Basic.0.Lean.Meta.Config.toKey");
            let to_key = rt.typed_fn::<(Ref<MetaConfig>,), u64>(to_key);
            for transparency in 0u8..6 {
                for eta in 0u8..3 {
                    for proj in 0u8..4 {
                        for pattern in 0..=21 {
                            let mut config = Obj::ctor::<0>(0, [], 21);
                            for i in 0..21 {
                                config.set_scalar_field(0, i, u8::from(pattern == 21 || i == pattern));
                            }
                            config.set_scalar_field(0, 9, transparency);
                            config.set_scalar_field(0, 10, eta);
                            config.set_scalar_field(0, 14, proj);
                            let config = config.borrow().downcast::<MetaConfig>().unwrap();
                            let expected = rt.call_fn_ir(to_key, (config,)).unwrap();
                            assert_eq!(key_in(config), expected);
                        }
                    }
                }
            }
        }).unwrap().join().unwrap();
    }
}
