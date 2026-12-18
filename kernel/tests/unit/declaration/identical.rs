#[test]
fn fingerprint_little_endian_words() {
    assert_eq!(
        absorb_bytes(SEED, "leap ℕ proof".as_bytes()),
        0x63e5_70ac_b2a1_7c83_4f0e_bd97_6eb7_7eb9,
    );
    assert_eq!(
        absorb_nat(SEED, &BigUint::new(vec![])),
        0x16c6_1bb2_27cc_4aa4_3099_9a92_e265_2748,
    );
    assert_eq!(
        absorb_nat(SEED, &BigUint::new(vec![0x89ab_cdef, 0x0123_4567])),
        0xf4b1_0b4b_f04d_0b55_19e7_3443_fd80_401f,
    );
    assert_eq!(
        absorb_nat(SEED, &BigUint::new(vec![0x89ab_cdef, 0x0123_4567, 0xfedc_ba98])),
        0x6026_ab6f_9c32_9fe8_0a4d_5aab_ea82_33cb,
    );
}
