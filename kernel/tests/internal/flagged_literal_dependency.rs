//! Literal support cannot come from flagged constructors: reserved names must be safe.
use crate::parse::Input;
use std::num::NonZeroUsize;

#[test]
fn literal_support_from_flagged_constructors_is_rejected() {
    let source = crate::fixtures::text!("verification/counterexamples/flagged-literal-dependency").as_bytes();
    let error = Input::new(NonZeroUsize::MIN).read(&source[..], None).unwrap_err();
    assert!(error.to_string().contains("reserved declaration kind mismatch: Nat"), "{error}");
}
