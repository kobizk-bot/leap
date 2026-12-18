thread_local! {
    /// Whether declaration and replay apply the quotient-member rule: off only for tests that build an input breaking
    /// it.
    pub(crate) static MEMBER_RULE: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

fn member_rule() -> bool {
    MEMBER_RULE.with(std::cell::Cell::get)
}
