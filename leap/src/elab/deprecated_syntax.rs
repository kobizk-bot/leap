//! `checkDeprecatedSyntax` (`Lean.Elab.DeprecatedSyntax`): the `linter.deprecated.syntax` warning for a syntax kind
//! `deprecated_syntax` deprecates, at the syntax when the user wrote it (with the hint its replacement makes), else at
//! the macro that produced it.
use super::Elab;
use crate::core::Core;
use crate::meta::R;
use crate::syntax::Syntax;

impl<C: Core> Elab<C> {
    /// `checkDeprecatedSyntax stx macroStack` under the current macro stack: Lean's, for a kind `deprecated_syntax`
    /// deprecates.
    pub(super) fn check_deprecated_syntax(&mut self, stx: &Syntax) -> R<()> {
        if self.deprecated_syntax_of(stx.kind())?.is_none() {
            return Ok(());
        }
        self.lean_check_deprecated_syntax(stx)
    }

    /// `expandMacroReportingDeprecated?`: the macro expansion of `stx`, reporting `stx` when its kind is deprecated.
    pub(super) fn expand_macro_reporting_deprecated(&mut self, stx: &Syntax) -> Option<R<Syntax>> {
        let r = self.lean_meta_expand_macro(stx)?;
        Some(self.check_deprecated_syntax(stx).and(r))
    }

    /// `withDeprecationContextForSyntax stx`: `f` reporting only what the user wrote when `stx`'s kind is deprecated.
    pub(super) fn with_deprecation_context_for_syntax<T>(&mut self, stx: &Syntax, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        let deprecated = self.deprecated_syntax_of(stx.kind())?.is_some();
        self.with_deprecated_syntax_context(deprecated, f)
    }
}
