impl Input {
    /// Enter the named dependencies' modules once, before any other: each entry imports modules entered
    /// before it. Base declarations stay visible everywhere unless [`Input::base_owner`] gives them a module.
    pub(crate) fn base_modules(&mut self, modules: &[(String, Vec<u32>)]) -> Result<()> {
        self.transaction_ready()?;
        if self.views.closures.len() != 0 {
            return Err("base modules must be entered first".into());
        }
        let mut i = 0;
        while i < modules.len() {
            let (name, imports) = &modules[i];
            if let Err(error) = self.views.add_module(i as u32, name, imports) {
                while i > 0 {
                    i -= 1;
                    self.views.remove_last_module(i as u32);
                }
                return Err(error);
            }
            i += 1;
        }
        self.views.base = modules.len();
        self.forget_fingerprints();
        Ok(())
    }

    /// The base declaration `n` belongs to base module `module`: only modules importing it see `n`. Give it before
    /// declaring a copy of `n`; giving it again does nothing.
    pub(crate) fn base_owner(&mut self, n: Name, module: u32) -> Result<()> {
        self.transaction_ready()?;
        let o = match self.views.modules.get(&module) {
            Some(&o) if (o as usize) < self.views.base => o,
            _ => return Err(format!("module {module} is not a base module").into()),
        };
        match self.views.owners.owner(n) {
            Some(owner) if owner == o => Ok(()),
            None if self.env.decls().contains_key(&n) => {
                self.views.owners.insert(n, (o, crate::storage::packed::NO_DECLARATION_ROW));
                self.clear_dependencies();
                self.refresh_context(true);
                Ok(())
            }
            _ => Err(format!("'{}' is not an unowned base declaration", self.env.names()[n as usize]).into()),
        }
    }

    /// Enter module `module` (the caller's index, entered once), whose direct imports `imports` are base modules or
    /// modules entered and committed before. It requires an active checkpoint; the view lasts until that checkpoint
    /// closes, whose commit keeps the module importable and whose rollback forgets it. Two visible copies of a name,
    /// neither subsuming the other, are an import clash.
    pub(crate) fn enter_module(&mut self, module: u32, name: &str, imports: &[u32]) -> Result<()> {
        self.transaction_ready()?;
        if self.root {
            return Err("an import root's input enters its view with enter_root_view".into());
        }
        self.enter_module_view(module, name, imports, &[], true, &[])
    }

    /// The installed copies of each display name that has them, by display name, and the display names in the order
    /// they got their first copy: what tests compare across a load.
    pub(crate) fn copies(&self) -> (Vec<(Name, Vec<Name>)>, Vec<Name>) {
        let mut copies: Vec<(Name, Vec<Name>)> = self.views.copies.iter().map(|(&d, c)| (d, c.clone())).collect();
        copies.sort();
        (copies, self.views.repeated.iter().copied().collect())
    }
}

use crate::expr_ast::Node;

#[path = "views_tests.rs"]
mod tests;
