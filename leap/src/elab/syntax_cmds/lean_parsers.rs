//! The elaborator as the parser's host ([`Host`]): the parser reads the elaborator's names, expressions, constants
//! and namespace scope through its one borrow of the elaborator, and the parsers written in Lean (Mathlib's
//! superscripts and subscripts, ...) run on the elaborator's meta layer with that borrow: a parser's function runs
//! from IR, and the parsers of ours it takes as arguments are native parsers its code calls back, in the elaborator
//! the calling primitive lends.
use crate::elab::Elab;
use crate::elab::lean_meta::parser::{self as lp, NativeParsers};
use crate::env::Env;
use crate::expr::Exprs;
use crate::meta::Meta;
use crate::name::{Name, Names};
use crate::parse::engine::{Ctx, Graph, LeanParser, PInfo, Pid, St};
use crate::parse::eval::NsScope;
use crate::parse::parsers::Host;

impl NsScope for Elab<Meta> {
    fn current(&self) -> Name {
        self.ns_scope().current()
    }
    fn opened(&self) -> Vec<Name> {
        self.ns_scope().opened()
    }
    fn is_namespace(&self, n: Name) -> bool {
        self.ns_scope().is_namespace(n)
    }
}

/// The native parsers Lean code calls back, run by the parser's callback in the elaborator the primitive lends.
struct Native<'a>(&'a mut dyn FnMut(&mut dyn Host, Pid, &str, &Ctx, &mut St));

impl NativeParsers<Meta> for Native<'_> {
    fn run(&mut self, e: &mut Elab<Meta>, id: u32, input: &str, _file: &str, ctx: &Ctx, st: &mut St) {
        (self.0)(e, id, input, ctx, st)
    }
}

impl Host for Elab<Meta> {
    fn names(&self) -> &Names {
        &self.m.st.names
    }
    fn names_mut(&mut self) -> &mut Names {
        &mut self.m.st.names
    }
    fn ex(&self) -> &Exprs {
        &self.m.st.ex
    }
    fn env(&self) -> &Env {
        &self.m.env
    }
    fn env_get(&self, n: Name) -> Option<&crate::env::Const> {
        self.m.env.get(&self.m.st, n)
    }
    /// The elaborator's `resolveGlobalName` (aliases, `protected` names, `open`s), with the private names of the
    /// module and its effective `import all` modules whatever the exporting state.
    fn resolve_global(&mut self, id: Name, opened: &[Name]) -> Vec<(Name, Vec<Name>)> {
        let mut private_modules = vec![self.module];
        if self.module_file {
            private_modules.extend(self.m.import_all_modules.iter().copied());
        }
        let opens = if opened.is_empty() {
            self.command.scope.opens.clone()
        } else {
            let mut opens = (*self.command.scope.opens).clone();
            opens.extend(opened.iter().map(|&ns| crate::elab::OpenDecl::Simple(ns, Vec::new())));
            std::sync::Arc::new(opens)
        };
        let ns = self.command.scope.ns;
        let mut g = crate::elab::resolve::EnvNames { names: &mut self.m.st.names, env: &self.m.env, info: Some(&self.m.info), private_modules, opens };
        crate::elab::resolve::resolve_global_name(&mut g, ns, id)
    }
    fn runs_lean(&self) -> bool {
        true
    }
    fn lean_eval(&mut self, parser: LeanParser, args: &[Pid], graph: &mut Graph) -> Result<(u32, PInfo), String> {
        let objs = args.iter().map(|&p| {
            let info = matches!(parser, LeanParser::Alias(_)).then(|| graph.info(p));
            lp::native_parser(self, p, info.as_deref())
        }).collect::<Result<Vec<_>, _>>()?;
        lp::eval_parser(self, parser, &objs)
    }
    fn lean_run(&mut self, h: u32, input: &str, c: &Ctx, s: &mut St, native: &mut dyn FnMut(&mut dyn Host, Pid, &str, &Ctx, &mut St)) -> Result<(), String> {
        lp::run_parser_fn(self, h, input, "", c, s, &mut Native(native))
    }
}
