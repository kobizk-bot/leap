//! A project's modules for a file build: its dependencies, the modules of its dependency set, and its own modules, and
//! the build order (the dependency set's order, then the project's modules in an import order). The own modules are
//! those of the stock export whose source file is in the project's checkout, in the export's order, or a Lake plan's.
use std::path::{Path, PathBuf};

#[derive(Clone)]
pub struct Layout {
    /// The modules in build order.
    pub names: Vec<String>,
    /// Each module's imports, as build-order indices with `imports.txt`'s flags (`p` public, `a` import all, `m` meta).
    pub imports: Vec<Vec<(usize, &'static str)>>,
    /// Each project module's index in the stock export (the dependencies and a plan's modules have none: `usize::MAX`).
    pub stock: Vec<usize>,
    /// Each module's source file: a project module's, and in a plan's layout a dependency's the plan lists (the others
    /// have none: empty).
    pub files: Vec<PathBuf>,
    /// Whether each project module is a module of the module system (`module` in its header; the dependencies: false).
    pub module: Vec<bool>,
    /// The number of dependencies, which come first; the project's own modules follow.
    pub deps: usize,
    /// End index (`>= deps`) of non-root dependency modules placed right after `0..deps` in canonical order
    /// (matching [`crate::cli`]`::Workspace::dependency_set`), so a completed dependency build's kernel image
    /// has the exact module indices the project build's dependency set will use.
    pub dep_end: usize,
    /// The project's modules that cannot be built, each with why: it imports a module that is neither a project module
    /// before it nor in the dependency set, or one of these. They are not in the layout; a build that selects one fails.
    pub unbuildable: rustc_hash::FxHashMap<String, String>,
    /// Whether each module, by build-order index, is one of a probe's modules without source ([`Layout::probe`]).
    pub sourceless: Vec<bool>,
    /// Each module's `.olean` of stock's build that is up to date for it (its plan row's `olean`), which the build
    /// converts into its artifact when the user's cache has none.
    pub oleans: Vec<Option<PathBuf>>,
}

impl Layout {
    /// The layout of a build of the project checked out at `project` over the dependency set `deps`: the set's modules
    /// in its order, then the project's own modules (those of the stock export `export` whose source is in the
    /// checkout and that the set does not have) in the export's order, which is an import order. A project module imports
    /// project modules and the set's modules; one that imports anything else is unbuildable.
    pub fn new(deps: &super::deps::DependencySet, export: &Path, project: &Path) -> Layout {
        Layout::place(deps, export, project, false)
    }

    /// The layout of a probe of one module (a tactic dump), whose checkout holds that module's source alone, over the
    /// dependency set `deps` without that module: the export's other modules outside the set (the stock command prefix
    /// the probe imports, the project's modules it imports) are project modules without source, which stock's stand in
    /// for.
    pub fn probe(deps: &super::deps::DependencySet, export: &Path, project: &Path) -> Layout {
        Layout::place(deps, export, project, true)
    }

    /// Shared builder for [`Layout::new`] and [`Layout::probe`]; expects `imports.txt` flags in canonical `pam` order.
    fn place(deps: &super::deps::DependencySet, export: &Path, project: &Path, probe: bool) -> Layout {
        let read = |f: &str| std::fs::read_to_string(export.join(f)).unwrap_or_else(|e| panic!("{f}: {e}"));
        let stock_names: Vec<String> = read("modules.txt").lines().map(String::from).collect();
        let stock_imports: Vec<Vec<(usize, &'static str)>> = (read("imports.txt").lines())
            .map(|l| {
                (l.split_whitespace())
                    .map(|t| {
                        let k = t.trim_end_matches(['p', 'a', 'm']);
                        let f = &t[k.len()..];
                        let flags = super::deps::import_flags_str(f.contains('p'), f.contains('a'), f.contains('m'));
                        assert_eq!(flags, f, "unexpected import flags in imports.txt: {f:?}");
                        (k.parse().expect("imports.txt"), flags)
                    })
                    .collect()
            })
            .collect();
        #[derive(serde::Deserialize)]
        struct VisibilityHeader { module: bool }
        let visibility = read("visibility.jsonl");
        let visibility: Vec<&str> = visibility.lines().collect();
        let mut names: Vec<String> = deps.names().map(String::from).collect();
        let mut imports = deps.imports();
        let mut stock = vec![usize::MAX; names.len()];
        let mut files = vec![PathBuf::new(); names.len()];
        let mut module = vec![false; names.len()];
        let mut index: rustc_hash::FxHashMap<&str, usize> = deps.names().enumerate().map(|(k, n)| (n, k)).collect();
        let mut unbuildable = rustc_hash::FxHashMap::default();
        let mut sourceless = vec![false; names.len()];
        for (i, name) in stock_names.iter().enumerate() {
            let has_source = source(project, name).is_file();
            if !(has_source || probe) || index.contains_key(name.as_str()) { continue; }
            let k = names.len();
            let own: Result<Vec<_>, String> = stock_imports[i].iter().map(|&(j, f)| {
                let imported = &stock_names[j];
                match (index.get(imported.as_str()), unbuildable.get(imported)) {
                    (Some(&j), _) => Ok((j, f)),
                    (None, Some(why)) => Err(format!("{name} imports {imported}, which cannot be built: {why}")),
                    (None, None) => Err(format!("{name} imports {imported}, which is neither a project module before it nor in its dependency set")),
                }
            }).collect();
            let own = match own {
                Ok(own) => own,
                Err(why) => { unbuildable.insert(name.clone(), why); continue; }
            };
            index.insert(name.as_str(), k);
            names.push(name.clone());
            imports.push(own);
            stock.push(i);
            // Synthetic stock-export checkouts (package graphs and test shards) map module names to real package files
            // with symlinks, so canonicalize here; Lake plans (`Layout::plan`) keep Lake's lexical `mod.leanFile`.
            let src = source(project, name);
            files.push(src.canonicalize().unwrap_or(src));
            let header: VisibilityHeader = serde_json::from_str(visibility[i]).expect("module flag in visibility.jsonl");
            module.push(header.module);
            sourceless.push(!has_source);
        }
        let oleans = vec![None; names.len()];
        let deps_len = deps.modules.len();
        Layout { deps: deps_len, dep_end: deps_len, names, imports, stock, files, module, unbuildable, sourceless, oleans }
    }

    /// The layout of a build of the Lake plan `plan` over the dependency set `deps`: the set's modules in its order, then
    /// the plan's modules the set does not have in its order, an import order. A plan module imports plan modules before
    /// it and the set's modules; one that imports anything else is unbuildable.
    pub fn plan(deps: &super::deps::DependencySet, plan: &super::plan::Plan) -> Layout {
        let mut names: Vec<String> = deps.names().map(String::from).collect();
        let mut imports = deps.imports();
        let n = names.len();
        let (mut stock, mut files, mut module, mut sourceless) = (vec![usize::MAX; n], vec![PathBuf::new(); n], vec![false; n], vec![false; n]);
        let mut oleans = vec![None; n];
        let mut index: rustc_hash::FxHashMap<&str, usize> = deps.names().enumerate().map(|(k, n)| (n, k)).collect();
        let mut unbuildable = rustc_hash::FxHashMap::default();
        // Trimmed workspace run plans omit modules already in `deps`, leaving their `files[k]` empty;
        // trimming is disabled whenever stock `.olean` conversions need set-module source paths.
        for m in &plan.modules {
            if let Some(&k) = index.get(m.name.as_str()) {
                files[k] = m.file.clone();
            }
        }
        // Place non-root dependency modules first in canonical order (matching `Workspace::dependency_set`) when none
        // imports a root module, so the dependency build's kernel image has the exact module indices of the dependency set.
        let remaining: Vec<&super::plan::Module> = plan.modules.iter().filter(|m| !index.contains_key(m.name.as_str())).collect();
        let (canonical_deps, dep_mods_len, ordered): (bool, usize, Vec<&super::plan::Module>) =
            if remaining.iter().any(|m| m.package != plan.root) {
                let dep_set_names: rustc_hash::FxHashSet<&str> = plan.dependencies().iter().map(|m| m.name.as_str()).collect();
                let dep_mods: Vec<&super::plan::Module> =
                    remaining.iter().copied().filter(|m| dep_set_names.contains(m.name.as_str())).collect();
                let root_mods: Vec<&super::plan::Module> =
                    remaining.iter().copied().filter(|m| !dep_set_names.contains(m.name.as_str())).collect();
                let root_names: rustc_hash::FxHashSet<&str> = root_mods.iter().map(|m| m.name.as_str()).collect();
                let canonical_deps = !dep_mods.is_empty()
                    && dep_mods.iter().all(|m| m.imports.iter().all(|i| !root_names.contains(i.module.as_str())));
                if canonical_deps {
                    let dep_mods_len = dep_mods.len();
                    let dep_index: rustc_hash::FxHashMap<&str, usize> =
                        dep_mods.iter().enumerate().map(|(k, m)| (m.name.as_str(), k)).collect();
                    let order = crate::artifact::canonical_order(
                        &(0..dep_mods_len).collect::<Vec<_>>(),
                        &|k| dep_mods[k].imports.iter().filter_map(|i| dep_index.get(i.module.as_str()).copied()).collect(),
                        &|k| dep_mods[k].name.clone(),
                    );
                    (true, dep_mods_len, order.into_iter().map(|k| dep_mods[k]).chain(root_mods).collect())
                } else {
                    (false, 0, remaining)
                }
            } else {
                (false, 0, remaining)
            };
        let mut dep_end = deps.modules.len();
        let mut dep_all_buildable = canonical_deps;
        for (pos, m) in ordered.into_iter().enumerate() {
            let own: Result<Vec<_>, String> = m.imports.iter().map(|i| match (index.get(i.module.as_str()), unbuildable.get(&i.module)) {
                (Some(&j), _) => Ok((j, i.flags())),
                (None, Some(why)) => Err(format!("{} imports {}, which cannot be built: {why}", m.name, i.module)),
                (None, None) => Err(format!("{} imports {}, which is neither a module of the workspace nor of the toolchain", m.name, i.module)),
            }).collect();
            match own {
                Ok(own) => {
                    index.insert(m.name.as_str(), names.len());
                    names.push(m.name.clone());
                    imports.push(own);
                    stock.push(usize::MAX);
                    files.push(m.file.clone());
                    module.push(m.module);
                    sourceless.push(false);
                    oleans.push(m.olean.clone());
                    if dep_all_buildable && pos < dep_mods_len {
                        dep_end = names.len();
                    }
                }
                Err(why) => {
                    if pos < dep_mods_len { dep_all_buildable = false; }
                    unbuildable.insert(m.name.clone(), why);
                }
            }
        }
        if !dep_all_buildable { dep_end = deps.modules.len(); }
        Layout { deps: deps.modules.len(), dep_end, names, imports, stock, files, module, unbuildable, sourceless, oleans }
    }

    /// Stock's visibility rows of the project's modules (the stock export's `visibility.jsonl`), by stock index, to
    /// compare built modules and install stand-ins.
    pub fn project_visibility(&self, export: &Path) -> rustc_hash::FxHashMap<usize, String> {
        let visibility = std::fs::read_to_string(export.join("visibility.jsonl")).expect("visibility.jsonl");
        let rows: Vec<_> = visibility.lines().collect();
        self.stock[self.deps..].iter().map(|&stock| (stock, rows[stock].to_owned())).collect()
    }

    /// Which modules, by build-order index, a build of the project modules `only` takes: those and the project
    /// modules they import, directly or not; all project modules when `only` is empty. Selecting an unbuildable module
    /// fails the build.
    pub fn closure(&self, only: &[String]) -> Vec<bool> {
        if only.is_empty() && let Some(why) = self.unbuildable.values().min() {
            panic!("{why}");
        }
        let mut take: Vec<bool> = (0..self.names.len()).map(|k| k >= self.deps && only.is_empty()).collect();
        let mut todo: Vec<usize> = (only.iter())
            .map(|m| (self.deps..self.names.len()).find(|&k| self.names[k] == *m).unwrap_or_else(|| match self.unbuildable.get(m) {
                Some(why) => panic!("{why}"),
                None => panic!("{m} is not a module of the project"),
            }))
            .collect();
        while let Some(k) = todo.pop() {
            if !take[k] {
                take[k] = true;
                todo.extend(self.imports[k].iter().map(|&(j, _)| j).filter(|&j| j >= self.deps));
            }
        }
        take
    }

    /// Align workspace module indices (`self.deps..`) to match a cached workspace-prefix kernel image whose
    /// workspace entries occupy indices `(idx, name)` with `idx >= self.deps` (sparse indices allowed).
    ///
    /// Selected modules present in `ws_entries` are placed at their exact image indices; image entries absent from
    /// this build (or unselected) and any index gaps occupy unselected placeholder slots so kernel indices stay
    /// identical without installing or touching them in the elaborator; remaining modules are appended in their
    /// existing order. Returns the `old_k -> new_k` map on success, or `None` (leaving `self` and `selected`
    /// unchanged) if the mapping would violate uniqueness or topological import order.
    pub fn align_to_ws_kernel(
        &mut self,
        ws_entries: &[(u32, String)],
        selected: &mut Vec<bool>,
    ) -> Option<Vec<Option<usize>>> {
        if self.dep_end != self.deps || ws_entries.is_empty() || selected.len() != self.names.len() {
            return None;
        }
        let dep_names: rustc_hash::FxHashSet<&str> = self.names[..self.deps].iter().map(String::as_str).collect();
        let mut seen_ws = rustc_hash::FxHashSet::with_capacity_and_hasher(ws_entries.len(), Default::default());
        let mut max_idx = self.deps;
        for (idx, w) in ws_entries {
            let idx = *idx as usize;
            if idx < self.deps || dep_names.contains(w.as_str()) || !seen_ws.insert(w.as_str()) {
                return None;
            }
            max_idx = max_idx.max(idx);
        }
        let ws_span = max_idx - self.deps + 1;
        let mut slot_names: Vec<Option<&str>> = vec![None; ws_span];
        for (idx, w) in ws_entries {
            let off = *idx as usize - self.deps;
            if slot_names[off].replace(w.as_str()).is_some() {
                return None;
            }
        }
        let old_n = self.names.len();
        let mut old_by_name: rustc_hash::FxHashMap<&str, usize> =
            rustc_hash::FxHashMap::with_capacity_and_hasher(old_n - self.deps, Default::default());
        for k in self.deps..old_n {
            old_by_name.insert(self.names[k].as_str(), k);
        }
        let mut old_to_new: Vec<Option<usize>> = vec![None; old_n];
        for k in 0..self.deps {
            old_to_new[k] = Some(k);
        }
        let mut placed_old = vec![false; old_n];
        let mut names = self.names[..self.deps].to_vec();
        let mut imports = self.imports[..self.deps].to_vec();
        let mut stock = self.stock[..self.deps].to_vec();
        let mut files = self.files[..self.deps].to_vec();
        let mut module = self.module[..self.deps].to_vec();
        let mut sourceless = self.sourceless[..self.deps].to_vec();
        let mut oleans = self.oleans[..self.deps].to_vec();
        let mut new_selected = selected[..self.deps].to_vec();

        for slot in slot_names {
            let new_k = names.len();
            if let Some(w) = slot {
                if let Some(&old_k) = old_by_name.get(w) {
                    placed_old[old_k] = true;
                    if selected[old_k] {
                        old_to_new[old_k] = Some(new_k);
                        names.push(self.names[old_k].clone());
                        imports.push(Vec::new());
                        stock.push(self.stock[old_k]);
                        files.push(self.files[old_k].clone());
                        module.push(self.module[old_k]);
                        sourceless.push(self.sourceless[old_k]);
                        oleans.push(self.oleans[old_k].clone());
                        new_selected.push(true);
                        continue;
                    }
                }
                names.push(w.to_owned());
            } else {
                names.push(format!("__leap_ws_gap_{new_k}"));
            }
            imports.push(Vec::new());
            stock.push(usize::MAX);
            files.push(PathBuf::new());
            module.push(false);
            sourceless.push(true);
            oleans.push(None);
            new_selected.push(false);
        }
        for old_k in self.deps..old_n {
            if placed_old[old_k] {
                continue;
            }
            let new_k = names.len();
            old_to_new[old_k] = Some(new_k);
            names.push(self.names[old_k].clone());
            imports.push(Vec::new());
            stock.push(self.stock[old_k]);
            files.push(self.files[old_k].clone());
            module.push(self.module[old_k]);
            sourceless.push(self.sourceless[old_k]);
            oleans.push(self.oleans[old_k].clone());
            new_selected.push(selected[old_k]);
        }
        for old_k in self.deps..old_n {
            let Some(new_k) = old_to_new[old_k] else { continue };
            if !new_selected[new_k] {
                continue;
            }
            let mut remapped = Vec::with_capacity(self.imports[old_k].len());
            for &(j, flags) in &self.imports[old_k] {
                let nj = old_to_new[j]?;
                if nj >= new_k {
                    return None;
                }
                remapped.push((nj, flags));
            }
            imports[new_k] = remapped;
        }
        self.names = names;
        self.imports = imports;
        self.stock = stock;
        self.files = files;
        self.module = module;
        self.sourceless = sourceless;
        self.oleans = oleans;
        *selected = new_selected;
        Some(old_to_new)
    }

    /// The dependency modules the selected build imports directly, in build order.
    pub fn roots(&self, order: &[usize]) -> Vec<&str> {
        let mut is_root = vec![false; self.deps];
        for &k in order {
            for &(j, _) in &self.imports[k] {
                if j < self.deps {
                    is_root[j] = true;
                }
            }
        }
        (0..self.deps).filter(|&j| is_root[j]).map(|j| self.names[j].as_str()).collect()
    }

    /// Every module in `0..self.names.len()` reachable from `order` (including `order` itself and its
    /// transitive imports across both workspace modules and dependency sets).
    pub fn reachable(&self, order: &[usize]) -> Vec<bool> {
        let mut seen = vec![false; self.names.len()];
        let mut stack = Vec::with_capacity(order.len());
        for &k in order {
            if k < seen.len() && !seen[k] {
                seen[k] = true;
                stack.push(k);
            }
        }
        while let Some(k) = stack.pop() {
            for &(j, _) in &self.imports[k] {
                if j < seen.len() && !seen[j] {
                    seen[j] = true;
                    stack.push(j);
                }
            }
        }
        seen
    }

    /// Dependency roots for the meta layer, canonicalizing the external dependency layer
    /// (`toolchain_len..dep_layer_end`) to its own leaf modules whenever `order` reaches that layer.
    /// Every target build over the same external dependency set (or a workspace-prefix set layered
    /// over it) then traverses the same external module prefix in the same order and shares one
    /// `startup/` index and IR function directory cache.
    pub fn canonical_roots(
        &self,
        order: &[usize],
        toolchain_len: usize,
        dep_layer_end: usize,
    ) -> Vec<&str> {
        let dep_layer_end = dep_layer_end.min(self.deps);
        if dep_layer_end <= toolchain_len {
            return self.roots(order);
        }
        let mut is_root = vec![false; self.deps];
        let mut reaches_ext = false;
        let mut seen_ws = Vec::new();
        let mut stack = Vec::new();
        for &k in order {
            for &(j, _) in &self.imports[k] {
                if j < self.deps {
                    is_root[j] = true;
                    if j >= toolchain_len && !reaches_ext {
                        if j < dep_layer_end {
                            reaches_ext = true;
                        } else {
                            if seen_ws.is_empty() {
                                seen_ws.resize(self.deps - dep_layer_end, false);
                            }
                            let ws_i = j - dep_layer_end;
                            if !seen_ws[ws_i] {
                                seen_ws[ws_i] = true;
                                stack.push(j);
                            }
                        }
                    }
                }
            }
        }
        while !reaches_ext && let Some(k) = stack.pop() {
            for &(j, _) in &self.imports[k] {
                if j >= toolchain_len && j < self.deps {
                    if j < dep_layer_end {
                        reaches_ext = true;
                        break;
                    }
                    let ws_i = j - dep_layer_end;
                    if !seen_ws[ws_i] {
                        seen_ws[ws_i] = true;
                        stack.push(j);
                    }
                }
            }
        }
        if !reaches_ext {
            return (0..self.deps).filter(|&j| is_root[j]).map(|j| self.names[j].as_str()).collect();
        }
        let ext_len = dep_layer_end - toolchain_len;
        let mut imported_in_ext = vec![false; ext_len];
        for k in toolchain_len..dep_layer_end {
            for &(j, _) in &self.imports[k] {
                if j >= toolchain_len && j < dep_layer_end {
                    imported_in_ext[j - toolchain_len] = true;
                }
            }
        }
        let mut roots = Vec::new();
        // External dependency layer leaves first so `load_images` produces the exact same ordered
        // prefix for `0..dep_layer_end` across all targets and workspace-prefix sets.
        for j in toolchain_len..dep_layer_end {
            if !imported_in_ext[j - toolchain_len] {
                roots.push(self.names[j].as_str());
            }
        }
        // Directly imported toolchain modules (e.g. `Lake`) and workspace-prefix layer roots
        // (`dep_layer_end..self.deps`) follow after the canonical external prefix so `startup/`
        // prefix reuse hits the full external layer.
        for j in 0..toolchain_len {
            if is_root[j] {
                roots.push(self.names[j].as_str());
            }
        }
        for j in dep_layer_end..self.deps {
            if is_root[j] {
                roots.push(self.names[j].as_str());
            }
        }
        roots
    }
}

/// The source file of module `m` in the checkout at `project`.
pub fn source(project: &Path, m: &str) -> PathBuf {
    project.join(m.replace('.', "/") + ".lean")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_layout(deps: usize, ws: &[(&str, &[usize])]) -> Layout {
        let mut names: Vec<String> = (0..deps).map(|i| format!("Dep{i}")).collect();
        let mut imports: Vec<Vec<(usize, &'static str)>> = vec![Vec::new(); deps];
        for (name, imps) in ws {
            names.push((*name).to_string());
            imports.push(imps.iter().map(|&j| (j, "")).collect());
        }
        let n = names.len();
        Layout {
            deps,
            dep_end: deps,
            names,
            imports,
            stock: vec![usize::MAX; n],
            files: (0..n).map(|i| PathBuf::from(format!("m{i}.lean"))).collect(),
            module: vec![false; n],
            unbuildable: Default::default(),
            sourceless: vec![false; n],
            oleans: vec![None; n],
        }
    }

    #[test]
    fn align_to_ws_kernel_reuses_superset_and_leaves_extras_unselected() {
        // Cached image had [Extra, A, B] at indices [2, 3, 4].
        // Sibling build has [A, B, Target] at indices [2, 3, 4].
        let mut layout = test_layout(2, &[("A", &[0]), ("B", &[2]), ("Target", &[3])]);
        let mut selected = layout.closure(&["Target".into()]);
        let ws_entries: Vec<(u32, String)> = [(2, "Extra"), (3, "A"), (4, "B")]
            .into_iter().map(|(i, s)| (i, String::from(s))).collect();
        let remap = layout.align_to_ws_kernel(&ws_entries, &mut selected).expect("superset alignment");
        assert_eq!(layout.names, vec!["Dep0", "Dep1", "Extra", "A", "B", "Target"]);
        assert_eq!(selected, vec![false, false, false, true, true, true]);
        assert_eq!(layout.imports[2], vec![]);
        assert_eq!(layout.imports[3], vec![(0, "")]);
        assert_eq!(layout.imports[4], vec![(3, "")]);
        assert_eq!(layout.imports[5], vec![(4, "")]);
        assert_eq!(remap, vec![Some(0), Some(1), Some(3), Some(4), Some(5)]);
    }

    #[test]
    fn align_to_ws_kernel_appends_delta_for_partial_prefix() {
        // Cached image had [A, B] at [2, 3]; build has [Extra, A, B, Delta, Target].
        let mut layout = test_layout(2, &[("Extra", &[0]), ("A", &[1]), ("B", &[3]), ("Delta", &[2, 4]), ("Target", &[5])]);
        let mut selected = layout.closure(&["Target".into()]);
        let ws_entries: Vec<(u32, String)> = [(2, "A"), (3, "B")]
            .into_iter().map(|(i, s)| (i, String::from(s))).collect();
        layout.align_to_ws_kernel(&ws_entries, &mut selected).expect("partial prefix alignment");
        assert_eq!(layout.names, vec!["Dep0", "Dep1", "A", "B", "Extra", "Delta", "Target"]);
        assert_eq!(selected, vec![false, false, true, true, true, true, true]);
        assert_eq!(layout.imports[5], vec![(4, ""), (3, "")]);
        assert_eq!(layout.imports[6], vec![(5, "")]);
    }

    #[test]
    fn align_to_ws_kernel_supports_sparse_indices_with_gaps() {
        // Cached targeted build had A at 2 and B at 4 (index 3 was an unselected gap).
        let mut layout = test_layout(2, &[("A", &[0]), ("B", &[2]), ("Target", &[3])]);
        let mut selected = layout.closure(&["Target".into()]);
        let ws_entries: Vec<(u32, String)> = [(2, "A"), (4, "B")]
            .into_iter().map(|(i, s)| (i, String::from(s))).collect();
        let remap = layout.align_to_ws_kernel(&ws_entries, &mut selected).expect("sparse alignment");
        assert_eq!(layout.names, vec!["Dep0", "Dep1", "A", "__leap_ws_gap_3", "B", "Target"]);
        assert_eq!(selected, vec![false, false, true, false, true, true]);
        assert_eq!(layout.imports[4], vec![(2, "")]);
        assert_eq!(layout.imports[5], vec![(4, "")]);
        assert_eq!(remap, vec![Some(0), Some(1), Some(2), Some(4), Some(5)]);
    }

    #[test]
    fn align_to_ws_kernel_rejects_topological_inversion_without_mutating() {
        // Image order [B, A] conflicts with B importing A.
        let mut layout = test_layout(1, &[("A", &[0]), ("B", &[1])]);
        let orig_names = layout.names.clone();
        let mut selected = layout.closure(&["B".into()]);
        let orig_selected = selected.clone();
        let ws_entries: Vec<(u32, String)> = [(1, "B"), (2, "A")]
            .into_iter().map(|(i, s)| (i, String::from(s))).collect();
        assert!(layout.align_to_ws_kernel(&ws_entries, &mut selected).is_none());
        assert_eq!(layout.names, orig_names);
        assert_eq!(selected, orig_selected);
    }

    #[test]
    fn canonical_roots_unifies_single_target_and_full_builds_over_external_layer() {
        // 0: Init, 1: Lake (toolchain_len = 2)
        // 2: ExtA -> [0], 3: ExtB -> [2], 4: ExtC -> [0] (dep_layer_end = 5)
        // 5: AppA -> [2], 6: AppB -> [4], 7: AppToolchainOnly -> [0, 1], 8: AppWithLake -> [1, 2]
        let mut layout = test_layout(5, &[
            ("AppA", &[2]),
            ("AppB", &[4]),
            ("AppToolchainOnly", &[0, 1]),
            ("AppWithLake", &[1, 2]),
        ]);
        layout.names[0] = "Init".into();
        layout.names[1] = "Lake".into();
        layout.names[2] = "ExtA".into();
        layout.names[3] = "ExtB".into();
        layout.names[4] = "ExtC".into();
        layout.imports[1] = vec![(0, "")];
        layout.imports[2] = vec![(0, "")];
        layout.imports[3] = vec![(2, "")];
        layout.imports[4] = vec![(0, "")];

        // Single targets importing different external modules share identical canonical roots.
        assert_eq!(layout.canonical_roots(&[5], 2, 5), vec!["ExtB", "ExtC"]);
        assert_eq!(layout.canonical_roots(&[6], 2, 5), vec!["ExtB", "ExtC"]);
        assert_eq!(layout.canonical_roots(&[5, 6], 2, 5), vec!["ExtB", "ExtC"]);
        // A pure-toolchain target does not pull in the external dependency layer.
        assert_eq!(layout.canonical_roots(&[7], 2, 5), vec!["Init", "Lake"]);
        // Extra toolchain imports follow the canonical external prefix so startup prefix reuse hits.
        assert_eq!(layout.canonical_roots(&[8], 2, 5), vec!["ExtB", "ExtC", "Lake"]);
    }

    #[test]
    fn canonical_roots_keeps_external_prefix_before_ws_set_layer() {
        // 0: Init (toolchain_len = 1)
        // 1: ExtA -> [0], 2: ExtB -> [1], 3: ExtC -> [0] (dep_layer_end = 4)
        // 4: WsPure -> [0], 5: WsMath -> [1] (ws-set layer 4..6)
        // 6: TargetPure -> [4], 7: TargetMath -> [5]
        let mut layout = test_layout(6, &[("TargetPure", &[4]), ("TargetMath", &[5])]);
        layout.names[0] = "Init".into();
        layout.names[1] = "ExtA".into();
        layout.names[2] = "ExtB".into();
        layout.names[3] = "ExtC".into();
        layout.names[4] = "WsPure".into();
        layout.names[5] = "WsMath".into();
        layout.imports[1] = vec![(0, "")];
        layout.imports[2] = vec![(1, "")];
        layout.imports[3] = vec![(0, "")];
        layout.imports[4] = vec![(0, "")];
        layout.imports[5] = vec![(1, "")];

        // Target reaching external deps through a ws-set module puts canonical external leaves first.
        assert_eq!(layout.canonical_roots(&[7], 1, 4), vec!["ExtB", "ExtC", "WsMath"]);
        // Target reaching only pure-toolchain ws-set modules does not pull in external deps.
        assert_eq!(layout.canonical_roots(&[6], 1, 4), vec!["WsPure"]);
        // A ws-set over a pure toolchain (`dep_layer_end == toolchain_len`) keeps direct roots.
        assert_eq!(layout.canonical_roots(&[7], 1, 1), vec!["WsMath"]);
        // Reachable closure of TargetPure excludes external deps and unrelated ws modules.
        assert_eq!(layout.reachable(&[6]), vec![true, false, false, false, true, false, true, false]);
    }

    #[test]
    fn import_flags_str_matches_char_builder() {
        for p in [false, true] {
            for a in [false, true] {
                for m in [false, true] {
                    let expected: String = [(p, 'p'), (a, 'a'), (m, 'm')]
                        .into_iter()
                        .filter(|(on, _)| *on)
                        .map(|(_, c)| c)
                        .collect();
                    assert_eq!(super::super::deps::import_flags_str(p, a, m), expected);
                }
            }
        }
    }
}
