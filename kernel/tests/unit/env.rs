impl Environment {
    /// The current label of the declarations: a write gives a fresh one.
    pub(crate) fn decls_label(&self) -> u64 {
        self.decls_ledger.label
    }

    /// An independent copy of this environment, a fresh owner with its own maps and name arenas under fresh labels,
    /// for tests that write to a copy while the original lives; it has its own checking tables.
    pub(crate) fn detached(&self) -> Self {
        let mut names = crate::arena::Arena::default();
        let mut name_keys = crate::arena::Arena::default();
        for i in 0..self.names.len() {
            names.push(self.names[i].clone());
            name_keys.push(self.name_keys[i].clone());
        }
        assert!(names.freeze() && name_keys.freeze());
        let mut copy = Self {
            decls: Arc::new((*self.decls).clone()),
            names,
            name_map: Arc::new((*self.name_map).clone()),
            name_keys,
            name_intern: self.name_intern.clone(),
            ..Self::default()
        };
        copy.checking_cache = Some(copy.checking_tables());
        copy
    }

    pub(crate) fn same_name(&self, n: Name, other: &Self, m: Name) -> bool {
        match (&self.name_keys[n as usize], &other.name_keys[m as usize]) {
            (NameKey::Root, NameKey::Root) => true,
            (NameKey::Str(p, a), NameKey::Str(q, b)) => a == b && self.same_name(*p, other, *q),
            (NameKey::Num(p, a), NameKey::Num(q, b)) => a == b && self.same_name(*p, other, *q),
            _ => false,
        }
    }
}

mod tests {
    use super::*;
    #[test]
    fn declarations_cannot_have_the_anonymous_name() {
        let mut env = Environment::new();
        let error = env
            .insert(Decl {
                name: 0,
                params: Vec::new(),
                ty: 0,
                kind: Kind::Axiom,
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap_err();
        assert!(error.to_string().contains("anonymous name"), "{error}");
    }
    #[test]
    fn checking_snapshots_share_maps_until_a_writer_needs_them() {
        let mut env = Environment::new();
        let first = env.name("first");
        env.insert(Decl {
            name: first,
            params: Vec::new(),
            ty: 0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let (snapshot, snapshot_lease) = env.snapshot_for_checking();
        assert!(Arc::ptr_eq(&env.decls, &snapshot.decls));
        assert!(Arc::ptr_eq(&env.name_map, &snapshot.name_map));
        let second = env.name("second");
        env.insert(Decl {
            name: second,
            params: Vec::new(),
            ty: 0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        assert!(!Arc::ptr_eq(&env.decls, &snapshot.decls));
        assert!(!Arc::ptr_eq(&env.name_map, &snapshot.name_map));
        assert!(snapshot.decls.get(&second).is_none());
        assert!(snapshot.name_map.get("second").is_none());
        drop(snapshot);
        env.retire_snapshot(snapshot_lease);
        let decls = Arc::as_ptr(&env.decls);
        let names = Arc::as_ptr(&env.name_map);
        let third = env.name("third");
        env.insert(Decl {
            name: third,
            params: Vec::new(),
            ty: 0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        assert_eq!(Arc::as_ptr(&env.decls), decls);
        assert_eq!(Arc::as_ptr(&env.name_map), names);
    }
    #[test]
    fn decimal_name_components_preserve_display_and_lookup() {
        let mut env = Environment::new();
        let prefix = env.name("prefix");
        for n in [0, 1, 9, 10, 99, 100, u64::MAX] {
            let mut text = String::from("suffix");
            push_decimal(&mut text, n);
            assert_eq!(text, format!("suffix{n}"));
        }
        for digits in [
            "0",
            "9",
            "10",
            "18446744073709551615",
            "18446744073709551616",
            "12345678901234567890123456789012345678901234567890",
        ] {
            let number = BigUint::parse_bytes(digits.as_bytes(), 10).unwrap();
            let name = env.num_name(prefix, number);
            let display = format!("prefix.#{digits}");
            assert_eq!(env.names[name as usize].as_ref(), display);
            assert_eq!(env.name_map.get(display.as_str()), Some(&name));
        }
        for component in ["", "#0", "a.b", "«x»", "α"] {
            let name = env.str_name(prefix, component);
            let display = if needs_escape(component) {
                format!("prefix.«{component}»")
            } else {
                format!("prefix.{component}")
            };
            assert_eq!(env.names[name as usize].as_ref(), display);
            let appended = env.append_after(name, "42");
            assert_eq!(appended, env.str_name(prefix, &format!("{component}42")));
        }
    }
    #[test]
    fn append_after_preserves_macro_scope_components() {
        let mut env = Environment::new();
        let field = env.name("a");
        let hypothesis = env.name("a_ih");
        let scoped = |env: &mut Environment, base| {
            let at = env.str_name(base, "_@");
            let imported = env.str_name(at, "Imported");
            let imported = env.num_name(imported, 42u8.into());
            let context = env.str_name(imported, "_internal");
            let marker = env.str_name(context, "_hyg");
            env.num_name(marker, 0u8.into())
        };
        let name = scoped(&mut env, field);
        let expected = scoped(&mut env, hypothesis);
        assert_eq!(env.append_after(name, "_ih"), expected);
        let ordinary = env.name("a._@.field");
        let ordinary_expected = env.name("a._@.field_ih");
        assert_eq!(env.append_after(ordinary, "_ih"), ordinary_expected);
    }
    #[test]
    fn immutable_name_snapshots_preserve_structural_identity() {
        let mut env = Environment::new();
        let a = env.name("a");
        let text = env.str_name(a, "#0");
        let numeric = env.num_name(a, 0u8.into());
        let (snapshot, snapshot_lease) = env.snapshot_for_checking();
        let _new = env.name("later.added");
        assert!(snapshot.same_name(text, &env, text));
        assert!(snapshot.same_name(numeric, &env, numeric));
        assert!(!snapshot.same_name(text, &env, numeric));
        assert_eq!(snapshot.names.len(), 4);
        drop(snapshot);
        env.retire_snapshot(snapshot_lease);
        let (snapshot, snapshot_lease) = env.snapshot_for_checking();
        assert_eq!(
            snapshot.name_map.get("later.added"),
            env.name_map.get("later.added")
        );
        drop(snapshot);
        env.retire_snapshot(snapshot_lease);
    }
    #[test]
    fn name_components_are_distinct() {
        let mut e = Environment::new();
        let flat = e.str_name(0, "a.b");
        let path = e.name("a.b");
        assert_ne!(flat, path);
        let a = e.name("a");
        let number = e.num_name(a, 0u8.into());
        let text = e.str_name(a, "#0");
        assert_ne!(number, text);
        assert_eq!(path, e.str_name(a, "b"));
    }
    /// The label supply is checked: a write that would need a label past the last one panics.
    #[test]
    #[should_panic(expected = "map labels exhausted")]
    fn map_labels_are_checked_when_exhausted() {
        let mut env = Environment::new();
        env.last_label = u64::MAX;
        env.decls_mut();
    }

    /// A checking snapshot keeps its tables and its declarations while the environment it was taken from writes: the
    /// write goes to a copy under a fresh label, which the snapshot's lease does not hold.
    #[test]
    fn a_checking_snapshot_keeps_its_tables_across_writes_of_its_environment() {
        let mut env = Environment::new();
        let (a, b) = (env.name("A"), env.name("B"));
        let axiom = |name| Decl { name, params: vec![], ty: 0, kind: Kind::Axiom, unsafe_: false, partial: false, identity: None };
        env.insert(axiom(a)).unwrap();
        let (snapshot, lease) = env.snapshot_for_checking();
        env.insert(axiom(b)).unwrap();
        assert!(snapshot.checking_cache().is_some());
        assert!(snapshot.contains_decl(a) && !snapshot.contains_decl(b));
        assert!(env.contains_decl(a) && env.contains_decl(b));
        // The declarations went to a copy, but the snapshot still shares the name map: a checkpoint refuses until the
        // snapshot is gone and retired.
        assert!(env.begin_transaction().is_err());
        drop(snapshot);
        env.retire_snapshot(lease);
        assert!(env.begin_transaction().is_ok());
    }
    #[test]
    fn snapshot_cache_invalidates_when_decls_are_mutated() {
        let mut env = Environment::new();
        let a = env.name("A");
        let b = env.name("B");
        env.insert(Decl {
            name: a,
            params: vec![],
            ty: 0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let mut snap = env.detached();
        assert!(snap.checking_cache().is_some());
        assert!(snap.contains_decl(a) && !snap.contains_decl(b));
        // A write that replaces the declarations invalidates the copy's cache.
        *snap.decls_mut() = Map::default();
        assert!(snap.checking_cache().is_none());
        assert!(!snap.contains_decl(a) && snap.get(a).is_err());
        // `insert` on a snapshot invalidates the snapshot cache too.
        let mut snap2 = env.detached();
        snap2
            .insert(Decl {
                name: b,
                params: vec![],
                ty: 0,
                kind: Kind::Axiom,
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
        assert!(snap2.checking_cache().is_none());
        assert!(snap2.contains_decl(a) && snap2.contains_decl(b));
        drop((snap, snap2));

        // `replace_view_declaration` inside a transaction and rollback keep snapshots consistent.
        let cp = env.begin_transaction().unwrap();
        let replaced = Arc::new(Decl {
            name: a,
            params: vec![],
            ty: 0,
            kind: Kind::Opaque,
            unsafe_: true,
            partial: false,
            identity: None,
        });
        env.replace_view_declaration(replaced);
        let (snap_tx, snap_tx_lease) = env.snapshot_for_checking();
        assert!(snap_tx.get(a).unwrap().unsafe_);
        assert!(matches!(snap_tx.get(a).unwrap().kind, Kind::Opaque));
        drop(snap_tx);
        env.retire_snapshot(snap_tx_lease);
        env.rollback_transaction(cp);
        let (snap_rb, snap_rb_lease) = env.snapshot_for_checking();
        assert!(!snap_rb.get(a).unwrap().unsafe_);
        assert!(matches!(snap_rb.get(a).unwrap().kind, Kind::Axiom));
        drop(snap_rb);
        env.retire_snapshot(snap_rb_lease);
    }
    #[test]
    fn a_display_keeps_the_first_name_interned_with_it() {
        let mut env = Environment::new();
        let a = env.str_name(0, "«a");
        let first = env.str_name(a, "b»");
        let second = env.str_name(0, "«a».«b»");
        assert_ne!(first, second);
        assert_eq!(env.names()[first as usize], env.names()[second as usize]);
        assert_eq!(env.name_map()[&env.names()[second as usize]], first);
    }
    #[test]
    fn compact_name_intern_matches_map_intern_across_str_num_duplicates_and_rehash() {
        let mut reference = Environment::new();
        let mut compact = Environment::new();
        compact.enable_compact_name_intern(8);
        let mut buf_r = String::new();
        let mut buf_c = String::new();

        // Exercise >256 names to force multiple table doublings, plus duplicates, escaping, tracked builtins, and BigUint nums.
        let mut prefixes = vec![0u32];
        for i in 0..320u32 {
            let pre = prefixes[i as usize % prefixes.len()];
            let part = if i % 17 == 0 { format!("a.b {i}") } else { format!("p_{i}") };
            let nr = reference.str_name_in(pre, &part, &mut buf_r, false);
            let nc = compact.str_name_in(pre, &part, &mut buf_c, false);
            assert_eq!(nr, nc);
            // Duplicate lookup must return the exact same handle without growing `names`.
            assert_eq!(compact.str_name_in(pre, &part, &mut buf_c, false), nc);
            prefixes.push(nr);
            if i % 7 == 0 {
                let big = BigUint::from(u128::from(u64::MAX) + u128::from(i));
                let mr = reference.num_name_in(pre, big.clone(), &mut buf_r, false);
                let mc = compact.num_name_in(pre, big.clone(), &mut buf_c, false);
                assert_eq!(mr, mc);
                assert_eq!(compact.num_name_in(pre, big, &mut buf_c, false), mc);
            }
        }
        // Tracked display strings and dotted `env.name(...)` resolution match identically.
        for s in ["Nat", "Nat.succ", "String.ofList", "Foo.Bar.baz"] {
            assert_eq!(reference.name(s), compact.name(s));
        }
        assert_eq!(reference.names().len(), compact.names().len());
        for i in 0..reference.names().len() {
            assert_eq!(reference.names()[i], compact.names()[i]);
            assert_eq!(reference.name_keys()[i], compact.name_keys()[i]);
        }
        assert_eq!(reference.name_map().get("Nat"), compact.name_map().get("Nat"));
        assert_eq!(reference.name_map().get("Nat.succ"), compact.name_map().get("Nat.succ"));

        // Freeze `name_keys` part-way via `snapshot_for_checking`, exercising the non-empty-base
        // (`self.name_keys[idx]`) lookup path for both existing frozen names and newly interned tail names.
        let (snap, lease) = compact.snapshot_for_checking();
        assert!(compact.name_keys().unfrozen_tail().is_empty());
        assert_eq!(reference.str_name_in(0, "a.b 0", &mut buf_r, false), compact.str_name_in(0, "a.b 0", &mut buf_c, false));
        assert_eq!(reference.num_name_in(0, BigUint::from(u64::MAX), &mut buf_r, false), compact.num_name_in(0, BigUint::from(u64::MAX), &mut buf_c, false));
        for i in 0u32..200 {
            let pre = prefixes[i as usize % prefixes.len()];
            let part = format!("post_freeze_{i}");
            let r = reference.str_name_in(pre, &part, &mut buf_r, false);
            let c = compact.str_name_in(pre, &part, &mut buf_c, false);
            assert_eq!(r, c);
            assert_eq!(compact.str_name_in(pre, &part, &mut buf_c, false), c);
            prefixes.push(r);
            let nr = reference.num_name_in(pre, BigUint::from(i), &mut buf_r, false);
            let nc = compact.num_name_in(pre, BigUint::from(i), &mut buf_c, false);
            assert_eq!(nr, nc);
            assert_eq!(compact.num_name_in(pre, BigUint::from(i), &mut buf_c, false), nc);
        }
        drop(snap);
        compact.retire_snapshot(lease);
        assert_eq!(reference.names().len(), compact.names().len());
        for i in 0..reference.names().len() {
            assert_eq!(reference.names()[i], compact.names()[i]);
            assert_eq!(reference.name_keys()[i], compact.name_keys()[i]);
        }

        compact.drop_intern_for_checking();
        assert!(compact.compact_name_intern.is_none());
    }
    #[test]
    fn save_decls_undo_path_handles_restore_discard_transactions_and_shared_fallback() {
        let mut env = Environment::new();
        let (a, b, c, d) = (env.name("A"), env.name("B"), env.name("C"), env.name("D"));
        let axiom = |name| Decl { name, params: vec![], ty: 0, kind: Kind::Axiom, unsafe_: false, partial: false, identity: None };
        env.insert(axiom(a)).unwrap();

        // Exclusive undo path: restore reverts writes and restores the label without cloning the map,
        // and the environment remains held even after writes advance `decls_ledger.label`.
        let label_before = env.decls_label();
        let saved = env.save_decls();
        assert!(saved.map.is_none());
        assert!(env.held());
        assert!(env.begin_transaction().is_err());
        assert!(env.freeze_tables().is_none());
        env.insert(axiom(b)).unwrap();
        assert!(env.contains_decl(b));
        assert!(env.held());
        assert!(env.begin_transaction().is_err());
        assert!(env.freeze_tables().is_none());
        env.restore_decls(saved);
        assert!(!env.held());
        assert_eq!(env.decls_label(), label_before);
        assert!(env.contains_decl(a) && !env.contains_decl(b));

        // Exclusive undo path nested inside an active transaction: restore and discard preserve the outer tx.
        let cp = env.begin_transaction().unwrap();
        env.insert(axiom(b)).unwrap();
        let s1 = env.save_decls();
        assert!(s1.map.is_none());
        env.insert(axiom(c)).unwrap();
        env.restore_decls(s1);
        assert!(env.contains_decl(b) && !env.contains_decl(c));
        let s2 = env.save_decls();
        assert!(s2.map.is_none());
        env.insert(axiom(c)).unwrap();
        env.discard_decls(s2);
        assert!(env.contains_decl(b) && env.contains_decl(c));
        env.rollback_transaction(cp);
        assert!(env.contains_decl(a) && !env.contains_decl(b) && !env.contains_decl(c));

        // Shared fallback path: when a snapshot already holds `decls`, `save_decls` keeps the Arc clone.
        let (snap, lease) = env.snapshot_for_checking();
        let s3 = env.save_decls();
        assert!(s3.map.is_some());
        env.insert(axiom(d)).unwrap();
        assert!(env.contains_decl(d) && !snap.contains_decl(d));
        env.restore_decls(s3);
        assert!(!env.contains_decl(d));
        drop(snap);
        env.retire_snapshot(lease);
    }
}
