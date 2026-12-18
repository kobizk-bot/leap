use crate::term::Univ;

mod tests {
    use super::*;
    /// Independent evaluation, without polynomial normalization or comparison.
    fn read(t: &Terms, e: Level, values: &[u64; 3]) -> u64 {
        match t.u.levels[e as usize] {
            Univ::Zero => 0,
            Univ::Param(n) => values[n as usize - 1],
            Univ::Succ(a) => read(t, a, values) + 1,
            Univ::Max(a, b) => read(t, a, values).max(read(t, b, values)),
            Univ::IMax(a, b) => {
                let b = read(t, b, values);
                if b == 0 { 0 } else { read(t, a, values).max(b) }
            }
        }
    }
    #[test]
    fn accepted_level_comparisons_preserve_natural_interpretation() {
        let mut t = Terms::new();
        let mut expressions = vec![0];
        for n in 1..=3 {
            expressions.push(t.level(Univ::Param(n)));
        }
        let mut state = 0xbb67ae8584caa73bu64;
        let mut random = |n: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % n as u64) as usize
        };
        for _ in 0..100 {
            let a = expressions[random(expressions.len())];
            let b = expressions[random(expressions.len())];
            expressions.push(match random(3) {
                0 => t.level(Univ::Succ(a)),
                1 => t.level(Univ::Max(a, b)),
                _ => t.level(Univ::IMax(a, b)),
            });
        }
        let inputs = [0, 1, 2, 3, 7, 65536, u32::MAX as u64 + 1];
        let readings: Vec<Vec<u64>> = expressions
            .iter()
            .map(|&e| {
                let mut readings = Vec::new();
                for x in inputs {
                    for y in inputs {
                        for z in inputs {
                            readings.push(read(&t, e, &[x, y, z]));
                        }
                    }
                }
                readings
            })
            .collect();
        let mut accepted = 0;
        for (i, &a) in expressions.iter().enumerate() {
            for (j, &b) in expressions.iter().enumerate() {
                if t.level_le(a, b) {
                    accepted += 1;
                    assert!(
                        readings[i].iter().zip(&readings[j]).all(|(x, y)| x <= y),
                        "unsound level comparison: {a} <= {b}"
                    );
                }
            }
        }
        let successor = t.succ(expressions[1]);
        let replacements = [
            (vec![1, 2], vec![successor, expressions[3]]),
            (vec![2], vec![0]),
            (vec![1, 1], vec![expressions[3], 0]),
            (vec![1, 3], vec![expressions[3], expressions[1]]),
        ];
        let mut substitutions = 0;
        for (params, args) in replacements {
            for &original in &expressions {
                let instantiated = t.subst_level(original, &params, &args);
                for x in inputs {
                    for y in inputs {
                        for z in inputs {
                            let original_values = [x, y, z];
                            let mut substituted = original_values;
                            for name in 1..=3 {
                                if let Some(i) = params.iter().position(|&p| p == name) {
                                    substituted[name as usize - 1] =
                                        read(&t, args[i], &original_values);
                                }
                            }
                            assert_eq!(
                                read(&t, instantiated, &original_values),
                                read(&t, original, &substituted)
                            );
                            substitutions += 1;
                        }
                    }
                }
            }
        }
        eprintln!("universe substitution: {substitutions} independent natural-reading checks");
        eprintln!("universe semantics: {accepted} successful comparisons, 343 valuations each");
    }
    #[test]
    fn conditional_universes() {
        let mut t = Terms::new();
        let u = t.level(Univ::Param(1));
        let v = t.level(Univ::Param(2));
        let one = t.succ(0);
        let x = t.imax(u, v);
        assert!(!t.level_eq(x, u));
        let a = t.imax(one, u);
        assert!(t.level_eq(a, u));
        let su = t.succ(u);
        let b = t.imax(v, su);
        let c = t.max(v, su);
        assert!(t.level_eq(b, c));
        let z = t.imax(u, 0);
        assert!(t.level_eq(z, 0));
        assert!(!t.level_le(one, u));
        assert!(t.level_le(u, su));
    }
}
