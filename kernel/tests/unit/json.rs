mod tests {
    use super::*;

    fn parse(text: &str) -> Result<()> {
        Document::default().parse(text).map(|_| ())
    }

    #[test]
    fn rejects_malformed_and_ambiguous_json() {
        for bad in [
            r#"{"a":1,"a":2}"#,
            r#"{"a":1,"a":2}"#,
            r#"{"x":{"k":[1,{"b":1,"b":1}]}}"#,
            r#"{"a":01}"#,
            r#"{"a":1.}"#,
            r#"{"a":tru}"#,
            r#"{"a":"\x"}"#,
            r#"{"a":"\ud800"}"#,
            r#"{"a":"\u+041"}"#,
            r#"{"a":1}{"#,
            r#"{"a":1,}"#,
            "[\"\u{1}\"]",
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
        let deep = "[".repeat(200) + &"]".repeat(200);
        assert!(parse(&deep).is_err());
    }

    #[test]
    fn reads_fields_numbers_and_strings() {
        let mut doc = Document::default();
        let text =
            r#" {"in":18446744073709551616,"str":{"pre":0,"str":"aé😀"},"b":[true,null,-1.5e3]} "#;
        let v = doc.parse(text).unwrap();
        assert_eq!(v.len(), 3);
        assert_eq!(
            v.field("in").unwrap().as_natural().unwrap(),
            Err("18446744073709551616".parse().unwrap())
        );
        let s = v.field("str").unwrap();
        assert_eq!(s.field("pre").unwrap().as_natural().unwrap(), Ok(0));
        assert_eq!(s.field("str").unwrap().as_str().unwrap(), "aé😀");
        let b: Vec<_> = v.field("b").unwrap().elements().unwrap().collect();
        assert!(b[0].as_bool().unwrap());
        assert!(b[2].as_u64().is_err());
        assert!(v.get("missing").is_none());
    }

    #[test]
    fn decodes_escapes() {
        let mut doc = Document::default();
        let text = r#"["é\b\f\n\r\t\"\\\/\u00e9\ud83d\ude00x", "\u0041"]"#;
        let v: Vec<_> = doc.parse(text).unwrap().elements().unwrap().collect();
        assert_eq!(v[0].as_str().unwrap(), "é\u{8}\u{c}\n\r\t\"\\/é😀x");
        assert_eq!(v[1].as_str().unwrap(), "A");
    }
}
