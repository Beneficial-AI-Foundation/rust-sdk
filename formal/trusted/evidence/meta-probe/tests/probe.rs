//! Evidence probe of the patch-09 external models (formal/trusted/Rmcp/FunsExternal.lean, section
//! "`_meta` helpers") in the translated configuration: serde_json 1.0.154 without
//! `arbitrary_precision`, on the patched copy (patches 01-09). Expected values are computed from
//! the upstream source (model.rs, meta.rs, serde_json), not from the Lean models; the vectors are
//! those of the y09_* tests of 02-phase2-tests.patch, plus the `Number` representation facts the
//! models rely on.
#![allow(deprecated)]
use rmcp::model::*;
use serde_json::{json, Number, Value};

const P: &str = "io.modelcontextprotocol/protocolVersion";
const C: &str = "io.modelcontextprotocol/clientCapabilities";
const L: &str = "io.modelcontextprotocol/logLevel";
const I: &str = "io.modelcontextprotocol/clientInfo";
const S: &str = "io.modelcontextprotocol/subscriptionId";

fn req(key: &str, v: Value) -> RequestMetaObject {
    let mut m = RequestMetaObject::new();
    m.0 .0.insert(key.to_owned(), v);
    m
}
fn fl(f: f64) -> Value { Value::Number(Number::from_f64(f).unwrap()) }

#[test]
fn no_arbitrary_precision() {
    // With arbitrary_precision, Number keeps the decimal text ("1.50"); without it, an f64 ("1.5").
    let n: Number = serde_json::from_str("1.50").unwrap();
    assert_eq!(n.to_string(), "1.5");
}

#[test]
fn number_representation_matches_the_model() {
    // numberOfI64: NegInt exactly for i < 0, PosInt otherwise; from_f64 gives Float.
    for i in [i64::MIN, -1, 0, 1, i64::MAX] {
        let v = Value::from(i);
        let Value::Number(n) = &v else { unreachable!() };
        assert_eq!(n.is_u64(), i >= 0);
        assert!(n.is_i64());
        assert!(!n.is_f64());
    }
    let Value::Number(n) = fl(7.0) else { unreachable!() };
    assert!(n.is_f64() && !n.is_i64() && !n.is_u64());
    // set_progress_token stores Number::from(i64) (encodeNumberOrString).
    for i in [i64::MIN, -1, 0, i64::MAX] {
        let mut m = RequestMetaObject::new();
        m.set_progress_token(ProgressToken(NumberOrString::Number(i)));
        assert_eq!(m.0 .0.get("progressToken"), Some(&Value::from(i)));
        let Some(Value::Number(n)) = m.0 .0.get("progressToken") else { unreachable!() };
        assert_eq!(n.is_u64(), i >= 0);
        assert!(!n.is_f64());
    }
}

#[test]
fn number_or_string_decoding() {
    const M: i64 = 9_007_199_254_740_992;
    let cases = [
        (Value::from(0u64), Some(NumberOrString::Number(0))),
        (Value::from(i64::MAX as u64), Some(NumberOrString::Number(i64::MAX))),
        (Value::from(i64::MAX as u64 + 1), None),
        (Value::from(u64::MAX), None),
        (Value::from(-1i64), Some(NumberOrString::Number(-1))),
        (Value::from(i64::MIN), Some(NumberOrString::Number(i64::MIN))),
        (fl(7.0), Some(NumberOrString::Number(7))),
        (fl(-0.0), Some(NumberOrString::Number(0))),
        (fl((M - 1) as f64), Some(NumberOrString::Number(M - 1))),
        (fl((1 - M) as f64), Some(NumberOrString::Number(1 - M))),
        (fl(M as f64), None),
        (fl(-M as f64), None),
        (fl(1.5), None),
        (fl(1e300), None),
        (json!(""), Some(NumberOrString::String("".into()))),
        (json!("7"), Some(NumberOrString::String("7".into()))),
        (Value::Null, None),
        (json!(true), None),
        (json!([7]), None),
        (json!({"n": 7}), None),
    ];
    for (v, e) in cases {
        assert_eq!(req("progressToken", v.clone()).get_progress_token(), e.clone().map(ProgressToken), "{v}");
        let mut n = NotificationMetaObject::new();
        n.0 .0.insert(S.to_owned(), v.clone());
        assert_eq!(n.subscription_id(), e, "{v}");
    }
}

#[test]
fn logging_level_and_protocol_version() {
    let names = ["debug", "info", "notice", "warning", "error", "critical", "alert", "emergency"];
    for name in names {
        let l = req(L, json!(name)).log_level().unwrap();
        assert_eq!(req(L, json!({ name: null })).log_level(), Some(l));
        let mut m = RequestMetaObject::new();
        m.set_log_level(l);
        assert_eq!(m.0 .0.get(L), Some(&json!(name)));
    }
    for v in [json!("DEBUG"), json!({"debug": {}}), json!({"debug": null, "info": null}), json!({}), json!(0), json!(null)] {
        assert_eq!(req(L, v.clone()).log_level(), None, "{v}");
    }
    for s in ["2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25", "2026-07-28", "", "x y"] {
        let pv = req(P, json!(s)).protocol_version().unwrap();
        assert_eq!(pv.as_str(), s);
        let mut m = RequestMetaObject::new();
        m.set_protocol_version(pv);
        assert_eq!(m.0 .0.get(P), Some(&json!(s)));
    }
    for v in [json!(1), json!(null), json!(["2026-07-28"])] {
        assert_eq!(req(P, v).protocol_version(), None);
    }
}

#[test]
fn opaque_serde_round_trips() {
    let mut full = Implementation::new("n", "1.0");
    full.title = Some("t".into());
    full.description = Some(String::new());
    full.icons = Some(vec![Icon::new("data:,x").with_mime_type("image/png").with_sizes(vec!["any".into()]).with_theme(IconTheme::Light)]);
    full.website_url = Some("https://example.com".into());
    for info in [Implementation::new("", ""), full] {
        let mut m = RequestMetaObject::new();
        m.set_client_info(info.clone());
        assert!(m.0 .0.get(I).unwrap().is_object());
        assert_eq!(m.0 .0.get(I), Some(&serde_json::to_value(&info).unwrap()));
        assert_eq!(m.client_info(), Some(info));
    }
    let caps: ClientCapabilities = serde_json::from_value(json!({
        "experimental": {"x": {"f": 1.5, "n": -1, "u": u64::MAX}},
        "extensions": {"io.modelcontextprotocol/ui": {}},
        "roots": {"listChanged": true},
        "sampling": {"tools": {}},
        "elicitation": {"form": {"schemaValidation": false}, "url": {}}
    })).unwrap();
    for c in [ClientCapabilities::default(), caps] {
        let mut m = RequestMetaObject::new();
        m.set_client_capabilities(c.clone());
        assert!(m.0 .0.get(C).unwrap().is_object());
        assert_eq!(m.client_capabilities(), Some(c));
    }
}

#[test]
fn missing_required_keys() {
    let pv = |s: &str| -> ProtocolVersion { serde_json::from_value(json!(s)).unwrap() };
    let m = RequestMetaObject::new();
    assert_eq!(m.missing_required_keys(&pv("2026-07-28")), vec![P, C]);
    assert!(m.missing_required_keys(&pv("2026-07-27")).is_empty());
    let mut m = req(P, json!("x"));
    m.0 .0.insert(C.to_owned(), json!("bad"));
    assert_eq!(m.missing_required_keys(&pv("draft")), vec![C]);
}
