//! Evidence probe of the patch-09 and patch-20 external models
//! (formal/trusted/Rmcp/FunsExternal.lean, sections "`_meta` helpers" and "`model.rs`
//! request/notification parameter builders") in the translated configuration: serde_json 1.0.154
//! without `arbitrary_precision`, on the patched copy (patches 01-20). Expected values are computed
//! from the upstream source (model.rs, meta.rs, serde_json), not from the Lean models; the vectors
//! are those of the y09_* tests of 02-phase2-tests.patch, plus the `Number` representation facts
//! the models rely on. `subscriptions_listen_result_meta_patch20` does the same for the two
//! patch-20 models (section "`model.rs` request/notification parameter builders", targets
//! RP23-RP25; vectors of the rp20_* tests), on the copy with patches 01-20.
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

#[test]
fn subscriptions_listen_result_meta_patch20() {
    // ExtModel.encodeNumberOrString through `into_json_value` (S1): numberOfI64 gives NegInt
    // exactly for i < 0 (`is_u64` false), PosInt otherwise; strings unchanged (no trim).
    let ids: Vec<(NumberOrString, Value)> = vec![
        (NumberOrString::Number(0), Value::from(0i64)),
        (NumberOrString::Number(1), Value::from(1i64)),
        (NumberOrString::Number(-1), Value::from(-1i64)),
        (NumberOrString::Number(i64::MAX), Value::from(i64::MAX)),
        (NumberOrString::Number(i64::MIN), Value::from(i64::MIN)),
        (NumberOrString::String("".into()), json!("")),
        (NumberOrString::String(" a\t".into()), json!(" a\t")),
        (NumberOrString::String("\u{e9}\u{65e5}\u{10FFFF}\"\\\n\u{0}".into()),
         json!("\u{e9}\u{65e5}\u{10FFFF}\"\\\n\u{0}")),
    ];
    for (id, value) in ids {
        let enc = id.clone().into_json_value();
        assert_eq!(enc, value);
        if let (NumberOrString::Number(i), Value::Number(n)) = (&id, &enc) {
            assert_eq!(n.is_u64(), *i >= 0);
            assert!(n.is_i64() && !n.is_f64());
        }
        let meta = SubscriptionsListenResultMeta::new(id.clone());
        assert_eq!(meta.get(S), Some(&value));
        assert_eq!(meta.subscription_id(), Some(id));
    }
    // ExtModel.decodeNumberOrString through `RequestId::deserialize(&Value).ok()` (S2).
    let mut meta = SubscriptionsListenResultMeta::new(NumberOrString::Number(0));
    let cases: Vec<(Value, Option<NumberOrString>)> = vec![
        (json!(i64::MAX as u64 + 1), None),
        (json!(u64::MAX), None),
        (fl(1.0), Some(NumberOrString::Number(1))),
        (fl(-200.0), Some(NumberOrString::Number(-200))),
        (fl(1.5), None),
        (fl(9007199254740992.0), None),
        (fl(9007199254740991.0), Some(NumberOrString::Number(9007199254740991))),
        (fl(-9007199254740992.0), None),
        (fl(-9007199254740991.0), Some(NumberOrString::Number(-9007199254740991))),
        (fl(-1e300), None),
        (fl(-0.0), Some(NumberOrString::Number(0))),
        (json!(true), None),
        (Value::Null, None),
        (json!([1]), None),
        (json!({"id": 1}), None),
        (json!(" a\t"), Some(NumberOrString::String(" a\t".into()))),
    ];
    for (value, expected) in cases {
        meta.insert(S.to_owned(), value.clone());
        assert_eq!(meta.subscription_id(), expected, "{value}");
    }
}
