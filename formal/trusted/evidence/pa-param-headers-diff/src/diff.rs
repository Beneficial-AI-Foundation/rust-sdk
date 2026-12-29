//! Differential test: upstream 7caec76, the patched copy after patches 01-29, and the copy after
//! patches 01-30 agree on every generated input (results compared exactly; borrowed results compared
//! by address).

use serde_json::{Map, Number, Value};

use crate::model::JsonObject;
use crate::transport::{orig::api as o, patched::api as p, upstream::api as u};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn pick<'a>(&mut self, xs: &[&'a str]) -> &'a str {
        xs[self.below(xs.len())]
    }
}

const KEYS: &[&str] = &[
    "properties",
    "properties",
    "properties",
    "x-mcp-header",
    "x-mcp-header",
    "type",
    "type",
    "items",
    "prefixItems",
    "$defs",
    "definitions",
    "dependencies",
    "dependentSchemas",
    "patternProperties",
    "default",
    "const",
    "enum",
    "examples",
    "dependentRequired",
    "anyOf",
    "not",
    "additionalProperties",
    "$ref",
    "a",
    "b",
    "B",
    "c.d",
    "",
    "X-MCP-HEADER",
    " a",
    "a ",
];

const HEADERS: &[&str] = &[
    "Region", "region", "REGION", "X-Y", "x_y", "tok!#$%&'*+-.^_`|~", "a b", "", "a:b", "caf\u{e9}",
    "a/b", "Mcp-Param-X", "1", " a", "a ", " ", " a ",
];

const TYPES: &[&str] = &["string", "integer", "number", "boolean", "object", "array", "null", "String"];

fn number(r: &mut Rng) -> Number {
    match r.below(6) {
        0 => Number::from(r.next()),
        1 => Number::from(-(r.below(1000) as i64)),
        2 => Number::from(r.below(10) as u64),
        3 => Number::from_f64((r.next() % 100_000) as f64 / 7.0).unwrap(),
        4 => Number::from_f64(-0.0).unwrap(),
        _ => Number::from(i64::MIN),
    }
}

fn scalar(r: &mut Rng) -> Value {
    match r.below(6) {
        0 => Value::Null,
        1 => Value::Bool(r.below(2) == 0),
        2 => Value::Number(number(r)),
        3 => Value::String(r.pick(HEADERS).to_owned()),
        4 => Value::String(r.pick(TYPES).to_owned()),
        _ => Value::String(r.pick(KEYS).to_owned()),
    }
}

fn value(r: &mut Rng, depth: usize) -> Value {
    if depth == 0 {
        return scalar(r);
    }
    match r.below(10) {
        0..=4 => Value::Object(object(r, depth - 1)),
        5 | 6 => {
            let n = r.below(3);
            Value::Array((0..n).map(|_| value(r, depth - 1)).collect())
        }
        _ => scalar(r),
    }
}

fn object(r: &mut Rng, depth: usize) -> JsonObject {
    let mut m = Map::new();
    let n = r.below(5);
    for _ in 0..n {
        let k = r.pick(KEYS);
        let v = match k {
            "x-mcp-header" if r.below(4) != 0 => Value::String(r.pick(HEADERS).to_owned()),
            "type" if r.below(4) != 0 => Value::String(r.pick(TYPES).to_owned()),
            "properties" if depth > 0 && r.below(4) != 0 => {
                let mut props = Map::new();
                for _ in 0..r.below(4) {
                    props.insert(r.pick(KEYS).to_owned(), Value::Object(object(r, depth - 1)));
                }
                Value::Object(props)
            }
            _ => value(r, depth),
        };
        m.insert(k.to_owned(), v);
    }
    m
}

const KINDS: &[&str] = &[
    "not the schema root",
    "`properties`-only path",
    "must be a string",
    "must not be empty",
    "is not a valid HTTP token",
    "duplicate x-mcp-header",
    "requires a primitive type",
];

/// A schema whose `properties` chain carries annotations (most often well formed), so that the
/// per-annotation checks, duplicates included, are reached often.
fn focused(r: &mut Rng, depth: usize) -> JsonObject {
    let mut props = Map::new();
    for _ in 0..1 + r.below(4) {
        let mut p = Map::new();
        if r.below(5) != 0 {
            let h = match r.below(8) {
                0 => scalar(r),
                _ => Value::String(r.pick(&HEADERS[..5]).to_owned()),
            };
            p.insert("x-mcp-header".to_owned(), h);
        }
        if r.below(6) != 0 {
            p.insert("type".to_owned(), Value::String(r.pick(TYPES).to_owned()));
        }
        if depth > 0 && r.below(3) == 0 {
            let inner = focused(r, depth - 1);
            for (k, v) in inner {
                p.insert(k, v);
            }
        }
        if r.below(10) == 0 {
            p.insert(r.pick(KEYS).to_owned(), value(r, 2));
        }
        props.insert(r.pick(KEYS).to_owned(), Value::Object(p));
    }
    let mut m = Map::new();
    m.insert("properties".to_owned(), Value::Object(props));
    if r.below(10) == 0 {
        m.insert(r.pick(KEYS).to_owned(), value(r, 2));
    }
    m
}

#[test]
fn annotation_functions_agree() {
    let mut r = Rng(0x9E37_79B9_7F4A_7C15);
    let mut counts = [0usize; 3];
    let mut kinds = [0usize; 8];
    for _ in 0..200_000 {
        let s = if r.below(2) == 0 { object(&mut r, 4) } else { focused(&mut r, 3) };
        let vu = u::validate(&s);
        assert_eq!(vu, o::validate(&s), "{s:?}");
        assert_eq!(vu, p::validate(&s), "{s:?}");
        counts[if vu.is_ok() { 0 } else { 1 }] += 1;
        if let Err(e) = &vu {
            let kind = KINDS.iter().position(|k| e.contains(k)).unwrap_or(KINDS.len());
            kinds[kind] += 1;
        }
        for on in [true, false] {
            let hu = u::has_off(&s, on);
            assert_eq!(hu, o::has_off(&s, on));
            assert_eq!(hu, p::has_off(&s, on));
        }
        let au = u::property_annotations(&s);
        if !au.is_empty() {
            counts[2] += 1;
        }
        assert_eq!(au, o::property_annotations(&s));
        assert_eq!(au, p::property_annotations(&s));
        let pu = u::param_header_annotations(&s);
        assert_eq!(pu, o::param_header_annotations(&s));
        assert_eq!(pu, p::param_header_annotations(&s));
    }
    eprintln!("validate ok/err: {}/{}, schemas with annotations: {}", counts[0], counts[1], counts[2]);
    eprintln!("error kinds {KINDS:?} + other: {kinds:?}");
    assert!(kinds.iter().take(KINDS.len()).all(|&k| k > 50), "{kinds:?}");
    assert!(counts[0] > 1000 && counts[1] > 1000 && counts[2] > 1000);
}

#[test]
fn value_at_agrees() {
    let mut r = Rng(0xD1B5_4A32_D192_ED03);
    let mut found = 0usize;
    for _ in 0..200_000 {
        let v = value(&mut r, 4);
        let n = r.below(5);
        let path: Vec<&str> = (0..n).map(|_| r.pick(KEYS)).collect();
        let a = u::value_at(&v, &path);
        assert_eq!(a, o::value_at(&v, &path));
        assert_eq!(a, p::value_at(&v, &path));
        if a.is_some() && n > 0 {
            found += 1;
        }
    }
    eprintln!("value_at found with nonempty path: {found}");
    assert!(found > 1000);
}

/// The 36 method constants of `model.rs` at 7caec76 (its `const_string!(…Method = "…")`, in file
/// order: 24 requests and 12 notifications), then methods that are no constant.
const METHODS: &[&str] = &[
    "notifications/cancelled",
    "initialize",
    "notifications/initialized",
    "server/discover",
    "ping",
    "notifications/progress",
    "resources/list",
    "resources/templates/list",
    "resources/read",
    "notifications/resources/list_changed",
    "resources/subscribe",
    "resources/unsubscribe",
    "notifications/resources/updated",
    "subscriptions/listen",
    "notifications/subscriptions/acknowledged",
    "prompts/list",
    "prompts/get",
    "notifications/prompts/list_changed",
    "notifications/tools/list_changed",
    "logging/setLevel",
    "notifications/message",
    "sampling/createMessage",
    "completion/complete",
    "roots/list",
    "notifications/roots/list_changed",
    "elicitation/create",
    "notifications/elicitation/response",
    "tools/list",
    "tools/call",
    "tasks/get",
    "tasks/update",
    "tasks/cancel",
    "notifications/tasks",
    "skills/list",
    "skills/get",
    "resources/directory/read",
    "Tools/call",
    "tools/call ",
    "",
];

#[test]
fn extract_name_and_primitive_to_string_agree() {
    let mut r = Rng(0x2545_F491_4F6C_DD1D);
    let mut some = 0usize;
    for _ in 0..200_000 {
        let m = r.pick(METHODS);
        let params = match r.below(4) {
            0 => None,
            1 => Some(value(&mut r, 2)),
            _ => {
                let mut obj = Map::new();
                for k in ["name", "uri", "taskId", "Name"] {
                    if r.below(2) == 0 {
                        obj.insert(k.to_owned(), scalar(&mut r));
                    }
                }
                Some(Value::Object(obj))
            }
        };
        let e = u::extract_name(m, params.as_ref());
        assert_eq!(e, o::extract_name(m, params.as_ref()));
        assert_eq!(e, p::extract_name(m, params.as_ref()));
        if e.is_some() {
            some += 1;
        }
        let v = value(&mut r, 1);
        let t = u::primitive_to_string(&v);
        assert_eq!(t, o::primitive_to_string(&v));
        assert_eq!(t, p::primitive_to_string(&v));
    }
    eprintln!("extract_name some: {some}");
    assert!(some > 1000);
}

#[test]
fn request_header_functions_agree() {
    let mut r = Rng(0x0123_4567_89AB_CDEF);
    let mut ok = 0usize;
    for _ in 0..50_000 {
        let s = object(&mut r, 3);
        // tools/call, the method with `Mcp-Param-*` headers, every third request.
        let m = if r.below(3) == 0 { "tools/call" } else { r.pick(METHODS) };
        let mut args = Map::new();
        for (path, _) in p::param_header_annotations(&s) {
            if r.below(3) != 0 {
                let leaf = scalar(&mut r);
                let mut cur = &mut args;
                for (i, k) in path.iter().enumerate() {
                    if i + 1 == path.len() {
                        cur.insert(k.clone(), leaf.clone());
                    } else {
                        let e = cur.entry(k.clone()).or_insert_with(|| Value::Object(Map::new()));
                        if !e.is_object() {
                            *e = Value::Object(Map::new());
                        }
                        cur = e.as_object_mut().unwrap();
                    }
                }
            }
        }
        let mut params = Map::new();
        params.insert("name".to_owned(), Value::String(r.pick(HEADERS).to_owned()));
        params.insert("arguments".to_owned(), Value::Object(args));
        let mut req = Map::new();
        req.insert("method".to_owned(), Value::String(m.to_owned()));
        req.insert("params".to_owned(), Value::Object(params));
        let req = Value::Object(req);
        let schema = if r.below(5) == 0 { None } else { Some(&s) };
        let hu = u::standard_request_headers(&req, schema);
        assert_eq!(hu, o::standard_request_headers(&req, schema));
        assert_eq!(hu, p::standard_request_headers(&req, schema));
        // Header maps: the standard headers, with some dropped or altered.
        let mut map = http::HeaderMap::new();
        for (n, v) in &hu {
            match r.below(8) {
                0 => {}
                1 => {
                    map.append(
                        http::HeaderName::from_bytes(n.as_bytes()).unwrap(),
                        http::HeaderValue::from_static("other"),
                    );
                }
                _ => {
                    map.append(
                        http::HeaderName::from_bytes(n.as_bytes()).unwrap(),
                        http::HeaderValue::from_bytes(v).unwrap(),
                    );
                }
            }
        }
        let vu = u::validate_request_headers(&map, &req, schema);
        assert_eq!(vu, o::validate_request_headers(&map, &req, schema));
        assert_eq!(vu, p::validate_request_headers(&map, &req, schema));
        if vu.is_ok() {
            ok += 1;
        }
    }
    eprintln!("validate_request_headers ok: {ok}");
}

/// Numbers parsed from JSON text by `serde_json::from_str`, with the features of the translated
/// configuration (`serde_json` 1.0.157 without `arbitrary_precision`): each holds a `u64`, an
/// `i64` or an `f64`, and `primitive_to_string` writes that value, not the parsed text.
#[test]
fn parsed_numbers_agree() {
    for (text, expected) in [
        ("1.50", "1.5"),
        ("1E2", "100.0"),
        ("-0", "-0.0"),
        ("18446744073709551616", "1.8446744073709552e+19"),
    ] {
        let v: Value = serde_json::from_str(text).unwrap();
        assert!(v.is_number(), "{text}");
        let t = u::primitive_to_string(&v);
        assert_eq!(t.as_deref(), Some(expected), "{text}");
        assert_eq!(t, o::primitive_to_string(&v), "{text}");
        assert_eq!(t, p::primitive_to_string(&v), "{text}");
    }
}
