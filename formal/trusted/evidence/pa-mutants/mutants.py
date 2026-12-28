"""The PA mutants: exact replacements in the copy with patches 01-30 (data only; see README.md).

Each entry: (id, origin, hunk, file, old, new, description, expected). `file` is "M" for
crates/rmcp/src/transport/common/mcp_headers.rs; `old` occurs exactly once outside the test
modules of that file and is replaced by `new`. `origin`: "worker" (translation stage) or "review"
(translation review round 1, findings T1-1 to T1-3: N-7 to N-9, G-3, P-7, C-8, H-5, H-6, V-5,
A-21, A-22 and O-15; translation review round 2, findings T2-1 and T2-2: N-10 to N-12;
translation review round 3, findings T3-1 and T3-2, human decision PAD8: N-13 to N-17 and P-8;
the translation follow-up review, finding TF-1, human decision PAD10: N-18, N-19 and P-9; the
second translation follow-up review, finding TG-1, human decision PAD11: N-20 to N-22, P-10 and
P-11; the reviewers' surviving mutants, duplicates merged; the reviewers' ids are in the
descriptions).
`hunk` is N, G, P, C, H, V, A or O (patch 30; "prim" for a function that patch 30 adds to the
module `prim` of patch 07, with the hunk that calls it in the description), or "none" for code
that no hunk rewrites (the root and off-chain checks at the head of
validate_param_header_annotations).
`expected`: "killed", or "equivalent: <reason>".
"""

MUTANTS = [
    # PA08 extract_name, hunk N.
    ('N-1', 'worker', 'N', 'M', 'let key = if matches!(method, "tools/call" | "prompts/get") {',
     'let key = if matches!(method, "tools/call") {',
     'N: prompts/get left out of the `name` methods', 'killed'),
    ('N-2', 'worker', 'N', 'M',
     'let key = if matches!(method, "tools/call" | "prompts/get") {\n        "name"',
     'let key = if matches!(method, "tools/call" | "prompts/get") {\n        "uri"',
     'N: tools/call and prompts/get read params.uri', 'killed'),
    ('N-3', 'worker', 'N', 'M',
     '"resources/read" | "resources/subscribe" | "resources/unsubscribe"',
     '"resources/read" | "resources/subscribe"',
     'N: resources/unsubscribe left out of the `uri` methods', 'killed'),
    ('N-4', 'worker', 'N', 'M',
     'matches!(method, "tasks/get" | "tasks/update" | "tasks/cancel")',
     'matches!(method, "tasks/get" | "tasks/update" | "tasks/cancel" | "tasks/list")',
     'N: tasks/list added to the `taskId` methods', 'killed'),
    ('N-5', 'worker', 'N', 'M', '        "taskId"\n', '        "taskid"\n',
     'N: the key taskId lowered', 'killed'),
    ('N-6', 'worker', 'N', 'M', 'value_get(params, key)?.as_str().map(|name| name.to_owned())',
     'value_get(params, key)?.as_str().map(|name| name.to_owned()).filter(|name| !name.is_empty())',
     'N: an empty name dropped', 'killed'),
    ('N-7', 'review', 'N', 'M', 'let key = if matches!(method, "tools/call" | "prompts/get") {',
     'let key = if matches!(method, "tools/call" | "prompts/get" | "prompts/list") {',
     'N: prompts/list added to the `name` methods (review B-N1)', 'killed'),
    ('N-8', 'review', 'N', 'M', 'let key = if matches!(method, "tools/call" | "prompts/get") {',
     'let key = if matches!(method, "tools/call" | "prompts/get" | "completion/complete") {',
     'N: completion/complete added to the `name` methods (review RA-N7)', 'killed'),
    ('N-9', 'review', 'N', 'M',
     '"resources/read" | "resources/subscribe" | "resources/unsubscribe"',
     '"resources/read" | "resources/subscribe" | "resources/unsubscribe"'
     ' | "resources/templates/list"',
     'N: resources/templates/list added to the `uri` methods (review B-N2 = RA-N8)', 'killed'),
    ('N-10', 'review', 'N', 'M',
     '"resources/read" | "resources/subscribe" | "resources/unsubscribe"',
     '"resources/read" | "resources/subscribe" | "resources/unsubscribe"'
     ' | "notifications/subscriptions/acknowledged"',
     'N: notifications/subscriptions/acknowledged added to the `uri` methods (review round 2,'
     ' T2-1, a1 = b1)', 'killed'),
    ('N-11', 'review', 'N', 'M', 'let key = if matches!(method, "tools/call" | "prompts/get") {',
     'let key = if matches!(method, "tools/call" | "prompts/get"'
     ' | "notifications/subscriptions/acknowledged") {',
     'N: notifications/subscriptions/acknowledged added to the `name` methods (review round 2,'
     ' T2-1, a1 = b1)', 'killed'),
    ('N-12', 'review', 'N', 'M', 'value_get(params, key)?.as_str().map(|name| name.to_owned())',
     'value_get(params, key)?.as_str().map(|name| name.trim().to_owned())',
     'N: the name trimmed (review round 2, T2-2, R2a-N2)', 'killed'),
    ('N-13', 'review', 'N', 'M', 'value_get(params, key)?.as_str().map(|name| name.to_owned())',
     'value_get(params, key)?.as_str().map(|name| name.to_lowercase())',
     'N: the name lowered (review round 3, T3-1, a1 = b1)', 'killed'),
    ('N-14', 'review', 'N', 'M',
     'matches!(method, "tasks/get" | "tasks/update" | "tasks/cancel")',
     'matches!(method.to_ascii_lowercase().as_str(),'
     ' "tasks/get" | "tasks/update" | "tasks/cancel")',
     'N: the `taskId` methods compared after ASCII lowering (review round 3, T3-2, X-6)',
     'killed'),
    ('N-15', 'review', 'N', 'M',
     'matches!(method, "tasks/get" | "tasks/update" | "tasks/cancel")',
     'matches!(method.trim(), "tasks/get" | "tasks/update" | "tasks/cancel")',
     'N: the `taskId` methods compared after trimming (review round 3, T3-2, X-7)', 'killed'),
    ('N-16', 'review', 'N', 'M',
     '"resources/read" | "resources/subscribe" | "resources/unsubscribe"\n    ) {',
     '"resources/read" | "resources/subscribe" | "resources/unsubscribe"\n    )'
     ' || method.eq_ignore_ascii_case("resources/read") {',
     'N: resources/read also in another ASCII case on the `uri` branch (review round 3, T3-2,'
     ' X-8)', 'killed'),
    ('N-17', 'review', 'N', 'M',
     '"resources/read" | "resources/subscribe" | "resources/unsubscribe"',
     '"resources/read" | "resources/read " | "resources/subscribe" | "resources/unsubscribe"',
     'N: resources/read with a trailing space added to the `uri` methods (review round 3, T3-2,'
     ' X-13)', 'killed'),
    ('N-18', 'review', 'N', 'M', 'value_get(params, key)?.as_str().map(|name| name.to_owned())',
     'value_get(params, key)?.as_str().map(|name| if name.trim() == name {'
     ' name.to_lowercase() } else { name.to_owned() })',
     'N: the name lowered unless it has a space at an end (translation follow-up review, TF-1,'
     ' Y-11)', 'killed'),
    ('N-19', 'review', 'N', 'M', 'value_get(params, key)?.as_str().map(|name| name.to_owned())',
     'value_get(params, key)?.as_str().map(|name| if prim::all_tchar(name) {'
     ' name.to_ascii_lowercase() } else { name.to_owned() })',
     'N: a token-like name ASCII-lowered (translation follow-up review, TF-1, Y-12)', 'killed'),
    ('N-20', 'review', 'N', 'M', 'value_get(params, key)?.as_str().map(|name| name.to_owned())',
     'value_get(params, key)?.as_str().map(|name| { let mut c = name.chars(); match c.next() {'
     ' Some(f) => f.to_lowercase().chain(c).collect::<String>(), None => String::new() } })',
     'N: the first character of the name lowered (second translation follow-up review, TG-1,'
     ' Z-1)', 'killed'),
    ('N-21', 'review', 'N', 'M', 'value_get(params, key)?.as_str().map(|name| name.to_owned())',
     'value_get(params, key)?.as_str().map(|name| if name.starts_with(|c: char|'
     ' c.is_ascii_uppercase()) { name.to_ascii_lowercase() } else { name.to_owned() })',
     'N: a name that starts with an ASCII upper-case letter ASCII-lowered (second translation'
     ' follow-up review, TG-1, Z-2)', 'killed'),
    ('N-22', 'review', 'N', 'M', 'value_get(params, key)?.as_str().map(|name| name.to_owned())',
     'value_get(params, key)?.as_str().map(|name| if name.trim() != name {'
     ' name.to_uppercase() } else { name.to_owned() })',
     'N: a name with a space at an end upper-cased (second translation follow-up review, TG-1,'
     ' Z-3)', 'killed'),
    # value_get, hunk G.
    ('G-1', 'worker', 'G', 'M', 'Some(map) => map.get(key),\n        None => None,',
     'Some(map) => map.get(key),\n        None => Some(value),',
     'G: a value that is not an object is its own member', 'killed'),
    ('G-2', 'worker', 'G', 'M', 'Some(map) => map.get(key),\n',
     'Some(map) => map.get(&key.to_ascii_lowercase()),\n',
     'G: the key lowered before the lookup', 'killed'),
    ('G-3', 'review', 'G', 'M', 'Some(map) => map.get(key),\n',
     'Some(map) => map.get(key.trim()),\n',
     'G: the key trimmed before the lookup (review B-G1)', 'killed'),
    # PA09 primitive_to_string, hunk P.
    ('P-1', 'worker', 'P', 'M', 'Some(prim::bool_to_string(b))', 'Some(prim::bool_to_string(!b))',
     'P: the boolean text negated', 'killed'),
    ('P-2', 'worker', 'P', 'M', '        Some(s.to_owned())\n',
     '        Some(s.chars().rev().collect())\n',
     'P: the string reversed', 'killed'),
    ('P-3', 'worker', 'P', 'M', '        let n = value.as_number()?;\n',
     '        let Some(n) = value.as_number() else {\n            return Some(String::new());\n'
     '        };\n',
     'P: null, arrays and objects give the empty string', 'killed'),
    ('P-4', 'worker', 'P', 'M', '} else if let Some(b) = value.as_bool() {',
     '} else if let Some(b) = value.as_bool().filter(|b| *b) {',
     'P: false not converted', 'killed'),
    ('P-7', 'review', 'P', 'M', '        Some(s.to_owned())\n',
     '        Some(s.trim().to_owned())\n',
     'P: a string trimmed (review B-P1 = RA-P7)', 'killed'),
    ('P-8', 'review', 'P', 'M', '        Some(s.to_owned())\n',
     '        Some(s.to_lowercase())\n',
     'P: a string lowered (review round 3, T3-1, a1 = b1)', 'killed'),
    ('P-9', 'review', 'P', 'M', '        Some(s.to_owned())\n',
     '        Some(if s.trim() == s { s.to_lowercase() } else { s.to_owned() })\n',
     'P: the string lowered unless it has a space at an end (translation follow-up review, TF-1,'
     ' Y-15)', 'killed'),
    ('P-10', 'review', 'P', 'M', '        Some(s.to_owned())\n',
     '        Some({ let mut c = s.chars(); match c.next() { Some(f) =>'
     ' f.to_lowercase().chain(c).collect::<String>(), None => String::new() } })\n',
     'P: the first character of the string lowered (second translation follow-up review, TG-1,'
     ' Z-4)', 'killed'),
    ('P-11', 'review', 'P', 'M', '        Some(s.to_owned())\n',
     '        Some(if s.trim() != s { s.to_uppercase() } else { s.to_owned() })\n',
     'P: a string with a space at an end upper-cased (second translation follow-up review, TG-1,'
     ' Z-5)', 'killed'),
    ('P-5', 'worker', 'prim', 'M', '        b.to_string()\n', '        (b as u8).to_string()\n',
     'prim::bool_to_string (P): 1 and 0', 'killed'),
    ('P-6', 'worker', 'prim', 'M', '        n.to_string()\n',
     '        n.as_f64().unwrap_or(0.0).to_string()\n',
     'prim::number_to_string (P): the text of the f64 value', 'killed'),
    # PA02, PA03 property_annotations and collect_property_annotations, hunk C.
    ('C-1', 'worker', 'C', 'M',
     '        push_property_annotation(path, schema, out);\n'
     '        collect_property_annotations(value_get(schema, "properties"), path, out);',
     '        collect_property_annotations(value_get(schema, "properties"), path, out);\n'
     '        push_property_annotation(path, schema, out);',
     'C: the annotation pushed after the nested ones', 'killed'),
    ('C-2', 'worker', 'C', 'M', '        path.pop();\n        collect_property_entries(entries, path, out);',
     '        collect_property_entries(entries, path, out);',
     'C: the name not popped', 'killed'),
    ('C-3', 'worker', 'C', 'M', '        path.pop();\n        collect_property_entries(entries, path, out);',
     '        path.pop();',
     'C: only the first entry of each properties map', 'killed'),
    ('C-4', 'worker', 'C', 'M', 'Some(properties) => properties.as_object(),',
     'Some(properties) => properties.as_object().filter(|map| map.len() > 1),',
     'C: a properties map of one entry skipped', 'killed'),
    ('C-5', 'worker', 'C', 'M', 'if let Some(header) = value_get(schema, "x-mcp-header") {',
     'if let Some(header) = value_get(schema, "x-mcp-header").filter(|h| h.is_string()) {',
     'C: only string annotations collected', 'killed'),
    ('C-6', 'worker', 'C', 'M', '            path: path.to_vec(),\n',
     '            path: path[1..].to_vec(),\n',
     'C: the first name left out of the path', 'killed'),
    ('C-7', 'worker', 'C', 'M',
     'collect_property_annotations(value_get(schema, "properties"), path, out);',
     'collect_property_annotations(value_get(schema, "items"), path, out);',
     'C: nested properties read from `items`', 'killed'),
    ('C-8', 'review', 'C', 'M',
     '        collect_property_annotations(value_get(schema, "properties"), path, out);\n',
     '        if path.len() < 2 {\n'
     '            collect_property_annotations(value_get(schema, "properties"), path, out);\n'
     '        }\n',
     'C: properties chains followed to two levels only (review B-C1)', 'killed'),
    # PA04 param_header_annotations, hunk H.
    ('H-1', 'worker', 'H', 'M', 'Some(header) if !header.is_empty() => {',
     'Some(header) => {',
     'H: an empty header kept', 'killed'),
    ('H-2', 'worker', 'H', 'M',
     '                out.push((annotation.path, header));\n'
     '                push_param_header_annotations(annotations, out);',
     '                push_param_header_annotations(annotations, out);\n'
     '                out.push((annotation.path, header));',
     'H: the pairs in reverse order', 'killed'),
    ('H-3', 'worker', 'H', 'M', '            _ => push_param_header_annotations(annotations, out),',
     '            _ => {}',
     'H: the scan stops at the first annotation left out', 'killed'),
    ('H-4', 'worker', 'H', 'M', 'Some(header) if !header.is_empty() => {',
     "Some(header) if !header.is_empty() && !header.contains(' ') => {",
     'H: a header with a space left out', 'killed'),
    ('H-5', 'review', 'H', 'M', 'Some(header) if !header.is_empty() => {',
     'Some(header) if !header.is_empty() && annotation.path.len() <= 2 => {',
     'H: annotations deeper than two levels left out (review B-H1)', 'killed'),
    ('H-6', 'review', 'H', 'M', 'Some(header) if !header.is_empty() => {',
     'Some(header) if !header.trim().is_empty() => {',
     'H: a header of spaces only left out (review RA-H5)', 'killed'),
    # PA10 value_at, hunk V.
    ('V-1', 'worker', 'V', 'M',
     '            Some(value) => value_at_keys(value, keys),\n            None => None,',
     '            Some(value) => value_at_keys(value, keys),\n            None => Some(value),',
     'V: a missing step keeps the current value', 'killed'),
    ('V-2', 'worker', 'V', 'M', '        None => Some(value),\n', '        None => None,\n',
     'V: the end of the path gives None', 'killed'),
    ('V-3', 'worker', 'V', 'M', '            Some(value) => value_at_keys(value, keys),',
     '            Some(value) => Some(value),',
     'V: only the first step taken', 'killed'),
    ('V-4', 'worker', 'V', 'M', '    value_at_keys(arguments, path.iter())',
     '    value_at_keys(arguments, path[..path.len().min(2)].iter())',
     'V: at most two steps taken', 'killed'),
    ('V-5', 'review', 'V', 'M', '        Some(key) => match value_get(value, key) {',
     '        Some(key) => match value_get(value, key.trim()) {',
     'V: each key trimmed before the lookup (review RA-V5)', 'killed'),
    # PA01 validate_param_header_annotations, hunk A and its prim functions.
    ('A-1', 'worker', 'A', 'M', '        check_annotation(&annotation, &mut seen)?;\n',
     '        let _ = check_annotation(&annotation, &mut seen);\n',
     'A: every error ignored', 'killed'),
    ('A-2', 'worker', 'A', 'M', 'Some("string" | "integer" | "boolean") => Ok(()),',
     'Some("string" | "boolean") => Ok(()),',
     'A: integer refused', 'killed'),
    ('A-3', 'worker', 'A', 'M', 'Some("string" | "integer" | "boolean") => Ok(()),',
     'Some("string" | "integer" | "boolean" | "number") => Ok(()),',
     'A: number accepted', 'killed'),
    ('A-4', 'worker', 'A', 'M',
     '    if header.is_empty() {\n        return Err(prim::empty_message(&prop));\n    }\n', '',
     'A: the empty check dropped', 'killed'),
    ('A-5', 'worker', 'A', 'M', '    if !prim::all_tchar(header) {', '    if false {',
     'A: the token check dropped', 'killed'),
    ('A-6', 'worker', 'A', 'M', 'if !seen.insert(header.to_ascii_lowercase()) {',
     'if !seen.insert(header.to_owned()) {',
     'A: duplicates compared case-sensitively', 'killed'),
    ('A-7', 'worker', 'A', 'M',
     '    if !seen.insert(header.to_ascii_lowercase()) {\n'
     '        return Err(prim::duplicate_message(&prop, header));\n'
     '    }\n'
     '    let ty = match value_get(annotation.schema, "type") {\n'
     '        Some(ty) => ty.as_str(),\n'
     '        None => None,\n'
     '    };\n'
     '    match ty {\n'
     '        Some("string" | "integer" | "boolean") => Ok(()),\n'
     '        other => Err(prim::type_message(&prop, other)),\n'
     '    }\n',
     '    let ty = match value_get(annotation.schema, "type") {\n'
     '        Some(ty) => ty.as_str(),\n'
     '        None => None,\n'
     '    };\n'
     '    match ty {\n'
     '        Some("string" | "integer" | "boolean") => {}\n'
     '        other => return Err(prim::type_message(&prop, other)),\n'
     '    }\n'
     '    if !seen.insert(header.to_ascii_lowercase()) {\n'
     '        return Err(prim::duplicate_message(&prop, header));\n'
     '    }\n'
     '    Ok(())\n',
     'A: the type checked before the duplicate test', 'killed'),
    ('A-8', 'worker', 'A', 'M', '        Some(ty) => ty.as_str(),\n', '        Some(_) => Some("string"),\n',
     'A: any present type accepted as string', 'killed'),
    ('A-9', 'worker', 'A', 'M', 'check_annotation(&annotation, &mut seen)?;',
     'check_annotation(&annotation, &mut seen.clone())?;',
     'A: each annotation checked against a copy of the set (no header recorded)', 'killed'),
    ('A-10', 'worker', 'A', 'M', '    let Some(header) = annotation.header.as_str() else {',
     '    let Some(header) = annotation.header.as_str().or(Some("x")) else {',
     'A: a non-string annotation read as `x`', 'killed'),
    ('A-11', 'worker', 'prim', 'M', '        path.join(".")\n', '        path.join("/")\n',
     'prim::join_dot (A): the path joined with `/`', 'killed'),
    ('A-12', 'worker', 'prim', 'M', '        header.chars().all(super::is_tchar)\n',
     '        header.chars().any(super::is_tchar)\n',
     'prim::all_tchar (A): one token character suffices', 'killed'),
    ('A-13', 'worker', 'prim', 'M', 'x-mcp-header must be a string")',
     'x-mcp-header must be a String")',
     'prim::not_string_message (A): text changed', 'killed'),
    ('A-14', 'worker', 'prim', 'M', 'x-mcp-header must not be empty")',
     'x-mcp-header must be nonempty")',
     'prim::empty_message (A): text changed', 'killed'),
    ('A-15', 'worker', 'prim', 'M', 'x-mcp-header `{header}` is not a valid HTTP token")',
     'x-mcp-header `{prop}` is not a valid HTTP token")',
     'prim::not_token_message (A): the property instead of the header', 'killed'),
    ('A-16', 'worker', 'prim', 'M', '(case-insensitive)")', '(case insensitive)")',
     'prim::duplicate_message (A): text changed', 'killed'),
    ('A-17', 'worker', 'prim', 'M', '(string/integer/boolean), got {other:?}"',
     '(string/integer/boolean), got {other:#?}"',
     'prim::type_message (A): the alternate Debug form', 'killed'),
    ('A-18', 'worker', 'none', 'M',
     '    if input_schema.contains_key("x-mcp-header") {\n'
     '        return Err("x-mcp-header must annotate a property, not the schema root".to_owned());\n'
     '    }\n', '',
     'none: the root check dropped', 'killed'),
    ('A-19', 'worker', 'none', 'M', '    if has_off_chain_annotation(input_schema, true) {',
     '    if has_off_chain_annotation(input_schema, false) {',
     'none: the root scanned off the chain', 'killed'),
    ('A-20', 'worker', 'A', 'M',
     '    for annotation in property_annotations(input_schema) {\n'
     '        check_annotation(&annotation, &mut seen)?;\n'
     '    }\n'
     '    Ok(())\n',
     '    let mut last = Ok(());\n'
     '    for annotation in property_annotations(input_schema) {\n'
     '        if let Err(e) = check_annotation(&annotation, &mut seen) {\n'
     '            last = Err(e);\n'
     '        }\n'
     '    }\n'
     '    last\n',
     'A: the last error returned instead of the first', 'killed'),
    ('A-21', 'review', 'A', 'M', 'Some("string" | "integer" | "boolean") => Ok(()),',
     'Some("string" | "integer" | "boolean" | "null") => Ok(()),',
     'A: null accepted (review B-A1)', 'killed'),
    ('A-22', 'review', 'A', 'M', '    if !prim::all_tchar(header) {',
     '    if !prim::all_tchar(header.trim()) {',
     'A: the token test on the trimmed header (review RA-A21)', 'killed'),
    # PA05-PA07, the off-chain scan, hunk O.
    ('O-1', 'worker', 'O', 'M', '            }) || entries_have_off_chain_annotation(entries, on_chain)',
     '            })',
     'O: only the first entry of a schema scanned', 'killed'),
    ('O-2', 'worker', 'O', 'M', '            subschema_has_off_chain_annotation(item, false)\n',
     '            subschema_has_off_chain_annotation(item, true)\n',
     'O: array items scanned on the chain', 'killed'),
    ('O-3', 'worker', 'O', 'M',
     '            subschema_has_off_chain_annotation(schema, on_chain)\n                || schemas_have',
     '            subschema_has_off_chain_annotation(schema, on_chain)\n                && schemas_have',
     'O: `||` of schemas_have_off_chain_annotation as `&&`', 'killed'),
    ('O-4', 'worker', 'O', 'M', '"x-mcp-header" => !on_chain,', '"x-mcp-header" => true,',
     'O: every annotation off the chain', 'killed'),
    ('O-5', 'worker', 'O', 'M',
     '"properties" => schema_map_has_off_chain_annotation(value, on_chain),',
     '"properties" => schema_map_has_off_chain_annotation(value, false),',
     'O: `properties` clears the flag', 'killed'),
    ('O-6', 'worker', 'O', 'M',
     '| "patternProperties" => schema_map_has_off_chain_annotation(value, false),',
     '| "patternProperties" => false,',
     'O: the five name-to-schema maps skipped', 'killed'),
    ('O-7', 'worker', 'O', 'M', '"$defs" | "definitions" | "dependencies" | "dependentSchemas"\n',
     '"$defs" | "definitions" | "dependencies"\n',
     'O: dependentSchemas scanned as a schema', 'killed'),
    ('O-8', 'worker', 'O', 'M',
     '"default" | "const" | "enum" | "examples" | "dependentRequired" => false,',
     '"default" | "const" | "enum" | "dependentRequired" => false,',
     'O: examples scanned as a schema', 'killed'),
    ('O-9', 'worker', 'O', 'M', '                _ => subschema_has_off_chain_annotation(value, false),',
     '                _ => false,',
     'O: other keys skipped', 'killed'),
    ('O-10', 'worker', 'O', 'M',
     '        Some(map) => schemas_have_off_chain_annotation(map.values(), on_chain),\n'
     '        None => false,',
     '        Some(map) => schemas_have_off_chain_annotation(map.values(), on_chain),\n'
     '        None => true,',
     'O: a map keyword whose value is not an object counts as annotated', 'killed'),
    ('O-11', 'worker', 'O', 'M', '        items_have_off_chain_annotation(items.iter())\n',
     '        false\n',
     'O: arrays not scanned', 'killed'),
    ('O-12', 'worker', 'O', 'M',
     '    if let Some(schema) = value.as_object() {\n        has_off_chain_annotation(schema, on_chain)',
     '    if let Some(schema) = value.as_object() {\n        has_off_chain_annotation(schema, false)',
     'O: an object subschema always off the chain', 'killed'),
    ('O-13', 'worker', 'O', 'M',
     '            subschema_has_off_chain_annotation(item, false)\n'
     '                || items_have_off_chain_annotation(items)',
     '            subschema_has_off_chain_annotation(item, false)',
     'O: only the first array item scanned', 'killed'),
    ('O-14', 'worker', 'O', 'M',
     '            subschema_has_off_chain_annotation(schema, on_chain)\n'
     '                || schemas_have_off_chain_annotation(schemas, on_chain)',
     '            subschema_has_off_chain_annotation(schema, on_chain)',
     'O: only the first value of a map scanned', 'killed'),
    ('O-15', 'review', 'O', 'M',
     '"default" | "const" | "enum" | "examples" | "dependentRequired" => false,',
     '"default" | "const" | "enum" | "examples" | "dependentRequired" | "$comment" => false,',
     'O: $comment skipped (review B-O2)', 'killed'),
]
