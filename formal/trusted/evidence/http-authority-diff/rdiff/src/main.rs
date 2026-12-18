//! The outcome of the real `http::uri::Authority` for each input line `category hex`: `err KIND`,
//! or `ok HOST_HEX PORT`, as `Diff.lean.in` prints it for the Lean model.

use std::io::{self, BufRead, BufWriter, Write};

use http::uri::Authority;

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn main() -> io::Result<()> {
    let mut out = BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line?;
        let (category, hex) = line.split_once(' ').expect("category hex");
        let text = String::from_utf8(unhex(hex)).expect("UTF-8");
        match Authority::try_from(text.as_str()) {
            // `InvalidUri` shows its kind only through its `Display` text.
            Err(e) => writeln!(out, "{category} {hex} err {}", e.to_string().replace(' ', "-"))?,
            Ok(a) => {
                assert_eq!(a.as_str(), text);
                let host: String = a.host().bytes().map(|b| format!("{b:02x}")).collect();
                let port = a.port_u16().map_or("-".to_owned(), |p| p.to_string());
                writeln!(out, "{category} {hex} ok {host} {port}")?;
            }
        }
    }
    out.flush()
}
