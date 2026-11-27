//! Text formatting helpers that mirror the reference tool's literal output.

use std::fmt::Write;

/// Hex digits of a possibly negative value, with a leading `-` for negatives.
pub fn signed_hex(value: i64) -> String {
    if value < 0 {
        format!("-{:X}", value.unsigned_abs())
    } else {
        format!("{value:X}")
    }
}

/// A double-quoted string literal using only printable ASCII; everything else becomes an escape
/// (`\uXXXX`, with UTF-16 surrogate pairs above the BMP).
pub fn ascii_string_literal(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0c}' => out.push_str("\\f"),
            ' '..='~' => out.push(c),
            _ => {
                for unit in c.encode_utf16(&mut [0; 2]) {
                    let _ = write!(out, "\\u{unit:04x}");
                }
            }
        }
    }
    out.push('"');
    out
}

/// A Python-style bytes literal, e.g. `b'abc\x00'`.
pub fn bytes_literal(data: &[u8]) -> String {
    let quote = if data.contains(&b'\'') && !data.contains(&b'"') { b'"' } else { b'\'' };
    let mut out = String::with_capacity(data.len() + 3);
    out.push('b');
    out.push(quote as char);
    for &byte in data {
        match byte {
            b'\\' => out.push_str("\\\\"),
            _ if byte == quote => {
                out.push('\\');
                out.push(byte as char);
            }
            b'\t' => out.push_str("\\t"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            0x20..=0x7e => out.push(byte as char),
            _ => {
                let _ = write!(out, "\\x{byte:02x}");
            }
        }
    }
    out.push(quote as char);
    out
}

/// Comma-separated `0x..` values.
pub fn hex_list(values: &[u64]) -> String {
    values.iter().map(|v| format!("{v:#x}")).collect::<Vec<_>>().join(", ")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escapes_non_ascii_text() {
        let expected = concat!(r#""a\"b\\\n"#, r"\u007f", r"\u00e9", r"\ud83d\ude00", r#"""#);
        assert_eq!(ascii_string_literal("a\"b\\\n\u{7f}\u{e9}\u{1f600}"), expected);
    }

    #[test]
    fn formats_bytes_like_python() {
        assert_eq!(bytes_literal(b"it's\x00"), r#"b"it's\x00""#);
        assert_eq!(bytes_literal(b"'\""), r#"b'\'"'"#);
    }

    #[test]
    fn formats_negative_hex() {
        assert_eq!(signed_hex(-5), "-5");
        assert_eq!(signed_hex(255), "FF");
    }
}
