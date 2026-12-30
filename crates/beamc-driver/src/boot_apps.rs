//! The applications an OTP boot script loads, and the `.app` file of each, written from
//! the specification the script carries.
//!
//! `systools` copies every application's `.app` specification into the script. An executable whose
//! entry is `init:boot/1` claims its own tree as the OTP root, and the stock code server
//! lists `$ROOT/lib` in interactive mode, so each of these applications must have its
//! directory there even when no `.app` file was found beside the inputs.

use beamc_core::beam::etf::{EtfNode, EtfTerm};

use crate::treeshake::decode_boot;

/// An application a boot script loads.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BootApp {
    pub name: String,
    /// `vsn` of its specification, when that is a string.
    pub vsn: Option<String>,
    /// `{application, Name, Props}.` as a `.app` file holds it.
    pub app_file: String,
}

impl BootApp {
    /// Its directory under `lib/`: `<app>-<vsn>`, as the script's `$ROOT/lib/...` paths.
    pub fn lib_dir(&self) -> String {
        match &self.vsn {
            Some(vsn) => format!("{}-{vsn}", self.name),
            None => self.name.clone(),
        }
    }
}

/// What the release tree must hold for a boot script.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct BootScript {
    /// The applications it loads, in its order, each once.
    pub apps: Vec<BootApp>,
    /// The `<dir>` of each `$ROOT/lib/<dir>/ebin` its `{path, ...}` instructions name.
    pub lib_dirs: Vec<String>,
}

/// The applications the boot script `raw` loads and the library directories it names.
///
/// A specification is the argument `{application, App, Props}` of an MFA the script
/// calls: `{apply, {application, load, [Spec]}}` for most applications, and
/// `{kernelProcess, application_controller, {application_controller, start, [Spec]}}`
/// for `kernel`.
pub fn boot_script(raw: &[u8]) -> Result<BootScript, String> {
    let term = decode_boot(raw).map_err(|e| e.message)?;
    let t = &term;
    let elems = |node: u32| match &t.nodes[node as usize] {
        EtfNode::Tuple(elems) => Some(elems.as_slice()),
        _ => None,
    };
    let atom = |node: u32| match &t.nodes[node as usize] {
        EtfNode::Atom(name) => Some(name.as_str()),
        _ => None,
    };
    let script = elems(t.root)
        .filter(|e| e.len() == 3 && atom(e[0]) == Some("script"))
        .ok_or("not an OTP boot script: no {script, Name, Instructions}")?;
    let mut out = BootScript::default();
    for instruction in list(t, script[2]).ok_or("boot script instructions are not a list")? {
        let call = match elems(instruction) {
            Some(&[tag, call]) if atom(tag) == Some("apply") => call,
            Some(&[tag, _, call]) if atom(tag) == Some("kernelProcess") => call,
            Some(&[tag, paths]) if atom(tag) == Some("path") => {
                for path in list(t, paths).unwrap_or_default() {
                    let dir = charlist(t, path).and_then(|path| {
                        let dir = path.strip_prefix("$ROOT/lib/")?.strip_suffix("/ebin")?;
                        (!dir.is_empty() && !dir.contains('/')).then(|| dir.to_owned())
                    });
                    if let Some(dir) = dir.filter(|dir| !out.lib_dirs.contains(dir)) {
                        out.lib_dirs.push(dir);
                    }
                }
                continue;
            }
            _ => continue,
        };
        let Some(&[_, _, args]) = elems(call) else {
            continue;
        };
        for spec in list(t, args).unwrap_or_default() {
            let Some(&[tag, name, props]) = elems(spec) else {
                continue;
            };
            let (Some("application"), Some(name)) = (atom(tag), atom(name)) else {
                continue;
            };
            if out.apps.iter().any(|app| app.name == name) {
                continue;
            }
            let props = list(t, props).ok_or_else(|| {
                format!("boot script: the properties of application {name} are not a list")
            })?;
            let vsn = props.iter().find_map(|&prop| {
                let &[key, value] = elems(prop)? else {
                    return None;
                };
                (atom(key) == Some("vsn")).then(|| charlist(t, value)).flatten()
            });
            let text = write_term(t, spec)
                .map_err(|e| format!("boot script: application {name}: {e}"))?;
            out.apps.push(BootApp { name: name.to_owned(), vsn, app_file: format!("{text}.\n") });
        }
    }
    Ok(out)
}

/// The elements of the proper list `node`.
fn list(t: &EtfTerm, mut node: u32) -> Option<Vec<u32>> {
    let mut out = Vec::new();
    loop {
        match &t.nodes[node as usize] {
            EtfNode::Nil => return Some(out),
            EtfNode::Cons { head, tail } => {
                out.push(*head);
                node = *tail;
            }
            _ => return None,
        }
    }
}

/// The string `node` is, when it is a proper list of Unicode code points.
fn charlist(t: &EtfTerm, node: u32) -> Option<String> {
    list(t, node)?
        .into_iter()
        .map(|c| match t.nodes[c as usize] {
            EtfNode::Int(c) => u32::try_from(c).ok().and_then(char::from_u32),
            _ => None,
        })
        .collect()
}

/// Erlang's reserved words, which must be quoted as atoms.
const RESERVED: &[&str] = &[
    "after", "and", "andalso", "band", "begin", "bnot", "bor", "bsl", "bsr", "bxor", "case",
    "catch", "cond", "div", "else", "end", "fun", "if", "let", "maybe", "not", "of", "or",
    "orelse", "receive", "rem", "try", "when", "xor",
];

fn write_atom(out: &mut String, name: &str) {
    let mut chars = name.chars();
    let plain = chars.next().is_some_and(|c| c.is_ascii_lowercase())
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '@')
        && !RESERVED.contains(&name);
    if plain {
        out.push_str(name);
    } else {
        write_quoted(out, name, '\'');
    }
}

fn write_quoted(out: &mut String, text: &str, quote: char) {
    out.push(quote);
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                out.push_str(&format!("\\x{{{:X}}}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push(quote);
}

/// Decimal digits of a little-endian magnitude.
fn decimal(magnitude_le: &[u8]) -> String {
    let mut limbs: Vec<u8> = magnitude_le.iter().rev().copied().collect();
    let mut digits = Vec::new();
    while limbs.iter().any(|&b| b != 0) {
        let mut rem = 0u32;
        for b in &mut limbs {
            let cur = (rem << 8) | u32::from(*b);
            *b = (cur / 10) as u8;
            rem = cur % 10;
        }
        digits.push(b'0' + rem as u8);
    }
    if digits.is_empty() {
        digits.push(b'0');
    }
    digits.reverse();
    String::from_utf8(digits).unwrap()
}

/// `node` as Erlang source text that `file:consult/1` reads back as the same term.
/// Iterative: the term comes from an input file.
fn write_term(t: &EtfTerm, node: u32) -> Result<String, String> {
    enum Work {
        Term(u32),
        Text(&'static str),
    }
    let mut out = String::new();
    let mut work = vec![Work::Term(node)];
    // Push `items` separated by `,` so that they come out in order.
    fn items(work: &mut Vec<Work>, items: &[u32], sep: &'static str) {
        for (i, &item) in items.iter().enumerate().rev() {
            work.push(Work::Term(item));
            if i > 0 {
                work.push(Work::Text(sep));
            }
        }
    }
    while let Some(next) = work.pop() {
        let node = match next {
            Work::Text(text) => {
                out.push_str(text);
                continue;
            }
            Work::Term(node) => node,
        };
        match &t.nodes[node as usize] {
            EtfNode::Int(i) => out.push_str(&i.to_string()),
            EtfNode::BigInt { negative, magnitude_le } => {
                if *negative {
                    out.push('-');
                }
                out.push_str(&decimal(magnitude_le));
            }
            EtfNode::Atom(name) => write_atom(&mut out, name),
            EtfNode::Nil => out.push_str("[]"),
            EtfNode::FloatBits(bits) => {
                let text = format!("{:?}", f64::from_bits(*bits));
                // Erlang needs a fraction before an exponent: `1.0e300`, not `1e300`.
                match text.split_once('e') {
                    Some((mantissa, exp)) if !mantissa.contains('.') => {
                        out.push_str(&format!("{mantissa}.0e{exp}"));
                    }
                    _ => out.push_str(&text),
                }
            }
            EtfNode::Tuple(elems) => {
                out.push('{');
                work.push(Work::Text("}"));
                items(&mut work, elems, ",");
            }
            EtfNode::Cons { .. } => {
                if let Some(text) = charlist(t, node).filter(|s| !s.is_empty()) {
                    write_quoted(&mut out, &text, '"');
                    continue;
                }
                // Elements up to a tail that is not a cons cell.
                let mut elems = Vec::new();
                let mut rest = node;
                while let EtfNode::Cons { head, tail } = &t.nodes[rest as usize] {
                    elems.push(*head);
                    rest = *tail;
                }
                out.push('[');
                work.push(Work::Text("]"));
                if !matches!(t.nodes[rest as usize], EtfNode::Nil) {
                    work.push(Work::Term(rest));
                    work.push(Work::Text("|"));
                }
                items(&mut work, &elems, ",");
            }
            EtfNode::Binary { bytes, bit_size } => {
                out.push_str("<<");
                let whole = (*bit_size / 8) as usize;
                let tail_bits = (*bit_size % 8) as u32;
                let mut parts: Vec<String> = bytes[..whole].iter().map(u8::to_string).collect();
                if tail_bits != 0 {
                    // The last byte's high bits are the value.
                    parts.push(format!("{}:{tail_bits}", bytes[whole] >> (8 - tail_bits)));
                }
                out.push_str(&parts.join(","));
                out.push_str(">>");
            }
            EtfNode::Map { keys, values } => {
                out.push_str("#{");
                work.push(Work::Text("}"));
                for (i, (&key, &value)) in keys.iter().zip(values).enumerate().rev() {
                    work.push(Work::Term(value));
                    work.push(Work::Text("=>"));
                    work.push(Work::Term(key));
                    if i > 0 {
                        work.push(Work::Text(","));
                    }
                }
            }
            EtfNode::Export { .. } | EtfNode::NativeRecord { .. } => {
                return Err("its specification holds a term a .app file cannot hold".into());
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `{script, {"t", "1"}, Instructions}` in ETF, the instructions given as ETF terms.
    fn script(instructions: &[Vec<u8>]) -> Vec<u8> {
        let mut out = vec![131, 104, 3];
        out.extend(atom("script"));
        out.extend([104, 2]);
        out.extend(string("t"));
        out.extend(string("1"));
        out.push(108);
        out.extend((instructions.len() as u32).to_be_bytes());
        for i in instructions {
            out.extend(i);
        }
        out.push(106);
        out
    }

    fn atom(name: &str) -> Vec<u8> {
        let mut out = vec![119, name.len() as u8];
        out.extend(name.as_bytes());
        out
    }

    fn string(text: &str) -> Vec<u8> {
        let mut out = vec![107];
        out.extend((text.len() as u16).to_be_bytes());
        out.extend(text.as_bytes());
        out
    }

    fn tuple(elems: &[Vec<u8>]) -> Vec<u8> {
        let mut out = vec![104, elems.len() as u8];
        for e in elems {
            out.extend(e);
        }
        out
    }

    fn list_of(elems: &[Vec<u8>]) -> Vec<u8> {
        if elems.is_empty() {
            return vec![106];
        }
        let mut out = vec![108];
        out.extend((elems.len() as u32).to_be_bytes());
        for e in elems {
            out.extend(e);
        }
        out.push(106);
        out
    }

    fn load(app: &str, props: &[Vec<u8>]) -> Vec<u8> {
        tuple(&[
            atom("apply"),
            tuple(&[
                atom("application"),
                atom("load"),
                list_of(&[tuple(&[atom("application"), atom(app), list_of(props)])]),
            ]),
        ])
    }

    #[test]
    fn apps_and_their_app_files_come_from_the_load_instructions() {
        let props = [
            tuple(&[atom("description"), string("A \"quoted\" app\n")]),
            tuple(&[atom("vsn"), string("11.0.4")]),
            tuple(&[atom("modules"), list_of(&[atom("kernel"), atom("Weird-Name"), atom("end")])]),
            tuple(&[atom("env"), list_of(&[tuple(&[atom("k"), vec![110, 1, 1, 5], vec![70, 63, 240, 0, 0, 0, 0, 0, 0]])])]),
            tuple(&[atom("bin"), vec![77, 0, 0, 0, 2, 4, 0xAB, 0xC0]]),
            tuple(&[atom("deps"), list_of(&[])]),
        ];
        let kernel_process = tuple(&[
            atom("kernelProcess"),
            atom("application_controller"),
            tuple(&[
                atom("application_controller"),
                atom("start"),
                list_of(&[tuple(&[atom("application"), atom("kernel"), list_of(&props)])]),
            ]),
        ]);
        let raw = script(&[
            tuple(&[atom("preLoaded"), list_of(&[atom("init")])]),
            tuple(&[atom("path"), list_of(&[string("$ROOT/lib/kernel-11.0.4/ebin"), string("/abs/ebin")])]),
            kernel_process,
            load("noversion", &[]),
            load("noversion", &[tuple(&[atom("vsn"), string("2")])]),
            tuple(&[atom("path"), list_of(&[string("$ROOT/lib/noversion/ebin"), string("$ROOT/lib/kernel-11.0.4/ebin")])]),
        ]);
        let BootScript { apps, lib_dirs } = boot_script(&raw).unwrap();
        assert_eq!(lib_dirs, ["kernel-11.0.4", "noversion"]);
        assert_eq!(apps.len(), 2);
        assert_eq!(apps[0].name, "kernel");
        assert_eq!(apps[0].vsn.as_deref(), Some("11.0.4"));
        assert_eq!(apps[0].lib_dir(), "kernel-11.0.4");
        assert_eq!(
            apps[0].app_file,
            "{application,kernel,[{description,\"A \\\"quoted\\\" app\\n\"},{vsn,\"11.0.4\"},\
             {modules,[kernel,'Weird-Name','end']},{env,[{k,-5,1.0}]},{bin,<<171,12:4>>},{deps,[]}]}.\n"
        );
        assert_eq!(apps[1].lib_dir(), "noversion");
        assert_eq!(apps[1].app_file, "{application,noversion,[]}.\n");
    }

    #[test]
    fn not_a_script_is_an_error() {
        assert!(boot_script(b"clean").is_err());
        let mut raw = vec![131];
        raw.extend(atom("script"));
        assert!(boot_script(&raw).is_err());
    }

    #[test]
    fn big_integers_are_written_in_decimal() {
        assert_eq!(decimal(&[0, 0, 0, 0, 0, 0, 0, 0, 1]), "18446744073709551616");
        assert_eq!(decimal(&[]), "0");
    }
}
