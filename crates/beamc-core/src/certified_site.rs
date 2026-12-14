//! Where the certified build refused a program, for its error message.
//!
//! [`crate::compile_program_certified`] appends the site to two of its refusals:
//! - `CERTIFIED-NO-ON-LOAD`: the module and its `-on_load` function, as `[module M, on_load F/A]`;
//! - the narrow fragment's instruction allowlist: the module, function and instruction, as
//!   `[module M, function F/A, instruction I]`, or `[module M, literal table not empty]`.
//!
//! Diagnostics only. The verdict is `compile_program_with`'s, and nothing here is on an extracted
//! path: it runs after the refusal, decoding the inputs again to find the first module the check
//! that refused would name. It finds the site by the same predicates the checks use
//! (`BeamModule::on_load`; `ssa::program::is_narrow_instr` and the literal-table rule of
//! `first_wide_module`), so the site it names is the one the check stopped at.

use crate::beam::{self, BeamArg, BeamInstr, BeamModule};
use crate::CompileError;
use alloc::string::String;

/// The message of `certified_no_on_load`'s refusal. A copy: the extracted check cannot name this
/// constant. Change both together, or the site silently stops being appended (the tests below
/// fail first).
pub(crate) const ON_LOAD_REFUSED: &str =
    "the certified build refuses a module with an on_load hook";
/// The message of `check_narrow`'s refusal by `first_wide_module`. A copy, kept equal as above.
pub(crate) const OUTSIDE_ALLOWLIST: &str = "instruction outside the certified build's allowlist";

const OP_FUNC_INFO: u16 = 2;

/// `error` with the site of the refusal appended, when it is one of the two this names and a
/// module of `raw_modules` decodes to it; otherwise `error` unchanged.
pub(crate) fn locate(raw_modules: &[&[u8]], error: CompileError) -> CompileError {
    let on_load = error.stage == "certified" && error.message == ON_LOAD_REFUSED;
    let allowlist = error.stage == "ssa_lift" && error.message == OUTSIDE_ALLOWLIST;
    if !on_load && !allowlist {
        return error;
    }
    let mut site = String::new();
    let mut i = 0;
    while site.is_empty() && i < raw_modules.len() {
        if let Ok(m) = beam::decode_module(raw_modules[i]) {
            if on_load {
                on_load_site(&m, &mut site);
            } else {
                allowlist_site(&m, &mut site);
            }
        }
        i += 1;
    }
    if site.is_empty() {
        return error;
    }
    let mut message = error.message;
    message.push_str(" [");
    message.push_str(&site);
    message.push(']');
    CompileError::new(error.stage, message)
}

/// `module M, on_load F/A` when `m` has an `-on_load` function.
fn on_load_site(m: &BeamModule, site: &mut String) {
    if let Some((f, a)) = m.on_load {
        site.push_str("module ");
        site.push_str(&m.name);
        site.push_str(", on_load ");
        push_fa(m, f, u64::from(a), site);
    }
}

/// The first place in `m` that `first_wide_module` refuses, if any.
fn allowlist_site(m: &BeamModule, site: &mut String) {
    if !m.literals.is_empty() {
        site.push_str("module ");
        site.push_str(&m.name);
        site.push_str(", literal table not empty");
        return;
    }
    // The function an instruction is in: its `func_info` precedes it.
    let mut function: Option<&BeamInstr> = None;
    let mut j = 0;
    while site.is_empty() && j < m.code.len() {
        let ins = &m.code[j];
        if ins.opcode == OP_FUNC_INFO {
            function = Some(ins);
        }
        if !crate::ssa::program::is_narrow_instr(ins) {
            site.push_str("module ");
            site.push_str(&m.name);
            if let Some(info) = function {
                if let [_, BeamArg::Atom(f), BeamArg::Unsigned(a)] = info.args.as_slice() {
                    site.push_str(", function ");
                    push_fa(m, *f, *a, site);
                }
            }
            site.push_str(", instruction ");
            match beam::opcodes::OPCODES.get(usize::from(ins.opcode)) {
                Some(op) => site.push_str(op.name),
                None => {
                    site.push_str("opcode ");
                    beam::reader::push_u64(site, u64::from(ins.opcode));
                }
            }
        }
        j += 1;
    }
}

/// `F/A`, with `F` the 0-based atom index of `m`'s atom table.
fn push_fa(m: &BeamModule, f: u32, a: u64, site: &mut String) {
    match m.atoms.get(f as usize) {
        Some(name) => site.push_str(name),
        None => site.push('?'),
    }
    site.push('/');
    beam::reader::push_u64(site, a);
}

#[cfg(test)]
mod tests {
    use crate::{compile_program_certified, witness::ProgramWitness, Target};
    use alloc::string::String;

    fn refusal(raw: &[u8]) -> String {
        match compile_program_certified(&[raw], Target::LinuxX86_64, &ProgramWitness::default()) {
            Err(e) => e.message,
            Ok(_) => panic!("the certified build must refuse this module"),
        }
    }

    /// The on_load refusal names the module and its `-on_load` function.
    #[test]
    fn the_on_load_refusal_names_the_module_and_the_hook() {
        let message = refusal(include_bytes!("../tests/fixtures/on_load_code.beam"));
        assert!(message.starts_with(super::ON_LOAD_REFUSED), "{message}");
        assert!(
            message.contains("[module on_load_code, on_load "),
            "{message}"
        );
        assert!(message.ends_with("/0]"), "{message}");
    }

    /// With an empty literal table, the site of an instruction outside the allowlist names the
    /// function it is in (its `func_info`) and the instruction.
    #[test]
    fn an_instruction_site_names_its_function() {
        let mut m = crate::beam::decode_module(include_bytes!("../tests/fixtures/features.beam"))
            .expect("decodes");
        m.literals.clear();
        let mut site = String::new();
        super::allowlist_site(&m, &mut site);
        assert!(site.starts_with("module features, function "), "{site}");
        let rest = &site["module features, function ".len()..];
        let (fa, instruction) = rest.split_once(", instruction ").expect("an instruction");
        let (f, a) = fa.rsplit_once('/').expect("F/A");
        assert!(
            !f.is_empty() && f != "?" && a.parse::<u32>().is_ok(),
            "{site}"
        );
        assert!(
            !instruction.is_empty() && !instruction.starts_with("opcode "),
            "{site}"
        );
    }

    /// The allowlist refusal names the module, the function and the instruction.
    #[test]
    fn the_allowlist_refusal_names_the_site() {
        let message = refusal(include_bytes!("../tests/fixtures/features.beam"));
        assert!(message.starts_with(super::OUTSIDE_ALLOWLIST), "{message}");
        assert!(message.contains("[module features, "), "{message}");
        assert!(
            message.contains(", function ") && message.contains(", instruction ")
                || message.contains("literal table not empty"),
            "{message}"
        );
    }
}
