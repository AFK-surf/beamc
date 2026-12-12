//! Metadata shared by the sequential core and parallel driver pipelines.

use alloc::string::String;
use alloc::vec::Vec;
use core::mem::offset_of;

use crate::abi::SYM_EXPORT_TABLE;
use crate::abi_names::tables::{
    LocalFunEntry, ModuleReflectionEntry, TableHeader, CODE_EXPORT_LOCAL_FUNS,
    CODE_EXPORT_REFLECTION,
};
use crate::beam::BeamModule;
use crate::beam_md5::module_digest;
use crate::encode::CompiledProgram;
use crate::mach::PhysMachProgram;
use crate::CompileError;

pub struct ModuleReflection {
    name: String,
    attributes: Vec<u8>,
    compile: Vec<u8>,
    md5: [u8; 16],
    funs: Vec<OriginalFun>,
}

struct OriginalFun {
    name: String,
    arity: u32,
    num_free: u32,
    old_index: u32,
    new_index: u32,
    old_uniq: u32,
}

impl ModuleReflection {
    /// Preserve the original metadata before the lifted program discards BEAM chunks:
    /// `beam::take_reflection_chunks`, then `from_parts`.
    pub fn from_module(module: &mut BeamModule, original: &[u8]) -> Self {
        let (attributes, compile) = crate::beam::take_reflection_chunks(module);
        Self::from_parts(module, attributes, compile, original)
    }

    /// The reflection of `module` given its `Attr` / `CInf` chunks, already taken out of it
    /// (`beam::take_reflection_chunks`). Reads the module only.
    pub fn from_parts(module: &BeamModule, attributes: Vec<u8>, compile: Vec<u8>, original: &[u8]) -> Self {
        let mut funs = Vec::with_capacity(module.funs.len());
        for (position, entry) in module.funs.iter().enumerate() {
            funs.push(OriginalFun {
                name: module.atoms[entry.fun_atom as usize].clone(),
                arity: entry.arity,
                num_free: entry.num_free,
                old_index: position as u32,
                new_index: entry.index,
                old_uniq: entry.old_uniq,
            });
        }
        funs.sort_unstable_by(|a, b| (&a.name, a.arity).cmp(&(&b.name, b.arity)));
        Self {
            name: module.name.clone(),
            attributes,
            compile,
            // Some compiler-only fixtures omit the BEAM import or export chunk.
            md5: module_digest(original).unwrap_or_default(),
            funs,
        }
    }

    fn fun_entries(&self, name: &str, arity: u16) -> &[OriginalFun] {
        let key = (name, u32::from(arity));
        let first = self.funs.partition_point(|fun| (fun.name.as_str(), fun.arity) < key);
        let matching = &self.funs[first..];
        let count = matching.partition_point(|fun| (fun.name.as_str(), fun.arity) == key);
        &matching[..count]
    }
}

pub(crate) fn retain_fun_entries(
    program: &PhysMachProgram,
    modules: &[ModuleReflection],
    needed: &mut [bool],
) {
    let mut modules: Vec<&ModuleReflection> = modules.iter().filter(|m| !m.funs.is_empty()).collect();
    modules.sort_unstable_by(|left, right| left.name.cmp(&right.name));
    for (func, keep) in program.functions.iter().zip(needed) {
        if !*keep {
            let module = &program.atom_table[func.mod_atom as usize];
            if let Ok(index) = modules.binary_search_by(|info| info.name.cmp(module)) {
                let name = &program.atom_table[func.fun_atom as usize];
                *keep = !modules[index].fun_entries(name, func.arity).is_empty();
            }
        }
    }
}

/// Return `FuncId`s of functions whose `(module, name, arity)` appears in any module's
/// original `FunT` chunk, so interprocedural analyses treat them as externally callable
/// (e.g. via `CODE_EXPORT_LOCAL_FUNS` / `NEW_FUN_EXT` even if V3 DCE removed the last `MakeFun`).
pub fn reflected_fun_ids_for_low(
    program: &crate::lower_rt::LowProgram,
    modules: &[ModuleReflection],
) -> Vec<crate::ssa::FuncId> {
    let mut mods: Vec<&ModuleReflection> =
        modules.iter().filter(|m| !m.funs.is_empty()).collect();
    mods.sort_unstable_by(|left, right| left.name.cmp(&right.name));
    let mut out = Vec::new();
    let mut i = 0;
    while i < program.functions.len() {
        let func = &program.functions[i].ssa;
        let module = &program.atom_table[func.mod_atom as usize];
        if let Ok(index) = mods.binary_search_by(|info| info.name.cmp(module)) {
            let name = &program.atom_table[func.fun_atom as usize];
            if !mods[index].fun_entries(name, func.arity).is_empty() {
                out.push(func.id);
            }
        }
        i += 1;
    }
    out
}

/// Same as [`reflected_fun_ids_for_low`], operating on an `SsaProgram` before V4 lowering.
pub fn reflected_fun_ids_for_ssa(
    program: &crate::ssa::SsaProgram,
    modules: &[ModuleReflection],
) -> Vec<crate::ssa::FuncId> {
    let mut mods: Vec<&ModuleReflection> =
        modules.iter().filter(|m| !m.funs.is_empty()).collect();
    mods.sort_unstable_by(|left, right| left.name.cmp(&right.name));
    let mut out = Vec::new();
    let mut i = 0;
    while i < program.functions.len() {
        let func = &program.functions[i];
        let module = &program.atom_table[func.mod_atom as usize];
        if let Ok(index) = mods.binary_search_by(|info| info.name.cmp(module)) {
            let name = &program.atom_table[func.fun_atom as usize];
            if !mods[index].fun_entries(name, func.arity).is_empty() {
                out.push(func.id);
            }
        }
        i += 1;
    }
    out
}

fn linked_funs(program: &CompiledProgram, modules: &[ModuleReflection]) -> Vec<LocalFunEntry> {
    let mut rows = Vec::new();
    for func in &program.funcs {
        if func.xentry == 0 {
            continue;
        }
        let module = &program.atom_table[func.mod_atom as usize];
        let Ok(index) = modules.binary_search_by(|info| info.name.cmp(module)) else {
            continue;
        };
        let name = &program.atom_table[func.fun_atom as usize];
        for fun in modules[index].fun_entries(name, func.arity) {
            rows.push(LocalFunEntry {
                xentry: func.xentry,
                num_free: fun.num_free,
                mod_atom: func.mod_atom,
                fun_atom: func.fun_atom,
                old_index: fun.old_index,
                new_index: fun.new_index,
                old_uniq: fun.old_uniq,
            });
        }
    }
    rows.sort_unstable_by_key(LocalFunEntry::key);
    rows
}

/// Records the atoms of an embedded ETF payload: the runtime makes them when the program
/// reads its reflection back. A payload that does not decode is conservatively taken to
/// name every BIF family's module.
fn record_atoms(etf: &[u8], out: &mut Vec<String>) {
    if etf.is_empty() {
        return;
    }
    match crate::beam::etf::decode_etf(etf) {
        Ok(term) => {
            for node in &term.nodes {
                if let crate::beam::etf::EtfNode::Atom(name) = node {
                    out.push(name.clone());
                }
            }
        }
        Err(_) => {
            for family in crate::abi_names::bif_family::FAMILIES {
                out.push(String::from(family.module));
            }
        }
    }
}

fn error(msg: &str) -> CompileError {
    CompileError::new("module reflection", msg.into())
}

fn len32(len: usize) -> Result<u32, CompileError> {
    u32::try_from(len).map_err(|_| error("reflection table is too large"))
}

/// Byte offset of the export header's `extra` word, which `link_reflection` rewrites.
const EXPORT_EXTRA: usize = 4;
const _: () = assert!(offset_of!(TableHeader, extra) == EXPORT_EXTRA);

fn export_table_offset(program: &CompiledProgram) -> Result<usize, CompileError> {
    let table = program
        .symbols
        .iter()
        .find(|symbol| symbol.name == SYM_EXPORT_TABLE)
        .ok_or_else(|| error("missing export table"))?;
    Ok(table.offset as usize)
}

fn sort_modules(modules: &mut [ModuleReflection]) {
    modules.sort_unstable_by(|left, right| left.name.cmp(&right.name));
}

fn record_module_atoms(modules: &[ModuleReflection], out: &mut Vec<String>) {
    for module in modules {
        record_atoms(&module.attributes, out);
        record_atoms(&module.compile, out);
    }
}

/// Linked local fun rows of `modules` (sorted by name), rejecting two rows with one key.
fn unique_linked_funs(
    program: &CompiledProgram,
    modules: &[ModuleReflection],
) -> Result<Vec<LocalFunEntry>, CompileError> {
    let funs = linked_funs(program, modules);
    if funs.windows(2).any(|pair| pair[0].key() == pair[1].key()) {
        return Err(error("ambiguous local fun metadata"));
    }
    Ok(funs)
}

/// The reflection table as it follows the export table's 8-aligned end of `.rodata`: header,
/// one row per module in atom order, the concatenated Attr and CInf blobs, then (when `funs`
/// is not empty) the local fun table, 8-aligned relative to the start.
fn reflection_tail(
    atom_table: &[String],
    modules: &[ModuleReflection],
    funs: Vec<LocalFunEntry>,
) -> Result<Vec<u8>, CompileError> {
    let mut entries = Vec::with_capacity(modules.len());
    let mut blob_offset = 0;
    for (atom, name) in atom_table.iter().enumerate() {
        if let Ok(index) = modules.binary_search_by(|module| module.name.cmp(name)) {
            let module = &modules[index];
            let entry = ModuleReflectionEntry {
                mod_atom: atom as u32,
                offset: len32(blob_offset)?,
                attributes_len: len32(module.attributes.len())?,
                compile_len: len32(module.compile.len())?,
                md5: module.md5,
            };
            entries.push((entry, module));
            blob_offset += module.attributes.len() + module.compile.len();
        }
    }
    let mut tail = Vec::new();
    TableHeader {
        count: len32(entries.len())?,
        extra: len32(blob_offset)?,
    }
    .write_to(&mut tail);
    for (entry, _) in &entries {
        entry.write_to(&mut tail);
    }
    for (_, module) in entries {
        tail.extend_from_slice(&module.attributes);
        tail.extend_from_slice(&module.compile);
    }
    if !funs.is_empty() {
        let aligned = (tail.len() + 7) & !7;
        tail.resize(aligned, 0);
        TableHeader {
            count: len32(funs.len())?,
            extra: 0,
        }
        .write_to(&mut tail);
        for fun in funs {
            fun.write_to(&mut tail);
        }
    }
    Ok(tail)
}

/// Why [`link_reflection`] refused to link a reflection table.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum LinkError {
    /// The export header is not 8-aligned or does not lie inside `.rodata`.
    Misplaced,
    /// The displacement to the reflection table reaches bit 31.
    OutOfRange,
}

impl LinkError {
    fn into_compile_error(self) -> CompileError {
        match self {
            LinkError::Misplaced => error("export table is misplaced"),
            LinkError::OutOfRange => error("reflection table is out of range"),
        }
    }
}

/// Links `tail` into `.rodata` behind the export table at `export_offset`: pads `.rodata` to 8
/// bytes with zeros, appends `tail`, and rewrites only the export header's `extra` word to
/// `CODE_EXPORT_REFLECTION | displacement` (plus `CODE_EXPORT_LOCAL_FUNS` when `local_funs`).
/// Fails closed, before changing anything, unless the header lies inside `.rodata` at an
/// 8-aligned offset (so the displacement's low bits are free for the flags) and the
/// displacement fits below bit 31.
pub(crate) fn link_reflection(
    rodata: &mut Vec<u8>,
    export_offset: usize,
    tail: &[u8],
    local_funs: bool,
) -> Result<(), LinkError> {
    let len = rodata.len();
    if export_offset & 7 != 0 || export_offset > len || len - export_offset < EXPORT_EXTRA + 4 {
        return Err(LinkError::Misplaced);
    }
    let aligned = len + (8 - len % 8) % 8;
    let displacement = aligned - export_offset;
    if displacement >= CODE_EXPORT_REFLECTION as usize {
        return Err(LinkError::OutOfRange);
    }
    let mut format = CODE_EXPORT_REFLECTION | displacement as u32;
    if local_funs {
        format |= CODE_EXPORT_LOCAL_FUNS;
    }
    rodata.resize(aligned, 0);
    let marker = export_offset + EXPORT_EXTRA;
    let bytes = format.to_le_bytes();
    rodata[marker] = bytes[0];
    rodata[marker + 1] = bytes[1];
    rodata[marker + 2] = bytes[2];
    rodata[marker + 3] = bytes[3];
    rodata.extend_from_slice(tail);
    Ok(())
}

/// Add the data to .rodata and link it via a displacement in the export header.
pub fn attach(
    program: &mut CompiledProgram,
    modules: Vec<ModuleReflection>,
) -> Result<(), CompileError> {
    let export_offset = export_table_offset(program)?;
    let (atoms, tail, local_funs) = reflection_parts(program, modules)?;
    program.reflection_atoms = atoms;
    link_reflection(&mut program.rodata, export_offset, &tail, local_funs)
        .map_err(LinkError::into_compile_error)
}

/// What `attach` links for `program`, computed without changing it: `program.reflection_atoms`
/// followed by the atoms the reflection data yields at run time, the reflection table
/// (`reflection_tail`), and whether it holds a local fun table. The certified pipeline
/// (`compile_program_with`) takes these from its untrusted ends and links them itself.
pub fn reflection_parts(
    program: &CompiledProgram,
    mut modules: Vec<ModuleReflection>,
) -> Result<(Vec<String>, Vec<u8>, bool), CompileError> {
    sort_modules(&mut modules);
    let mut atoms = program.reflection_atoms.clone();
    record_module_atoms(&modules, &mut atoms);
    let funs = unique_linked_funs(program, &modules)?;
    let local_funs = !funs.is_empty();
    let tail = reflection_tail(&program.atom_table, &modules, funs)?;
    Ok((atoms, tail, local_funs))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn header(extra: u32) -> Vec<u8> {
        let mut rodata = Vec::new();
        TableHeader { count: 0, extra }.write_to(&mut rodata);
        rodata
    }

    #[test]
    fn link_reflection_rewrites_only_the_extra_word_and_appends() {
        let mut rodata = alloc::vec![9u8; 8];
        rodata.extend(header(1));
        rodata.extend([7u8; 3]);
        let before = rodata.clone();
        link_reflection(&mut rodata, 8, &[5, 6], true).unwrap();
        assert_eq!(rodata.len(), 24 + 2);
        assert_eq!(&rodata[..12], &before[..12]);
        let format = u32::from_le_bytes(rodata[12..16].try_into().unwrap());
        assert_eq!(format, CODE_EXPORT_REFLECTION | 16 | CODE_EXPORT_LOCAL_FUNS);
        assert_eq!(&rodata[16..19], &before[16..19]);
        assert_eq!(&rodata[19..24], &[0; 5]);
        assert_eq!(&rodata[24..], &[5, 6]);
    }

    #[test]
    fn link_reflection_rejects_a_misplaced_export_table() {
        // Unaligned: the displacement's low bits would collide with the flags.
        let mut rodata = alloc::vec![0u8; 4];
        rodata.extend(header(1));
        let before = rodata.clone();
        assert_eq!(link_reflection(&mut rodata, 4, &[], false), Err(LinkError::Misplaced));
        assert_eq!(rodata, before);
        // Header outside `.rodata`.
        assert!(link_reflection(&mut rodata, 8, &[], false).is_err());
        assert!(link_reflection(&mut rodata, 16, &[], false).is_err());
        assert_eq!(rodata, before);
    }
}
