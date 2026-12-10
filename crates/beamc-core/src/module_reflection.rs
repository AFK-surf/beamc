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

/// Add the data to .rodata and link it via a displacement in the export header.
pub fn attach(
    program: &mut CompiledProgram,
    mut modules: Vec<ModuleReflection>,
) -> Result<(), CompileError> {
    let error = |msg: &str| CompileError::new("module reflection", msg.into());
    let table = program
        .symbols
        .iter()
        .find(|symbol| symbol.name == SYM_EXPORT_TABLE)
        .ok_or_else(|| error("missing export table"))?;
    let export_offset = table.offset as usize;
    let marker = export_offset + offset_of!(TableHeader, extra);

    modules.sort_unstable_by(|left, right| left.name.cmp(&right.name));
    for module in &modules {
        record_atoms(&module.attributes, &mut program.reflection_atoms);
        record_atoms(&module.compile, &mut program.reflection_atoms);
    }
    let funs = linked_funs(program, &modules);
    if funs.windows(2).any(|pair| pair[0].key() == pair[1].key()) {
        return Err(error("ambiguous local fun metadata"));
    }
    let len32 = |len| u32::try_from(len).map_err(|_| error("reflection table is too large"));

    let aligned = (program.rodata.len() + 7) & !7;
    program.rodata.resize(aligned, 0);
    let displacement = len32(program.rodata.len() - export_offset)?;
    if displacement & CODE_EXPORT_REFLECTION != 0 {
        return Err(error("reflection table is out of range"));
    }
    let mut entries = Vec::with_capacity(modules.len());
    let mut blob_offset = 0;
    for (atom, name) in program.atom_table.iter().enumerate() {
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
    let mut format = CODE_EXPORT_REFLECTION | displacement;
    if !funs.is_empty() {
        format |= CODE_EXPORT_LOCAL_FUNS;
    }
    program.rodata[marker..marker + 4].copy_from_slice(&format.to_le_bytes());
    TableHeader {
        count: len32(entries.len())?,
        extra: len32(blob_offset)?,
    }
    .write_to(&mut program.rodata);
    for (entry, _) in &entries {
        entry.write_to(&mut program.rodata);
    }
    for (_, module) in entries {
        program.rodata.extend_from_slice(&module.attributes);
        program.rodata.extend_from_slice(&module.compile);
    }
    if !funs.is_empty() {
        let aligned = (program.rodata.len() + 7) & !7;
        program.rodata.resize(aligned, 0);
        TableHeader {
            count: len32(funs.len())?,
            extra: 0,
        }
        .write_to(&mut program.rodata);
        for fun in funs {
            fun.write_to(&mut program.rodata);
        }
    }
    Ok(())
}
