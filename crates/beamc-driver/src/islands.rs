//! Islands (`--island`): the modules of a program that run only in an execution scope of their
//! own, each time as if they were hostile. A module is of one Island or of none, the program's
//! Mainland. The mark changes nothing about how a module is compiled; it says who may call it.
//!
//! A process runs the modules of the Mainland and, in the scope of an Island, those of that Island.
//! What a program calls by a name it computes, the runtime holds to that. What it calls directly is
//! code the runtime does not see, so [`check`] refuses a program with a direct call that leaves for
//! an Island. The one way to name an Island's function from outside is as the entry of a scope.

use crate::pipeline::{facts_check_par, worker_threads};
use crate::treeshake::matches_keep_pattern;
use crate::JoinOnDrop;
use beamc_core::beam::BeamProgram;
use beamc_core::opt::facts::Facts;
use beamc_core::opt::ir::{instr_uses, term_uses};
use beamc_core::ssa::{FuncId, LitNode, SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId};
use beamc_core::CompileError;
use std::collections::BTreeMap;
use std::sync::Arc;

/// The functions that start a scope, by module and name. Their second argument is its entry.
const STARTS: [(&str, &str); 6] = [
    ("beamc_scope", "run"),
    ("beamc_scope", "start"),
    ("beamc@scope", "run"),
    ("beamc@scope", "run_printing"),
    ("beamc@scope", "start"),
    ("beamc@scope", "start_printing"),
];
const ENTRY_ARG: usize = 1;

/// Which modules are of which Island.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Islands {
    names: Vec<String>,
    /// Each module of an Island with the number of the Island, from 1; by name.
    modules: Vec<(String, u32)>,
}

impl Islands {
    /// Reads the arguments of `--island`, `NAME=PAT[,PAT...]`, for a program of `modules`. A
    /// pattern is one of `--keep-module`'s.
    pub fn new(specs: &[String], modules: &[String]) -> Result<Self, String> {
        let mut islands: Vec<(&str, Vec<&str>)> = Vec::new();
        for spec in specs {
            let (name, patterns) = spec
                .split_once('=')
                .map(|(name, patterns)| (name.trim(), patterns))
                .filter(|(name, _)| !name.is_empty())
                .ok_or_else(|| format!("--island expects NAME=MODULE[,MODULE...], not `{spec}`"))?;
            let patterns = patterns.split(',').map(str::trim).filter(|pattern| !pattern.is_empty());
            match islands.iter_mut().find(|island| island.0 == name) {
                Some(island) => island.1.extend(patterns),
                None => islands.push((name, patterns.collect())),
            }
        }
        islands.sort_unstable();
        let mut marks = Vec::new();
        for (number, (name, patterns)) in (1..).zip(&islands) {
            if patterns.is_empty() {
                return Err(format!("--island {name}: no modules"));
            }
            for pattern in patterns {
                let before = marks.len();
                marks.extend(modules.iter().filter(|module| matches_keep_pattern(module, pattern)).map(|m| (m, number)));
                if marks.len() == before {
                    return Err(format!("--island {name}: no input is a module `{pattern}`"));
                }
            }
        }
        marks.sort_unstable();
        marks.dedup();
        if let Some(pair) = marks.windows(2).find(|pair| pair[0].0 == pair[1].0) {
            return Err(format!("--island: module {} is of two Islands", pair[0].0));
        }
        Ok(Self {
            names: islands.iter().map(|island| island.0.to_owned()).collect(),
            modules: marks.into_iter().map(|(module, number)| (module.clone(), number)).collect(),
        })
    }

    pub fn is_empty(&self) -> bool {
        self.modules.is_empty()
    }

    /// The number of the Island `module` is of; 0: the Mainland.
    pub fn of(&self, module: &str) -> u32 {
        match self.modules.binary_search_by(|row| row.0.as_str().cmp(module)) {
            Ok(i) => self.modules[i].1,
            Err(_) => 0,
        }
    }

    /// The marks as the executable carries them: the atoms of the modules in `atoms`, the program's
    /// atom table, in order, each with the number of its Island.
    pub fn marks(&self, atoms: &[String]) -> Vec<(u32, u32)> {
        if self.is_empty() {
            return Vec::new();
        }
        (0..).zip(atoms).map(|(atom, name)| (atom, self.of(name))).filter(|mark| mark.1 != 0).collect()
    }

    /// Bytes that determine the marks, for cache keys.
    pub fn cache_salt(&self) -> Vec<u8> {
        let mut salt = Vec::new();
        for (module, number) in &self.modules {
            salt.push(b'i');
            salt.extend_from_slice(&number.to_le_bytes());
            salt.extend_from_slice(&(module.len() as u64).to_le_bytes());
            salt.extend_from_slice(module.as_bytes());
        }
        salt
    }
}

/// Refuses a program that calls or names a function of an Island where it may not.
pub fn check(ssa: &SsaProgram, islands: &Islands) -> Result<(), CompileError> {
    if islands.is_empty() {
        return Ok(());
    }
    let mut marks = vec![0; ssa.atom_table.len()];
    for (atom, number) in islands.marks(&ssa.atom_table) {
        marks[atom as usize] = number;
    }
    let mut errors: Vec<String> = Vec::new();
    for id in &ssa.on_load {
        let module = ssa.functions[id.0 as usize].mod_atom;
        if marks[module as usize] != 0 {
            errors.push(format!(
                "{} is a module of an Island and has an -on_load function, which the runtime would run in the Mainland",
                ssa.atom_table[module as usize]
            ));
        }
    }
    let check = Check { ssa, islands, marks };
    for function in &ssa.functions {
        check.function(function, &mut errors);
    }
    errors.sort_unstable();
    errors.dedup();
    if errors.is_empty() {
        return Ok(());
    }
    Err(CompileError::new("islands", errors.join("\n  ")))
}

/// Proves a program with Islands memory safe (`facts::safe`), every module of it alike, while
/// the build goes on; the build joins the result before it gives out any code. A program without
/// Islands runs no code that is not trusted, so there is nothing to prove of it.
///
/// `ssa` has passed `opt::wf`, and `facts` is what `facts::check` found of it.
pub(crate) fn prove_safe(
    ssa: &Arc<SsaProgram>,
    facts: &Facts,
    islands: &Islands,
) -> Option<JoinOnDrop<Result<(), CompileError>>> {
    if islands.is_empty() {
        return None;
    }
    let (ssa, facts) = (Arc::clone(ssa), facts.clone());
    Some(JoinOnDrop::new(std::thread::spawn(move || {
        beamc_oracle::type_infer::fine::prove(&ssa, &facts, worker_threads())
    })))
}

/// `prove_safe` in a build that infers nothing for itself.
pub(crate) fn prove_unplanned(
    beam: &BeamProgram,
    ssa: &Arc<SsaProgram>,
    islands: &Islands,
) -> Option<JoinOnDrop<Result<(), CompileError>>> {
    if islands.is_empty() {
        return None;
    }
    let (_, value_facts) = beamc_oracle::infer_values(beam, ssa);
    prove_safe(ssa, &facts_check_par(ssa, &value_facts), islands)
}

struct Check<'a> {
    ssa: &'a SsaProgram,
    islands: &'a Islands,
    /// The number of the Island each atom names a module of, or 0.
    marks: Vec<u32>,
}

/// A function's name: atoms and arity.
type Mfa = (u32, u32, u32);

/// The module and name of a function that is called, and the arguments.
type Target<'a> = (u32, u32, &'a [ValId]);

impl Check<'_> {
    fn atom(&self, atom: u32) -> &str {
        &self.ssa.atom_table[atom as usize]
    }

    fn function(&self, function: &SsaFunction, errors: &mut Vec<String>) {
        let own = self.marks[function.mod_atom as usize];
        let closed = |module: u32| ![0, own].contains(&self.marks[module as usize]);
        let mut refuse = |(module, name, arity): Mfa, how: &str| {
            let (module_name, name) = (self.atom(module), self.atom(name));
            errors.push(format!(
                "{}:{}/{} {how} {module_name}:{name}/{arity} of the Island `{}`; outside its scopes a function of an \
                 Island is only named as the entry of one: `fun {module_name}:{name}/{arity}`, written as the second \
                 argument of beamc_scope:run or beamc_scope:start",
                self.atom(function.mod_atom),
                self.atom(function.fun_atom),
                function.arity,
                self.islands.names[self.marks[module as usize] as usize - 1],
            ));
        };
        let mut atoms: BTreeMap<ValId, u32> = BTreeMap::new();
        let mut funs: BTreeMap<ValId, Mfa> = BTreeMap::new();
        for instr in function.blocks.iter().flat_map(|block| &block.instrs) {
            match instr {
                SsaInstr::ConstAtom { dst, atom_id } => {
                    atoms.insert(*dst, *atom_id);
                }
                SsaInstr::ConstLiteral { dst, lit } => match self.ssa.literals[*lit as usize] {
                    LitNode::ExternalFun { mod_atom, fun_atom, arity } => {
                        funs.insert(*dst, (mod_atom, fun_atom, arity));
                    }
                    _ => {
                        for mfa in self.funs_in(*lit).into_iter().filter(|mfa| closed(mfa.0)) {
                            refuse(mfa, "names");
                        }
                    }
                },
                _ => {}
            }
        }
        let mut step = |target: Option<Target<'_>>, mut uses: Vec<ValId>| {
            if let Some((module, name, args)) = target {
                if closed(module) {
                    refuse((module, name, args.len() as u32), "calls");
                }
                if own == 0 && STARTS.contains(&(self.atom(module), self.atom(name))) {
                    if let Some(at) = args.get(ENTRY_ARG).and_then(|entry| uses.iter().position(|used| used == entry)) {
                        uses.swap_remove(at);
                    }
                }
            }
            for &mfa in uses.iter().filter_map(|used| funs.get(used)).filter(|mfa| closed(mfa.0)) {
                refuse(mfa, "names");
            }
        };
        for block in &function.blocks {
            for instr in &block.instrs {
                let mut uses = Vec::new();
                instr_uses(instr, &mut uses);
                step(self.target(instr, &atoms), uses);
            }
            let mut uses = Vec::new();
            term_uses(&block.term, &mut uses);
            step(self.tail_target(&block.term, &atoms), uses);
        }
    }

    /// What `instr` calls or makes a fun of, if the program says which function that is.
    fn target<'a>(&self, instr: &'a SsaInstr, atoms: &BTreeMap<ValId, u32>) -> Option<Target<'a>> {
        match instr {
            SsaInstr::CallDirect { callee, args, .. } | SsaInstr::MakeFun { callee, free: args, .. } => {
                Some(self.direct(*callee, args))
            }
            SsaInstr::CallBif { mod_atom, fun_atom, args, .. } => Some((*mod_atom, *fun_atom, args)),
            SsaInstr::CallApply { mod_val, fun_val, args, .. } => {
                Some((*atoms.get(mod_val)?, *atoms.get(fun_val)?, args))
            }
            _ => None,
        }
    }

    fn tail_target<'a>(&self, term: &'a SsaTerm, atoms: &BTreeMap<ValId, u32>) -> Option<Target<'a>> {
        match term {
            SsaTerm::TailCallDirect { callee, args } => Some(self.direct(*callee, args)),
            SsaTerm::TailCallBif { mod_atom, fun_atom, args } => Some((*mod_atom, *fun_atom, args)),
            SsaTerm::TailCallApply { mod_val, fun_val, args } => Some((*atoms.get(mod_val)?, *atoms.get(fun_val)?, args)),
            _ => None,
        }
    }

    fn direct<'a>(&self, callee: FuncId, args: &'a [ValId]) -> Target<'a> {
        let f = &self.ssa.functions[callee.0 as usize];
        (f.mod_atom, f.fun_atom, args)
    }

    /// The functions named inside literal `root`.
    fn funs_in(&self, root: u32) -> Vec<Mfa> {
        let mut funs = Vec::new();
        let mut todo = vec![root];
        while let Some(node) = todo.pop() {
            match &self.ssa.literals[node as usize] {
                LitNode::ExternalFun { mod_atom, fun_atom, arity } => funs.push((*mod_atom, *fun_atom, *arity)),
                LitNode::Tuple(elements) => todo.extend(elements),
                LitNode::Cons { head, tail } => todo.extend([head, tail]),
                LitNode::Map { keys, values } => todo.extend(keys.iter().chain(values)),
                LitNode::NativeRecord { values, .. } => todo.extend(values),
                LitNode::Small(_)
                | LitNode::BigInt { .. }
                | LitNode::Atom(_)
                | LitNode::Nil
                | LitNode::FloatBits(_)
                | LitNode::Binary { .. } => {}
            }
        }
        funs
    }
}
