//! Relocatable Wasm32 objects following the WebAssembly tool conventions.

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

const FUNCTION_INDEX_LEB: u8 = 0;
const TABLE_INDEX_SLEB: u8 = 1;
const TABLE_INDEX_I32: u8 = 2;
const MEMORY_ADDR_SLEB: u8 = 4;
const MEMORY_ADDR_I32: u8 = 5;
const TYPE_INDEX_LEB: u8 = 6;
const GLOBAL_INDEX_LEB: u8 = 7;
const TABLE_NUMBER_LEB: u8 = 20;

const BINDING_LOCAL: u32 = 2;
const UNDEFINED: u32 = 0x10;
const NO_STRIP: u32 = 0x80;
const INDIRECT_TABLE: &str = "__indirect_function_table";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Func(usize);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Data(usize);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Sig(u32);

#[derive(Clone, Copy)]
pub(crate) struct Global(u32);

#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum ValType {
    I32 = 0x7f,
    I64 = 0x7e,
    F64 = 0x7c,
}

#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum BlockKind {
    Block = 0x02,
    Loop = 0x03,
    If = 0x04,
}

#[derive(Clone, Copy)]
enum Target {
    Func(Func),
    Data(Data),
    Type(Sig),
    Global(Global),
    Table,
}

#[derive(Clone, Copy)]
struct Relocation {
    offset: u32,
    kind: u8,
    target: Target,
    addend: i32,
}

#[derive(Default)]
pub(crate) struct Code {
    bytes: Vec<u8>,
    relocs: Vec<Relocation>,
}

impl Code {
    pub(crate) fn position(&self) -> usize {
        self.bytes.len()
    }

    /// Add a label around the emitted body so cold branches can exit to its end.
    pub(crate) fn wrap_in_block(&mut self, start: usize) {
        let block = [BlockKind::Block as u8, 0x40]; // block (no result)
        self.bytes.splice(start..start, block);
        for reloc in &mut self.relocs {
            if reloc.offset as usize >= start {
                reloc.offset += block.len() as u32;
            }
        }
        self.end();
    }

    fn byte(&mut self, byte: u8) {
        self.bytes.push(byte);
    }

    fn raw(&mut self, bytes: &[u8]) {
        self.bytes.extend_from_slice(bytes);
    }

    fn u32(&mut self, value: u32) {
        uleb(&mut self.bytes, value);
    }

    fn i32(&mut self, value: i32) {
        sleb(&mut self.bytes, i64::from(value));
    }

    fn i64(&mut self, value: i64) {
        sleb(&mut self.bytes, value);
    }

    fn immediate(&mut self, kind: u8, target: Target, addend: i32, index: u32) {
        self.relocs.push(Relocation {
            offset: len(&self.bytes),
            kind,
            target,
            addend,
        });
        self.raw(&padded_uleb(index));
    }

    pub(crate) fn unreachable(&mut self) {
        self.byte(0x00);
    }

    pub(crate) fn open_block(&mut self, kind: BlockKind) {
        self.byte(kind as u8);
        self.byte(0x40); // empty block type
    }

    pub(crate) fn block_result(&mut self, ty: ValType) {
        self.byte(BlockKind::Block as u8);
        self.byte(ty as u8);
    }

    pub(crate) fn if_(&mut self) {
        self.open_block(BlockKind::If);
    }

    pub(crate) fn if_result(&mut self, ty: ValType) {
        self.byte(BlockKind::If as u8);
        self.byte(ty as u8);
    }

    pub(crate) fn else_(&mut self) {
        self.byte(0x05);
    }

    pub(crate) fn end(&mut self) {
        self.byte(0x0b);
    }

    pub(crate) fn br(&mut self, depth: u32) {
        self.byte(0x0c);
        self.u32(depth);
    }

    pub(crate) fn br_if(&mut self, depth: u32) {
        self.byte(0x0d);
        self.u32(depth);
    }

    pub(crate) fn br_table(&mut self, targets: &[u32], default: u32) {
        self.byte(0x0e);
        self.u32(len(targets));
        for &target in targets {
            self.u32(target);
        }
        self.u32(default);
    }

    pub(crate) fn return_(&mut self) {
        self.byte(0x0f);
    }

    pub(crate) fn call(&mut self, func: Func) {
        self.byte(0x10);
        self.immediate(FUNCTION_INDEX_LEB, Target::Func(func), 0, 0);
    }

    pub(crate) fn return_call(&mut self, func: Func) {
        self.byte(0x12);
        self.immediate(FUNCTION_INDEX_LEB, Target::Func(func), 0, 0);
    }

    pub(crate) fn call_indirect(&mut self, sig: Sig) {
        self.byte(0x11);
        self.immediate(TYPE_INDEX_LEB, Target::Type(sig), 0, sig.0);
        self.immediate(TABLE_NUMBER_LEB, Target::Table, 0, 0);
    }

    pub(crate) fn return_call_indirect(&mut self, sig: Sig) {
        self.byte(0x13);
        self.immediate(TYPE_INDEX_LEB, Target::Type(sig), 0, sig.0);
        self.immediate(TABLE_NUMBER_LEB, Target::Table, 0, 0);
    }

    pub(crate) fn drop(&mut self) {
        self.byte(0x1a);
    }

    pub(crate) fn select(&mut self) {
        self.byte(0x1b);
    }

    pub(crate) fn get(&mut self, local: u32) {
        self.byte(0x20);
        self.u32(local);
    }

    pub(crate) fn set(&mut self, local: u32) {
        self.byte(0x21);
        self.u32(local);
    }

    pub(crate) fn tee(&mut self, local: u32) {
        self.byte(0x22);
        self.u32(local);
    }

    pub(crate) fn global_get(&mut self, global: Global) {
        self.byte(0x23);
        self.immediate(GLOBAL_INDEX_LEB, Target::Global(global), 0, global.0);
    }

    pub(crate) fn global_set(&mut self, global: Global) {
        self.byte(0x24);
        self.immediate(GLOBAL_INDEX_LEB, Target::Global(global), 0, global.0);
    }

    pub(crate) fn load(&mut self, ty: ValType, offset: u32) {
        let (opcode, align) = match ty {
            ValType::I32 => (0x28, 2),
            ValType::I64 => (0x29, 3),
            ValType::F64 => (0x2b, 3),
        };
        self.byte(opcode);
        self.u32(align);
        self.u32(offset);
    }

    pub(crate) fn i64_load8_u(&mut self, offset: u32) {
        self.byte(0x31);
        self.u32(0);
        self.u32(offset);
    }

    pub(crate) fn i64_load_narrow(&mut self, bytes: u8, signed: bool, offset: u32) {
        let opcode = match (bytes, signed) {
            (1, true) => 0x30,
            (1, false) => 0x31,
            (2, true) => 0x32,
            (2, false) => 0x33,
            (4, true) => 0x34,
            (4, false) => 0x35,
            _ => unreachable!("invalid narrow i64 load width: {bytes}"),
        };
        self.byte(opcode);
        self.u32(0);
        self.u32(offset);
    }

    pub(crate) fn store(&mut self, ty: ValType, offset: u32) {
        let (opcode, align) = match ty {
            ValType::I32 => (0x36, 2),
            ValType::I64 => (0x37, 3),
            ValType::F64 => (0x39, 3),
        };
        self.byte(opcode);
        self.u32(align);
        self.u32(offset);
    }

    pub(crate) fn const_i32(&mut self, value: u32) {
        self.byte(0x41);
        self.i32(value as i32);
    }

    pub(crate) fn const_i64(&mut self, bits: u64) {
        self.byte(0x42);
        self.i64(bits as i64);
    }

    pub(crate) fn const_f64(&mut self, bits: u64) {
        self.byte(0x44);
        self.raw(&bits.to_le_bytes());
    }

    pub(crate) fn table_index(&mut self, func: Func) {
        self.byte(0x41);
        self.immediate(TABLE_INDEX_SLEB, Target::Func(func), 0, 0);
    }

    pub(crate) fn address(&mut self, data: Data, addend: i32) {
        self.byte(0x41);
        self.immediate(MEMORY_ADDR_SLEB, Target::Data(data), addend, 0);
    }

    pub(crate) fn i32_eqz(&mut self) { self.byte(0x45); }
    pub(crate) fn i32_eq(&mut self) { self.byte(0x46); }
    pub(crate) fn i32_lt_s(&mut self) { self.byte(0x48); }
    pub(crate) fn i32_lt_u(&mut self) { self.byte(0x49); }

    pub(crate) fn i64_eqz(&mut self) { self.byte(0x50); }
    pub(crate) fn i64_eq(&mut self) { self.byte(0x51); }
    pub(crate) fn i64_ne(&mut self) { self.byte(0x52); }
    pub(crate) fn i64_lt_s(&mut self) { self.byte(0x53); }
    pub(crate) fn i64_lt_u(&mut self) { self.byte(0x54); }
    pub(crate) fn i64_gt_s(&mut self) { self.byte(0x55); }
    pub(crate) fn i64_gt_u(&mut self) { self.byte(0x56); }
    pub(crate) fn i64_le_s(&mut self) { self.byte(0x57); }
    pub(crate) fn i64_le_u(&mut self) { self.byte(0x58); }
    pub(crate) fn i64_ge_s(&mut self) { self.byte(0x59); }
    pub(crate) fn i64_ge_u(&mut self) { self.byte(0x5a); }

    pub(crate) fn f64_eq(&mut self) { self.byte(0x61); }
    pub(crate) fn f64_lt(&mut self) { self.byte(0x63); }
    pub(crate) fn f64_le(&mut self) { self.byte(0x65); }
    pub(crate) fn f64_ge(&mut self) { self.byte(0x66); }

    pub(crate) fn i32_add(&mut self) { self.byte(0x6a); }
    pub(crate) fn i32_sub(&mut self) { self.byte(0x6b); }
    pub(crate) fn i32_and(&mut self) { self.byte(0x71); }
    pub(crate) fn i32_or(&mut self) { self.byte(0x72); }
    pub(crate) fn i32_shl(&mut self) { self.byte(0x74); }

    pub(crate) fn i64_add(&mut self) { self.byte(0x7c); }
    pub(crate) fn i64_sub(&mut self) { self.byte(0x7d); }
    pub(crate) fn i64_mul(&mut self) { self.byte(0x7e); }
    pub(crate) fn i64_div_s(&mut self) { self.byte(0x7f); }
    pub(crate) fn i64_rem_s(&mut self) { self.byte(0x81); }
    pub(crate) fn i64_and(&mut self) { self.byte(0x83); }
    pub(crate) fn i64_or(&mut self) { self.byte(0x84); }
    pub(crate) fn i64_xor(&mut self) { self.byte(0x85); }
    pub(crate) fn i64_shl(&mut self) { self.byte(0x86); }
    pub(crate) fn i64_shr_s(&mut self) { self.byte(0x87); }
    pub(crate) fn i64_shr_u(&mut self) { self.byte(0x88); }

    pub(crate) fn f64_abs(&mut self) { self.byte(0x99); }
    pub(crate) fn f64_neg(&mut self) { self.byte(0x9a); }
    pub(crate) fn f64_sqrt(&mut self) { self.byte(0x9f); }
    pub(crate) fn f64_add(&mut self) { self.byte(0xa0); }
    pub(crate) fn f64_sub(&mut self) { self.byte(0xa1); }
    pub(crate) fn f64_mul(&mut self) { self.byte(0xa2); }
    pub(crate) fn f64_div(&mut self) { self.byte(0xa3); }

    pub(crate) fn i32_wrap_i64(&mut self) { self.byte(0xa7); }
    pub(crate) fn i64_extend_i32_s(&mut self) { self.byte(0xac); }
    pub(crate) fn i64_extend_i32_u(&mut self) { self.byte(0xad); }
    pub(crate) fn f64_convert_i64_s(&mut self) { self.byte(0xb9); }
    pub(crate) fn i64_reinterpret_f64(&mut self) { self.byte(0xbd); }
    pub(crate) fn f64_reinterpret_i64(&mut self) { self.byte(0xbf); }
    pub(crate) fn i64_extend16_s(&mut self) { self.byte(0xc3); }
    pub(crate) fn i64_extend32_s(&mut self) { self.byte(0xc4); }
    pub(crate) fn i64_trunc_sat_f64_s(&mut self) { self.raw(&[0xfc, 6]); }
}

struct Function {
    name: String,
    signature: Sig,
    imported: bool,
    global: bool,
    body: Option<Body>,
}

struct Body {
    locals: Vec<ValType>,
    code: Code,
}

struct DataSymbol {
    name: String,
    segment: Option<Segment>,
    global: bool,
}

#[derive(Default)]
pub(crate) struct DataBytes {
    pub(crate) bytes: Vec<u8>,
    relocs: Vec<Relocation>,
}

impl DataBytes {
    pub(crate) fn from_bytes(bytes: Vec<u8>) -> Self {
        Self {
            bytes,
            relocs: Vec::new(),
        }
    }

    pub(crate) fn pointer(&mut self, target: Data, addend: i32) {
        self.relocs.push(Relocation {
            offset: len(&self.bytes),
            kind: MEMORY_ADDR_I32,
            target: Target::Data(target),
            addend,
        });
        self.bytes.extend_from_slice(&[0; 8]);
    }

    pub(crate) fn patch_pointer(&mut self, offset: u32, target: Data, addend: i32) {
        let offset_usize = offset as usize;
        assert_eq!(&self.bytes[offset_usize..offset_usize + 8], &[0; 8]);
        self.relocs.push(Relocation {
            offset,
            kind: MEMORY_ADDR_I32,
            target: Target::Data(target),
            addend,
        });
    }

    pub(crate) fn table_index(&mut self, target: Func) {
        let offset = len(&self.bytes);
        self.bytes.extend_from_slice(&[0; 4]);
        self.patch_table_index(offset, target);
    }

    pub(crate) fn patch_table_index(&mut self, offset: u32, target: Func) {
        let at = offset as usize;
        assert_eq!(&self.bytes[at..at + 4], &[0; 4]);
        self.relocs.push(Relocation {
            offset,
            kind: TABLE_INDEX_I32,
            target: Target::Func(target),
            addend: 0,
        });
    }
}

struct Segment {
    align_log2: u32,
    contents: DataBytes,
}

type Signature = (Vec<ValType>, Vec<ValType>);

#[derive(Default)]
pub(crate) struct Object {
    types: Vec<Signature>,
    signatures: BTreeMap<Signature, Sig>,
    functions: Vec<Function>,
    imports: BTreeMap<String, Func>,
    data: Vec<DataSymbol>,
    data_imports: BTreeMap<String, Data>,
    i32_globals: Vec<String>,
}

impl Object {
    pub(crate) fn signature(&mut self, params: &[ValType], results: &[ValType]) -> Sig {
        let signature = (params.to_vec(), results.to_vec());
        *self.signatures.entry(signature.clone()).or_insert_with(|| {
            let id = Sig(len(&self.types));
            self.types.push(signature);
            id
        })
    }

    pub(crate) fn private_i32_global(&mut self, name: &str) -> Global {
        let id = Global(len(&self.i32_globals));
        self.i32_globals.push(name.into());
        id
    }

    pub(crate) fn function(&mut self, name: &str, params: &[ValType], results: &[ValType]) -> Func {
        self.declare(name, params, results, false, false)
    }

    pub(crate) fn global_function(
        &mut self,
        name: &str,
        params: &[ValType],
        results: &[ValType],
    ) -> Func {
        self.declare(name, params, results, false, true)
    }

    pub(crate) fn import(&mut self, name: &str, params: &[ValType], results: &[ValType]) -> Func {
        if let Some(&func) = self.imports.get(name) {
            let (old_params, old_results) =
                &self.types[self.functions[func.0].signature.0 as usize];
            assert_eq!(
                (old_params.as_slice(), old_results.as_slice()),
                (params, results)
            );
            return func;
        }
        let func = self.declare(name, params, results, true, true);
        self.imports.insert(name.into(), func);
        func
    }

    fn declare(
        &mut self,
        name: &str,
        params: &[ValType],
        results: &[ValType],
        imported: bool,
        global: bool,
    ) -> Func {
        let id = Func(self.functions.len());
        let signature = self.signature(params, results);
        self.functions.push(Function {
            name: name.into(),
            signature,
            imported,
            global,
            body: None,
        });
        id
    }

    pub(crate) fn define(&mut self, func: Func, locals: &[ValType], code: Code) {
        let function = &mut self.functions[func.0];
        assert!(!function.imported && function.body.is_none());
        function.body = Some(Body {
            locals: locals.to_vec(),
            code,
        });
    }

    pub(crate) fn reserve_data(&mut self, name: &str, global: bool) -> Data {
        let id = Data(self.data.len());
        self.data.push(DataSymbol {
            name: name.into(),
            segment: None,
            global,
        });
        id
    }

    pub(crate) fn import_data(&mut self, name: &str) -> Data {
        if let Some(&id) = self.data_imports.get(name) {
            return id;
        }
        let id = self.reserve_data(name, true);
        self.data_imports.insert(name.into(), id);
        id
    }

    pub(crate) fn set_data(&mut self, id: Data, align_log2: u32, contents: DataBytes) {
        let symbol = &mut self.data[id.0];
        assert!(symbol.segment.is_none());
        symbol.segment = Some(Segment {
            align_log2,
            contents,
        });
    }

    pub(crate) fn data(&mut self, name: &str, global: bool, bytes: Vec<u8>) -> Data {
        let id = self.reserve_data(name, global);
        self.set_data(id, 3, DataBytes::from_bytes(bytes));
        id
    }

    pub(crate) fn finish(self) -> Vec<u8> {
        let mut function_indices = alloc::vec![0u32; self.functions.len()];
        let mut ordered = Vec::with_capacity(self.functions.len());
        for imported in [true, false] {
            for (id, function) in self.functions.iter().enumerate() {
                if function.imported == imported {
                    function_indices[id] = len(&ordered);
                    ordered.push(function);
                }
            }
        }
        let (imported, defined) = ordered.split_at(self.imports.len());

        let mut function_types = Vec::new();
        for (params, results) in &self.types {
            function_types.push(0x60);
            for values in [params, results] {
                uleb(&mut function_types, len(values));
                function_types.extend(values.iter().map(|&t| t as u8));
            }
        }
        let mut type_section = Vec::new();
        uleb(&mut type_section, len(&self.types));
        type_section.extend(function_types);

        let segments: Vec<&Segment> = self
            .data
            .iter()
            .filter_map(|d| d.segment.as_ref())
            .collect();
        let (data_payload, data_relocs, memory_size) = data_section(&segments);
        let mut import_section = Vec::new();
        uleb(&mut import_section, len(imported) + 2);
        for function in imported {
            string(&mut import_section, "env");
            string(&mut import_section, &function.name);
            import_section.push(0); // function
            uleb(&mut import_section, function.signature.0);
        }
        string(&mut import_section, "env");
        string(&mut import_section, "__linear_memory");
        import_section.extend_from_slice(&[2, 0]); // memory, minimum only
        uleb(&mut import_section, memory_size.div_ceil(65536));
        string(&mut import_section, "env");
        string(&mut import_section, INDIRECT_TABLE);
        import_section.extend_from_slice(&[1, 0x70, 0, 0]); // table, funcref, minimum 0

        let mut function_section = Vec::new();
        uleb(&mut function_section, len(defined));
        for function in defined {
            uleb(&mut function_section, function.signature.0);
        }

        let (code_payload, code_relocs) = code_section(defined, &function_indices);
        let mut wasm = b"\0asm\x01\0\0\0".to_vec();
        section(&mut wasm, 1, &type_section);
        section(&mut wasm, 2, &import_section);
        section(&mut wasm, 3, &function_section);
        let has_globals = !self.i32_globals.is_empty();
        if has_globals {
            let mut payload = Vec::new();
            uleb(&mut payload, len(&self.i32_globals));
            for _ in &self.i32_globals {
                payload.extend_from_slice(&[0x7f, 1, 0x41, 0, 0x0b]); // mutable i32 = 0
            }
            section(&mut wasm, 6, &payload);
        }
        section(&mut wasm, 10, &code_payload);
        section(&mut wasm, 11, &data_payload);

        self.linking(&mut wasm, &function_indices);
        self.reloc_section(
            &mut wasm,
            "reloc.CODE",
            3 + u32::from(has_globals),
            code_relocs,
        );
        self.reloc_section(
            &mut wasm,
            "reloc.DATA",
            4 + u32::from(has_globals),
            data_relocs,
        );
        target_features(&mut wasm);
        wasm
    }

    fn linking(&self, wasm: &mut Vec<u8>, function_indices: &[u32]) {
        let mut symbols = Vec::new();
        uleb(
            &mut symbols,
            len(&self.functions) + len(&self.data) + len(&self.i32_globals) + 1,
        );
        for (function, &index) in self.functions.iter().zip(function_indices) {
            symbols.push(0); // function symbol
            let flags = if function.imported {
                UNDEFINED
            } else if function.global {
                0
            } else {
                BINDING_LOCAL
            };
            uleb(&mut symbols, flags);
            uleb(&mut symbols, index);
            if !function.imported {
                string(&mut symbols, &function.name);
            }
        }
        let mut segment_info = Vec::new();
        uleb(
            &mut segment_info,
            self.data.iter().filter(|sym| sym.segment.is_some()).count() as u32,
        );
        let mut index = 0;
        for symbol in &self.data {
            symbols.push(1); // data symbol
            match &symbol.segment {
                Some(segment) => {
                    uleb(&mut symbols, if symbol.global { 0 } else { BINDING_LOCAL });
                    string(&mut symbols, &symbol.name);
                    uleb(&mut symbols, index);
                    uleb(&mut symbols, 0); // offset inside segment
                    uleb(&mut symbols, len(&segment.contents.bytes));
                    index += 1;

                    // One input segment per symbol allows section GC to drop them independently.
                    string(&mut segment_info, &symbol.name);
                    uleb(&mut segment_info, segment.align_log2);
                    uleb(&mut segment_info, 0);
                }
                None => {
                    assert!(symbol.global, "unfilled data declaration");
                    uleb(&mut symbols, UNDEFINED);
                    string(&mut symbols, &symbol.name);
                }
            }
        }
        for (id, name) in self.i32_globals.iter().enumerate() {
            symbols.push(2); // global symbol
            uleb(&mut symbols, BINDING_LOCAL);
            uleb(&mut symbols, id as u32);
            string(&mut symbols, name);
        }
        symbols.push(5); // table symbol
        uleb(&mut symbols, UNDEFINED | NO_STRIP);
        uleb(&mut symbols, 0); // table index

        let mut linking = alloc::vec![2];
        section(&mut linking, 8, &symbols);
        if index != 0 {
            section(&mut linking, 5, &segment_info);
        }
        custom(wasm, "linking", &linking);
    }

    fn reloc_section(&self, wasm: &mut Vec<u8>, name: &str, target: u32, relocs: Vec<Relocation>) {
        if relocs.is_empty() {
            return;
        }
        let mut payload = Vec::new();
        uleb(&mut payload, target);
        uleb(&mut payload, len(&relocs));
        let data_base = len(&self.functions);
        let global_base = data_base + len(&self.data);
        let table = global_base + len(&self.i32_globals);
        for reloc in relocs {
            payload.push(reloc.kind);
            uleb(&mut payload, reloc.offset);
            let index = match reloc.target {
                Target::Func(id) => id.0 as u32,
                Target::Data(id) => data_base + id.0 as u32,
                Target::Type(sig) => sig.0,
                Target::Global(id) => global_base + id.0,
                Target::Table => table,
            };
            uleb(&mut payload, index);
            if matches!(reloc.kind, MEMORY_ADDR_SLEB | MEMORY_ADDR_I32) {
                sleb(&mut payload, i64::from(reloc.addend));
            }
        }
        custom(wasm, name, &payload);
    }
}

fn code_section(functions: &[&Function], function_indices: &[u32]) -> (Vec<u8>, Vec<Relocation>) {
    let mut payload = Vec::new();
    let mut relocs = Vec::new();
    uleb(&mut payload, len(functions));
    for function in functions {
        let body = function.body.as_ref().expect("undefined function body");
        let groups = body.locals.chunk_by(|a, b| a == b);
        let mut locals = Vec::new();
        uleb(&mut locals, groups.clone().count() as u32);
        for group in groups {
            uleb(&mut locals, len(group));
            locals.push(group[0] as u8);
        }
        uleb(&mut payload, len(&locals) + len(&body.code.bytes) + 1);
        payload.extend(locals);
        let base = len(&payload);
        payload.extend_from_slice(&body.code.bytes);
        payload.push(0x0b);
        for mut reloc in body.code.relocs.iter().copied() {
            reloc.offset += base;
            if let (FUNCTION_INDEX_LEB, Target::Func(func)) = (reloc.kind, reloc.target) {
                let offset = reloc.offset as usize;
                payload[offset..offset + 5].copy_from_slice(&padded_uleb(function_indices[func.0]));
            }
            relocs.push(reloc);
        }
    }
    (payload, relocs)
}

fn data_section(segments: &[&Segment]) -> (Vec<u8>, Vec<Relocation>, u32) {
    let mut payload = Vec::new();
    let mut relocs = Vec::new();
    let mut address = 0u32;
    uleb(&mut payload, len(segments));
    for &segment in segments {
        address = address.next_multiple_of(1u32 << segment.align_log2);
        payload.extend_from_slice(&[0, 0x41]); // active memory-0 segment, i32.const
        sleb(&mut payload, i64::from(address as i32));
        payload.push(0x0b);
        let size = len(&segment.contents.bytes);
        uleb(&mut payload, size);
        let base = len(&payload);
        payload.extend_from_slice(&segment.contents.bytes);
        relocs.extend(segment.contents.relocs.iter().map(|r| Relocation {
            offset: base + r.offset,
            ..*r
        }));
        address = address
            .checked_add(size)
            .expect("Wasm32 data area too large");
    }
    // Some segments acquire relocations after their complete layout is known.
    relocs.sort_unstable_by_key(|reloc| reloc.offset);
    (payload, relocs, address)
}

fn target_features(wasm: &mut Vec<u8>) {
    const FEATURES: &[&str] = &[
        "bulk-memory",
        "bulk-memory-opt",
        "call-indirect-overlong",
        "multivalue",
        "mutable-globals",
        "nontrapping-fptoint",
        "reference-types",
        "sign-ext",
        "tail-call",
    ];
    let mut payload = Vec::new();
    uleb(&mut payload, len(FEATURES));
    for feature in FEATURES {
        payload.push(b'+');
        string(&mut payload, feature);
    }
    custom(wasm, "target_features", &payload);
}

fn custom(wasm: &mut Vec<u8>, name: &str, contents: &[u8]) {
    let mut payload = Vec::new();
    string(&mut payload, name);
    payload.extend_from_slice(contents);
    section(wasm, 0, &payload);
}

fn section(out: &mut Vec<u8>, id: u8, payload: &[u8]) {
    out.push(id);
    uleb(out, len(payload));
    out.extend_from_slice(payload);
}

fn string(out: &mut Vec<u8>, value: &str) {
    uleb(out, len(value.as_bytes()));
    out.extend_from_slice(value.as_bytes());
}

fn len<T>(items: &[T]) -> u32 {
    u32::try_from(items.len()).expect("Wasm32 object exceeds 32-bit limits")
}

fn padded_uleb(value: u32) -> [u8; 5] {
    [
        (value as u8 & 0x7f) | 0x80,
        ((value >> 7) as u8 & 0x7f) | 0x80,
        ((value >> 14) as u8 & 0x7f) | 0x80,
        ((value >> 21) as u8 & 0x7f) | 0x80,
        (value >> 28) as u8,
    ]
}

fn uleb(out: &mut Vec<u8>, mut value: u32) {
    while value >= 0x80 {
        out.push((value as u8 & 0x7f) | 0x80);
        value >>= 7;
    }
    out.push(value as u8);
}

fn sleb(out: &mut Vec<u8>, mut value: i64) {
    loop {
        let byte = value as u8 & 0x7f;
        value >>= 7;
        if (value == 0 && byte & 0x40 == 0) || (value == -1 && byte & 0x40 != 0) {
            out.push(byte);
            break;
        }
        out.push(byte | 0x80);
    }
}
