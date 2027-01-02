//! A pair of cold entries per distinct Wasm signature. Keep them after
//! all ordinary bodies and use a data symbol for the runtime hook so that
//! even the object-local indices in existing calls stay unchanged.
use super::*;
use crate::obj::DataBytes;

#[derive(Default)]
pub(crate) struct Returns {
    ids: BTreeMap<Vec<u8>, u32>,
    shapes: Vec<Vec<ssa::ValType>>,
}

impl Returns {
    pub(super) fn caller(&mut self, values: &[ssa::ValType]) -> SiteFlags {
        let key = values.iter().map(|&v| v as u8).collect();
        let id = self.ids.entry(key).or_insert_with(|| {
            self.shapes.push(values.to_vec());
            self.shapes.len() as u32
        });
        SiteFlags::caller(*id)
    }

    pub(crate) fn emit(self, object: &mut Object, mut roots: Vec<RootDesc>) -> DataBytes {
        let mut entries = BTreeMap::new();
        let mut records = Vec::new();
        for shape in self.shapes {
            let params = cps_params(shape.iter().copied().map(ty));
            let next = entries.len();
            let pair = *entries.entry(params.clone()).or_insert_with(|| cold_entries(object, next, &params));
            let first = roots.len() as u32;
            for (index, value) in shape.iter().enumerate() {
                let kind = match value {
                    ssa::ValType::Term => ROOT_TAGGED_TERM,
                    ssa::ValType::RawHeapPtr => ROOT_RAW_HEAP_PTR,
                    _ => continue,
                };
                roots.push(RootDesc { byte_offset: index as u32 * 8, kind });
            }
            records.push((pair, [shape.len() as u32, first, roots.len() as u32 - first]));
        }
        let mut data = DataBytes::from_bytes(tables::root_table(&roots, records.len() as u32));
        for ((mark, resume), words) in records {
            data.table_index(mark);
            data.table_index(resume);
            for word in words {
                data.bytes.extend_from_slice(&word.to_le_bytes());
            }
        }
        data
    }
}

fn cold_entries(object: &mut Object, id: usize, params: &[V]) -> (Func, Func) {
    let hook = object.import_data(beamc_wasm_abi::SYM_RETURN_MARK);
    let hit = object.signature(&[I32, I32], &[I32]);
    let sig = object.signature(params, &[I32]);
    let mark = object.function(&format!("beamw_mark_{id}"), params, &[I32]);
    let mut b = Code::default();
    let buffer = params.len() as u32;
    b.get(CTX);
    b.get(SP);
    b.address(hook, 0);
    b.load(I32, 0);
    b.call_indirect(hit);
    // The runtime has restored CONT. Only an actual suspension needs
    // memory for the results. No helper or safepoint intervenes.
    b.tee(buffer);
    b.if_();
    for (i, &typ) in params[2..].iter().enumerate() {
        b.get(buffer);
        b.get(i as u32 + 2);
        b.store(typ, i as u32 * 8);
    }
    b.const_i32(EXEC_SUSPENDED as u32);
    b.return_();
    b.end();
    for i in 0..params.len() {
        b.get(i as u32);
    }
    b.get(SP);
    b.load(I32, CONT);
    b.return_call_indirect(sig);
    object.define(mark, &[I32], b);

    let resume = object.function(&format!("beamw_resume_mark_{id}"), &[I32, I32, I32], &[I32]);
    let mut b = Code::default();
    b.get(CTX);
    b.get(SP);
    for (i, &typ) in params[2..].iter().enumerate() {
        b.get(2);
        b.load(typ, i as u32 * 8);
    }
    b.get(SP);
    b.load(I32, CONT);
    b.return_call_indirect(sig);
    object.define(resume, &[], b);
    (mark, resume)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mixed_results_share_code_but_have_precise_distinct_roots() {
        use ssa::ValType::{Bool, RawHeapPtr, Term};
        let mut layouts = Returns::default();
        let floats = [Term, ssa::ValType::F64, Bool, RawHeapPtr];
        let first = layouts.caller(&floats);
        assert_eq!(first, layouts.caller(&floats));
        assert_eq!(first.return_index(), 1);
        let other = layouts.caller(&[ssa::ValType::I64, ssa::ValType::F64, Bool, Term]);
        assert_eq!(other.return_index(), 2);
        let mut object = Object::default();
        let table = layouts.emit(&mut object, vec![]);
        let (words, trailing) = table.bytes.as_chunks::<4>();
        assert!(trailing.is_empty());
        let words: Vec<_> = words.iter().copied().map(u32::from_le_bytes).collect();
        // The function table indices are relocations until link time.
        assert_eq!(words, [
            3, 2, 0, ROOT_TAGGED_TERM, 24, ROOT_RAW_HEAP_PTR, 24, ROOT_TAGGED_TERM,
            0, 0, 4, 0, 2,
            0, 0, 4, 2, 1,
        ]);
        let data = object.reserve_data("roots", true);
        object.set_data(data, 3, table);
        let bytes = object.finish();
        // Only one adapter pair. Float and bool must use their own Wasm
        // operations in both directions, with the original slot positions.
        for op in [[0x39, 3, 8], [0x2b, 3, 8], [0x36, 2, 16], [0x28, 2, 16]] {
            assert_eq!(bytes.windows(3).filter(|w| *w == op).count(), 1);
        }
    }
}
