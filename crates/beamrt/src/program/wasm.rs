//! Registration of the Wasm instance's Harvard code and precise frame tables.

use super::{ProgramDesc, RegisterError};
use beamc_wasm_abi::{
    FrameHeader, ReturnDesc, RootDesc, RootTableHeader, SiteDesc, SiteTableHeader, ROOT_BINARY_MATCH_BASE,
    ROOT_RAW_HEAP_PTR, ROOT_TAGGED_TERM, MAX_SITE_ID, site_id,
};
use core::mem::{align_of, size_of};
use std::collections::HashMap;
use std::sync::OnceLock;

struct Code {
    forward: &'static [u32],
    reverse: HashMap<u32, u32>,
    sites: &'static [SiteDesc],
    roots: &'static [RootDesc],
    returns: &'static [ReturnDesc],
}

static CODE: OnceLock<Code> = OnceLock::new();

pub(super) unsafe fn register(d: &ProgramDesc) -> Result<&'static [u32], RegisterError> {
    let invalid = || RegisterError("invalid Wasm program code metadata".into());
    let ordinal_count = usize::try_from(d.text_len).map_err(|_| invalid())?;
    if ordinal_count == 0 || d.code_start() == 0 || d.stackmap_table() == 0 || d.pcln_table() == 0 {
        return Err(invalid());
    }
    if !d.code_start().is_multiple_of(align_of::<u32>())
        || !d.stackmap_table().is_multiple_of(8)
        || !d.pcln_table().is_multiple_of(8)
    {
        return Err(invalid());
    }
    let forward = core::slice::from_raw_parts(d.code_start() as *const u32, ordinal_count);
    if forward[0] != 0 {
        return Err(invalid());
    }
    let mut reverse = HashMap::new();
    for (ordinal, &index) in forward.iter().enumerate().skip(1) {
        if index != 0 && reverse.insert(index, ordinal as u32).is_some() {
            return Err(invalid());
        }
    }

    let site_header = d.stackmap_table() as *const SiteTableHeader;
    if (*site_header).site_count > MAX_SITE_ID {
        return Err(invalid());
    }
    let sites: &[SiteDesc] = core::slice::from_raw_parts(
        site_header.add(1).cast(),
        (*site_header).site_count as usize,
    );
    let inventory = sites.as_ptr().add(sites.len()).cast::<u32>();
    let modules = core::slice::from_raw_parts(inventory, (*site_header).module_count as usize);
    let root_header = d.pcln_table() as *const RootTableHeader;
    let roots: &[RootDesc] = core::slice::from_raw_parts(
        root_header.add(1).cast(),
        (*root_header).root_count as usize,
    );
    let returns: &[ReturnDesc] = core::slice::from_raw_parts(
        roots.as_ptr().add(roots.len()).cast(),
        (*root_header).return_count as usize,
    );
    if !modules.is_sorted() || !valid_sites(sites, roots)
        || sites.iter().any(|s| s.flags.return_index() as usize > returns.len())
        || !returns.iter().all(|ret| valid_return(ret, roots))
    {
        return Err(invalid());
    }

    // Every compiled function in the instance refers to this closed-world
    // metadata. A repeat of the same startup may reuse the immutable tables.
    let code = CODE.get_or_init(|| Code {
        forward,
        reverse,
        sites,
        roots,
        returns,
    });
    if !core::ptr::eq(code.forward, forward)
        || !core::ptr::eq(code.sites, sites)
        || !core::ptr::eq(code.roots, roots)
        || !core::ptr::eq(code.returns, returns)
    {
        return Err(RegisterError(
            "a different Wasm program is already registered".into(),
        ));
    }
    Ok(modules)
}

fn valid_return(ret: &ReturnDesc, roots: &[RootDesc]) -> bool {
    let Some(end) = ret.first_root.checked_add(ret.root_count) else { return false };
    let Some(entries) = roots.get(ret.first_root as usize..end as usize) else { return false };
    ret.mark != 0 && ret.resume != 0 && entries.iter().all(|root| {
        matches!(root.kind, ROOT_RAW_HEAP_PTR | ROOT_TAGGED_TERM)
            && root.byte_offset.is_multiple_of(8) && root.byte_offset / 8 < ret.slots
    })
}

pub(crate) fn return_desc(site: &SiteDesc) -> Option<&'static ReturnDesc> {
    CODE.get()?.returns.get(site.flags.return_index().checked_sub(1)? as usize)
}

pub(crate) fn return_roots(ret: &ReturnDesc) -> &'static [RootDesc] {
    let roots = CODE.get().expect("registered Wasm sites").roots;
    let start = ret.first_root as usize;
    &roots[start..start + ret.root_count as usize]
}

fn valid_sites(sites: &[SiteDesc], roots: &[RootDesc]) -> bool {
    sites.iter().all(|site| {
        let start = site.first_root as usize;
        let Some(end) = start.checked_add(site.root_count as usize) else {
            return false;
        };
        let Some(site_roots) = roots.get(start..end) else {
            return false;
        };
        let frame_bytes = site.frame_bytes as usize;
        frame_bytes.is_multiple_of(align_of::<u64>())
            && u16::try_from(site.arity).is_ok()
            && site_roots.iter().all(|root| {
                let width = match root.kind {
                    ROOT_TAGGED_TERM | ROOT_RAW_HEAP_PTR => size_of::<u64>(),
                    ROOT_BINARY_MATCH_BASE => size_of::<crate::binary::BsMatchState>(),
                    _ => return false,
                };
                let offset = root.byte_offset as usize;
                offset >= size_of::<FrameHeader>()
                    && offset.is_multiple_of(align_of::<u64>())
                    && offset
                        .checked_add(width)
                        .is_some_and(|end| end <= frame_bytes)
            })
    })
}

pub(crate) fn xentry_at(ordinal: u32) -> Option<usize> {
    let &index = CODE.get()?.forward.get(ordinal as usize)?;
    (index != 0).then_some(index as usize)
}

pub(crate) fn xentry_ordinal(index: usize) -> Option<u32> {
    CODE.get()?.reverse.get(&(index as u32)).copied()
}

pub(crate) fn site_desc(site: usize) -> Option<&'static SiteDesc> {
    let id = site_id(u32::try_from(site).ok()?) as usize;
    CODE.get()?.sites.get(id.checked_sub(1)?)
}

pub(crate) fn site_roots(site: &SiteDesc) -> &'static [RootDesc] {
    let roots = CODE.get().expect("registered Wasm sites").roots;
    let start = site.first_root as usize;
    &roots[start..start + site.root_count as usize]
}

pub(super) fn resolve_ordinal(ordinal: u64) -> Result<usize, RegisterError> {
    if ordinal == 0 {
        return Ok(0);
    }
    u32::try_from(ordinal)
        .ok()
        .and_then(xentry_at)
        .ok_or_else(|| RegisterError(format!("unresolved Wasm x-entry ordinal {ordinal}")))
}
