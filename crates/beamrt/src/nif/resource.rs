//! NIF resource types and reference-counted resource objects.

use super::env::{EnvKind, ErlNifEnv};
use super::ffi::*;
use std::alloc::{alloc as allocate, dealloc, Layout};
use crate::term::OffHeapHeader;
use core::ffi::{c_int, c_void};
use core::sync::atomic::{AtomicUsize, Ordering};
use std::collections::HashMap;
#[cfg(not(target_arch = "wasm32"))]
use std::ffi::CString;
use std::sync::{Mutex, OnceLock, RwLock};

/// A registered resource type (`ErlNifResourceType`). Types are never freed
/// (closed world: NIF modules are never purged).
pub struct ResourceType {
    pub module: String,
    pub name: String,
    pub(crate) init: RwLock<ErlNifResourceTypeInit>,
    pub(crate) live: AtomicUsize,
}

impl ResourceType {
    pub fn callbacks(&self) -> ErlNifResourceTypeInit {
        *self.init.read().unwrap_or_else(|e| e.into_inner())
    }
    /// Number of live objects of this type.
    pub fn live_objects(&self) -> usize {
        self.live.load(Ordering::Acquire)
    }
}

/// Header preceding every resource object's user data.
///
/// It starts with the runtime's generic [`OffHeapHeader`], so the same pointer is a valid
/// off-heap object for process-heap `HDR_RESOURCE_BIN` terms (`[0] = *OffHeapHeader`):
/// resource terms cross between process heaps, NIF environments, ETS and
/// `persistent_term` without conversion, and the process heap's MSO list releases them
/// through `OffHeapHeader::destroy`.
#[repr(C, align(16))]
pub struct ResourceHdr {
    pub offheap: OffHeapHeader,
    pub rtype: *const ResourceType,
    pub size: usize,
    /// Bytes the payload owns in separate allocations (an `atomics` array's cells), set
    /// before the first term is made. Holders charge `size + owned_bytes` to their binary
    /// heap, as OTP charges a magic binary's size, so dropping the last term collects it.
    pub(crate) owned_bytes: usize,
    pub(crate) ref_id: u64,
    in_ref_table: std::sync::atomic::AtomicBool,
    /// Monitors owned by this resource (`enif_monitor_process`).
    pub(crate) monitors: *mut Mutex<Vec<ErlNifMonitor>>,
}

pub const HDR_SIZE: usize = core::mem::size_of::<ResourceHdr>();
const _: () = assert!(HDR_SIZE.is_multiple_of(16));
const _: () = assert!(core::mem::offset_of!(ResourceHdr, offheap) == 0);
// `ref_id` is the identity of a resource term (`term.rs` `resource_ref_words`); the proofs, which
// model the 64-bit native targets, read it at this offset of the header (`FullRepr`
// `resourceRefIdOffset`, `proofs/BeamcProofs/Sim/FullRepr.lean`). Wasm32's pointers are 4 bytes.
#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::offset_of!(ResourceHdr, ref_id) == 40);

struct Registry {
    types: HashMap<(String, String), usize>,
}

fn registry() -> &'static Mutex<Registry> {
    static R: OnceLock<Mutex<Registry>> = OnceLock::new();
    R.get_or_init(|| {
        Mutex::new(Registry {
            types: HashMap::new(),
        })
    })
}

/// Looks up a resource type by `(module, name)`.
pub fn find_type(module: &str, name: &str) -> Option<*const ResourceType> {
    let r = registry().lock().unwrap_or_else(|e| e.into_inner());
    r.types
        .get(&(module.to_owned(), name.to_owned()))
        .map(|&p| p as *const ResourceType)
}

/// `enif_open_resource_type_x` / `enif_init_resource_type` core.
pub fn open_type(
    env: &ErlNifEnv,
    module: Option<&str>,
    name: &str,
    init: ErlNifResourceTypeInit,
    flags: c_int,
    tried: Option<&mut c_int>,
) -> *const ResourceType {
    if env.kind != EnvKind::Load {
        return core::ptr::null();
    }
    let module = module
        .map(str::to_owned)
        .unwrap_or_else(|| env.module_name().to_owned());
    let mut r = registry().lock().unwrap_or_else(|e| e.into_inner());
    let key = (module.clone(), name.to_owned());
    match r.types.get(&key) {
        Some(&p) if flags & ERL_NIF_RT_TAKEOVER != 0 => {
            // SAFETY: registered types are leaked and live forever.
            let ty = unsafe { &*(p as *const ResourceType) };
            *ty.init.write().unwrap_or_else(|e| e.into_inner()) = init;
            if let Some(t) = tried {
                *t = ERL_NIF_RT_TAKEOVER;
            }
            p as *const ResourceType
        }
        Some(_) => core::ptr::null(),
        None if flags & ERL_NIF_RT_CREATE != 0 => {
            let ty = Box::leak(Box::new(ResourceType {
                module,
                name: name.to_owned(),
                init: RwLock::new(init),
                live: AtomicUsize::new(0),
            }));
            r.types.insert(key, ty as *const ResourceType as usize);
            if let Some(t) = tried {
                *t = ERL_NIF_RT_CREATE;
            }
            ty
        }
        None => core::ptr::null(),
    }
}

fn resource_layout(size: usize) -> Option<Layout> {
    Layout::from_size_align(HDR_SIZE.checked_add(size.max(1))?, align_of::<ResourceHdr>()).ok()
}

/// Allocates a resource object (refcount 1) and returns its user-data pointer.
///
/// # Safety
/// `rtype` must be a registered resource type.
pub unsafe fn alloc(rtype: *const ResourceType, size: usize) -> *mut c_void {
    let Some(layout) = resource_layout(size) else { return core::ptr::null_mut() };
    // SAFETY: the layout holds both the aligned header and the user data.
    unsafe {
        let p = allocate(layout).cast::<ResourceHdr>();
        if p.is_null() {
            return core::ptr::null_mut();
        }
        p.write(ResourceHdr {
            offheap: OffHeapHeader::new(destroy_resource),
            rtype,
            size,
            owned_bytes: 0,
            ref_id: crate::scheduler::new_ref_id(),
            in_ref_table: std::sync::atomic::AtomicBool::new(false),
            monitors: core::ptr::null_mut(),
        });
        (*rtype).live.fetch_add(1, Ordering::AcqRel);
        (p as *mut u8).add(HDR_SIZE).cast()
    }
}

/// User-data pointer → header.
///
/// `obj` must come from [`alloc`].
pub fn hdr_of(obj: *const c_void) -> *mut ResourceHdr {
    (obj as *mut u8).wrapping_sub(HDR_SIZE).cast()
}

/// Header → user-data pointer.
pub fn obj_of(hdr: *mut ResourceHdr) -> *mut c_void {
    (hdr as *mut u8).wrapping_add(HDR_SIZE).cast()
}

/// Increments the refcount (`enif_keep_resource`).
///
/// # Safety
/// `hdr` must be a live resource the caller holds a reference to.
pub unsafe fn keep(hdr: *mut ResourceHdr) {
    // SAFETY: caller holds a reference.
    unsafe { (*hdr).offheap.refc().fetch_add(1, Ordering::Relaxed) };
}

/// Current refcount.
///
/// # Safety
/// `hdr` must be a live resource.
pub unsafe fn refcount(hdr: *const ResourceHdr) -> usize {
    // SAFETY: caller holds a reference.
    unsafe { (*hdr).offheap.refc().load(Ordering::Acquire) }
}

/// Decrements the refcount; runs the destructor and frees at zero.
///
/// # Safety
/// The caller must own one reference to the live resource `hdr`.
pub unsafe fn release(hdr: *mut ResourceHdr) {
    // SAFETY: caller owns one reference.
    unsafe { crate::heap::offheap_decref(hdr.cast()) }
}

fn ref_table() -> &'static Mutex<crate::pad::FastIdMap<u64, usize>> {
    static REFS: OnceLock<Mutex<crate::pad::FastIdMap<u64, usize>>> = OnceLock::new();
    REFS.get_or_init(|| Mutex::new(crate::pad::FastIdMap::default()))
}

/// Publishes a magic reference's id when it leaves the opaque term as text or
/// ETF. The table keeps no resource reference and is cleared on destruction.
/// A scope that may not make a reference from its id does not publish one either: whoever else
/// reads the id has a reference to nothing, not to what is in that scope.
pub(crate) unsafe fn serial_id(hdr: *mut ResourceHdr) -> u64 {
    let resource = &*hdr;
    if !resource.in_ref_table.load(Ordering::Acquire) && crate::scope::current().makes_identities() {
        let mut refs = ref_table().lock().unwrap_or_else(|e| e.into_inner());
        crate::account::allocations::shared(|| refs.insert(resource.ref_id, hdr as usize));
        resource.in_ref_table.store(true, Ordering::Release);
    }
    resource.ref_id
}

/// Takes one reference to a published resource if its last owner is still live.
/// A destructor also takes the table lock before freeing the object, so the
/// transition from zero to dead cannot race with acquisition.
pub(crate) fn acquire_ref(id: u64) -> Option<*mut ResourceHdr> {
    let refs = ref_table().lock().unwrap_or_else(|e| e.into_inner());
    let hdr = *refs.get(&id)? as *mut ResourceHdr;
    let keep = unsafe { (*hdr).offheap.refc() }
        .try_update(Ordering::Acquire, Ordering::Relaxed, |count| {
            count.checked_add(1).filter(|_| count != 0)
        })
        .is_ok();
    keep.then_some(hdr)
}

pub(crate) fn format_ref(f: &mut impl std::fmt::Write, id: u64) -> std::fmt::Result {
    write!(
        f,
        "#Ref<0.{}.{}.{}>",
        id >> 50,
        (id >> 18) as u32,
        id & ((1 << 18) - 1)
    )
}

/// `OffHeapHeader::destroy` of resources: destructor, monitors, free.
///
/// # Safety
/// Called once, when the last reference to resource `h` is dropped.
unsafe fn destroy_resource(h: *mut OffHeapHeader) {
    let hdr = h as *mut ResourceHdr;
    // SAFETY: the last reference is gone; `hdr` came from `alloc`.
    unsafe {
        if (*hdr).in_ref_table.load(Ordering::Acquire) {
            ref_table()
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .remove(&(*hdr).ref_id);
        }
        let rtype = &*(*hdr).rtype;
        if let Some(dtor) = rtype.callbacks().dtor {
            let mut env = ErlNifEnv::new(EnvKind::Callback);
            dtor(&mut env, obj_of(hdr));
        }
        if !(*hdr).monitors.is_null() {
            let mons = Box::from_raw((*hdr).monitors);
            let h = super::hooks();
            for m in mons.lock().unwrap_or_else(|e| e.into_inner()).iter() {
                h.demonitor_process(hdr, m);
            }
        }
        rtype.live.fetch_sub(1, Ordering::AcqRel);
        dealloc(hdr.cast(), resource_layout((*hdr).size).expect("allocated layout"));
    }
}

/// Records a monitor owned by `hdr` (used by `enif_monitor_process`).
///
/// # Safety
/// `hdr` must be a live resource.
pub unsafe fn add_monitor(hdr: *mut ResourceHdr, mon: ErlNifMonitor) {
    // SAFETY: caller holds a reference; the monitor list is created lazily.
    unsafe {
        if (*hdr).monitors.is_null() {
            (*hdr).monitors = Box::into_raw(Box::new(Mutex::new(Vec::new())));
        }
        (*(*hdr).monitors)
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push(mon);
    }
}

/// Removes a monitor; returns whether it was active.
///
/// # Safety
/// `hdr` must be a live resource.
pub unsafe fn remove_monitor(hdr: *mut ResourceHdr, mon: &ErlNifMonitor) -> bool {
    // SAFETY: caller holds a reference.
    unsafe {
        if (*hdr).monitors.is_null() {
            return false;
        }
        let mut v = (*(*hdr).monitors).lock().unwrap_or_else(|e| e.into_inner());
        match v.iter().position(|m| m == mon) {
            Some(i) => {
                v.swap_remove(i);
                true
            }
            None => false,
        }
    }
}

/// Delivers a process-down event to a resource's `down` callback (called by the
/// scheduler when a monitored process exits). Monitors do not keep the resource
/// alive: releasing the last reference demonitors through the runtime hooks.
///
/// # Safety
/// `hdr` must be a live resource holding monitor `mon`.
pub unsafe fn deliver_down(hdr: *mut ResourceHdr, pid: ErlNifPid, mon: ErlNifMonitor) {
    if !remove_monitor(hdr, &mon) {
        return;
    }
    // SAFETY: the monitor held a resource reference (taken in `enif_monitor_process`).
    unsafe {
        let rtype = &*(*hdr).rtype;
        if let Some(down) = rtype.callbacks().down {
            let mut env = ErlNifEnv::new(EnvKind::Callback);
            let mut p = pid;
            let mut m = mon;
            down(&mut env, obj_of(hdr), &mut p, &mut m);
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn cstring(s: &str) -> CString {
    CString::new(s.replace('\0', "")).expect("no interior NUL")
}

/// What others can see of this module's shared state (`rt_calls`), after a change of it if asked.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn world(change: bool) -> String {
    let mut r = registry().lock().unwrap_or_else(|e| e.into_inner());
    if change {
        r.types.insert(("rt_calls".into(), "control".into()), 0);
    }
    let mut all: Vec<_> = r.types.keys().cloned().collect();
    all.sort();
    format!("{all:?} {}", ref_table().lock().unwrap_or_else(|e| e.into_inner()).len())
}

#[cfg(all(test, not(target_arch = "wasm32")))]
#[test]
fn resource_layout_round_trips_across_the_mapping_threshold() {
    use super::api::{enif_alloc_resource, enif_release_resource, enif_sizeof_resource};
    let ty = ResourceType {
        module: String::new(),
        name: String::new(),
        init: RwLock::new(ErlNifResourceTypeInit {
            dtor: None, stop: None, down: None, members: 0, dyncall: None,
        }),
        live: AtomicUsize::new(0),
    };
    let edge = crate::carrier::SINGLE_BLOCK_THRESHOLD - HDR_SIZE;
    // SAFETY: the type outlives every resource, each with one reference.
    unsafe {
        for size in [0, 1, 15, 16, 17, edge - 1, edge, edge + 1] {
            let obj = enif_alloc_resource(&ty, size);
            assert!(!obj.is_null());
            assert!(obj.addr().is_multiple_of(align_of::<ResourceHdr>()));
            assert_eq!(enif_sizeof_resource(obj), size);
            assert_eq!(ty.live_objects(), 1);
            if size > 0 {
                obj.cast::<u8>().add(size - 1).write(42);
            }
            enif_release_resource(obj);
            assert_eq!(ty.live_objects(), 0);
        }
        assert!(enif_alloc_resource(&ty, usize::MAX).is_null());
        crate::fatal::fail_next::arm(4096);
        assert!(enif_alloc_resource(&ty, 4096).is_null());
        assert_eq!(ty.live_objects(), 0);
    }
}
