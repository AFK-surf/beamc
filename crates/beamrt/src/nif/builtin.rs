//! Adapters for runtime-owned OTP NIF libraries. The ordinary NIF loader and
//! scheduler handle their exports, resource lifetimes, and dirty calls.

use super::env::ErlNifEnv;
use super::ffi::{ErlNifResourceTypeInit, ERL_NIF_RT_CREATE};
use super::heap::{self, Term, View, NON_VALUE};
use super::resource::{self, ResourceType};
use crate::account::Held;
use crate::bif::Exc;
use crate::process::Process;
use crate::term::Eterm;
use core::ffi::{c_int, c_void};
use core::marker::PhantomData;
use std::sync::{atomic::AtomicUsize, RwLock};

pub type Result<T = Term> = std::result::Result<T, &'static str>;

pub fn raise(env: &mut ErlNifEnv, reason: &str) -> Term {
    env.exception = heap::mk_atom(reason);
    NON_VALUE
}

pub fn ok(env: &mut ErlNifEnv, value: Term) -> Term {
    env.heap.tuple(&[heap::mk_atom("ok"), value])
}

pub fn integer<T: TryFrom<i128>>(term: Term) -> Result<T> {
    heap::int_value(term)
        .and_then(|value| T::try_from(value).ok())
        .ok_or("badarg")
}

pub unsafe extern "C" fn load_resource<T: Send + Sync>(
    env: *mut ErlNifEnv,
    private: *mut *mut c_void,
    _info: Term,
) -> c_int {
    // The loader supplies a live load environment and a private-data slot.
    let ty = resource::open_type(
        &*env,
        None,
        "state",
        resource_init::<T>(),
        ERL_NIF_RT_CREATE,
        None,
    );
    *private = ty.cast_mut().cast();
    if ty.is_null() {
        -1
    } else {
        0
    }
}

fn resource_init<T>() -> ErlNifResourceTypeInit {
    const { assert!(align_of::<T>() <= align_of::<resource::ResourceHdr>()) };
    ErlNifResourceTypeInit {
        dtor: Some(drop_resource::<T>),
        stop: None,
        down: None,
        members: 1,
        dyncall: None,
    }
}

unsafe extern "C" fn drop_resource<T>(_: *mut ErlNifEnv, obj: *mut c_void) {
    obj.cast::<T>().drop_in_place();
}

fn resource_type(env: &ErlNifEnv) -> Result<*const ResourceType> {
    let ty = env
        .module()
        .ok_or("badarg")?
        .priv_data()
        .cast::<ResourceType>();
    if ty.is_null() {
        Err("badarg")
    } else {
        Ok(ty)
    }
}

/// The NIF library must use the same state type for its load, make, and get calls.
pub unsafe fn make_resource<T: Send + Sync>(env: &mut ErlNifEnv, value: T) -> Result {
    let hdr = allocate(resource_type(env)?, value).ok_or("system_limit")?;
    let term = env.heap.resource(hdr);
    resource::release(hdr);
    Ok(term)
}

unsafe fn allocate<T>(ty: *const ResourceType, value: T) -> Option<*mut resource::ResourceHdr> {
    let obj = resource::alloc(ty, size_of::<T>()).cast::<T>();
    if obj.is_null() {
        return None;
    }
    obj.write(value);
    Some(resource::hdr_of(obj.cast()))
}

/// The live argument owns a reference for the duration of the call. The NIF
/// library must supply its state type.
pub unsafe fn get_resource<'a, T: Send + Sync>(env: &ErlNifEnv, arg: &'a Term) -> Result<&'a T> {
    let View::Resource(hdr) = heap::view(*arg) else {
        return Err("badarg");
    };
    if (*hdr).rtype != resource_type(env)? {
        return Err("badarg");
    }
    Ok(&*resource::obj_of(hdr).cast::<T>())
}

/// A process-heap magic reference whose identity carries a typed Rust payload.
/// The type is static and its payload is reclaimed by the ordinary GC off-heap list.
pub struct MagicRef<T> {
    ty: ResourceType,
    payload: PhantomData<T>,
}

struct Payload<T> {
    value: T,
    /// All of the resource, for the scope it was made in.
    _held: Held,
}

/// Bytes of a resource's entry in the table of those whose references were made text.
const REF_TABLE_BYTES: usize = 64;

impl<T: Send + Sync> MagicRef<T> {
    pub fn new(name: &str) -> Self {
        Self {
            ty: ResourceType {
                module: "beamrt".into(),
                name: name.into(),
                init: RwLock::new(resource_init::<Payload<T>>()),
                live: AtomicUsize::new(0),
            },
            payload: PhantomData,
        }
    }

    pub fn make(&'static self, p: &mut Process, value: T) -> std::result::Result<Eterm, Exc> {
        self.make_owning(p, value, 0)
    }

    /// [`MagicRef::make`] for a payload that owns `owned_bytes` in separate allocations,
    /// charged to the holders' binary heaps (see `ResourceHdr::owned_bytes`) and to the scope.
    pub fn make_owning(
        &'static self,
        p: &mut Process,
        value: T,
        owned_bytes: usize,
    ) -> std::result::Result<Eterm, Exc> {
        let held = Held::new(resource::HDR_SIZE + size_of::<Payload<T>>() + REF_TABLE_BYTES + owned_bytes);
        // SAFETY: the payload and destructor share T and the type outlives every term.
        unsafe {
            let hdr = allocate(&self.ty, Payload { value, _held: held }).ok_or_else(Exc::system_limit)?;
            (*hdr).owned_bytes = owned_bytes;
            let term = crate::nif_bridge::make_resource(p, hdr);
            resource::release(hdr);
            Ok(term)
        }
    }

    /// [`MagicRef::make`] with memory of `heap`'s, the resource charged to nobody; `None` if there
    /// is none.
    pub(crate) fn make_in(&'static self, heap: &mut impl crate::heap::TermAlloc, value: T) -> Option<Eterm> {
        // SAFETY: as in `make_owning`.
        unsafe {
            let hdr = allocate(&self.ty, Payload { value, _held: Held::uncharged() })?;
            let term = crate::term::make_resource_box(heap, hdr.cast());
            resource::release(hdr);
            Some(term)
        }
    }

    pub fn get<'a>(&'static self, term: &'a Eterm) -> Option<&'a T> {
        let hdr = term.resource_ref()?;
        // SAFETY: the term owns a reference and equality verifies the payload type.
        unsafe {
            core::ptr::eq((*hdr).rtype, &self.ty).then(|| &(*resource::obj_of(hdr).cast::<Payload<T>>()).value)
        }
    }
}

macro_rules! entry {
    ($name:literal, $load:expr; $($f:literal / $arity:literal => $handler:path, $flags:expr);+ $(;)?) => {{
        use $crate::nif::ffi::{ErlNifEntry, ErlNifFunc, ErlNifTerm, ErlNifEnv, ErlNifResourceTypeInit};
        static FUNCTIONS: &[ErlNifFunc] = &[$({
            unsafe extern "C" fn call(
                env: *mut ErlNifEnv,
                argc: core::ffi::c_int,
                argv: *const ErlNifTerm,
            ) -> ErlNifTerm {
                let env = unsafe { &mut *env };
                if argc != $arity {
                    return $crate::nif::builtin::raise(env, "badarg");
                }
                let args = if argc == 0 {
                    &[]
                } else {
                    // SAFETY: NIF dispatch provides argc live term words.
                    unsafe { core::slice::from_raw_parts(argv.cast::<u64>(), argc as usize) }
                };
                match $handler(env, args) {
                    Ok(term) => term,
                    Err(reason) => $crate::nif::builtin::raise(env, reason),
                }
            }
            ErlNifFunc {
                name: $f.as_ptr(),
                arity: $arity,
                fptr: Some(call),
                flags: $flags,
            }
        }),+];
        static ENTRY: ErlNifEntry = ErlNifEntry {
            major: $crate::nif::ffi::ERL_NIF_MAJOR_VERSION,
            minor: $crate::nif::ffi::ERL_NIF_MINOR_VERSION,
            name: $name.as_ptr(),
            num_of_funcs: FUNCTIONS.len() as core::ffi::c_int,
            funcs: FUNCTIONS.as_ptr().cast_mut(),
            load: $load,
            reload: None,
            upgrade: None,
            unload: None,
            vm_variant: c"beam.vanilla".as_ptr(),
            options: 0,
            sizeof_erl_nif_resource_type_init: size_of::<ErlNifResourceTypeInit>(),
            min_erts: c"erts-14.0".as_ptr(),
        };
        &ENTRY
    }};
}

pub(crate) use entry;
