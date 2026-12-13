//! OTP 29 zlib NIFs. The original zlib.beam owns the Erlang API, options,
//! multi-slice loops, and input/output iolist shape.

use crate::bif_apps::adler32_update;
use crate::nif::api::enif_consume_timeslice;
use crate::nif::builtin::{self, integer, ok, Result};
use crate::nif::env::ErlNifEnv;
use crate::nif::ffi::ErlNifEntry;
use crate::nif::heap::{self, BinBlob, OwnedTerm, Term, View, NIL};
use crate::nif::ioq::ErlNifIOQueue;
use std::cell::RefCell;
use std::mem::MaybeUninit;
use std::ptr::{null, null_mut};
use std::sync::{Mutex, MutexGuard};
use zlib_rs::c_api::z_stream;
use zlib_rs::deflate::{self, DeflateStream};
use zlib_rs::inflate::{self, InflateStream};
use zlib_rs::{
    DeflateConfig, DeflateFlush, InflateConfig, InflateFlush, Method, ReturnCode, Strategy,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Direction {
    Deflate,
    Inflate,
}

#[derive(Clone, Copy)]
enum EndBehavior {
    Error,
    Reset,
    Cut,
}

/// Owns the initialized zlib-rs stream, with slices borrowed only during step.
/// The low-level Rust API exposes the same reset, dictionary, flush and parameter
/// operations that OTP calls. No zlib symbols are exposed to the host linker.
struct Codec {
    raw: z_stream,
    direction: Direction,
    end_behavior: EndBehavior,
    ended: bool,
    raw_deflate: bool,
    // Cleared when deflateParams changes how the stream was configured.
    deflate_config: Option<DeflateConfig>,
    inflate_config: Option<InflateConfig>,
}

const MAX_CHUNK_OUTPUT: usize = 16 * 1024;
type ChunkOutput = Option<Box<[MaybeUninit<u8>]>>;

thread_local! {
    static CHUNK_OUTPUT: RefCell<ChunkOutput> = const { RefCell::new(None) };

    // A single finished deflater per calling thread can retain its workspace.
    static IDLE_DEFLATER: RefCell<Option<Codec>> = const { RefCell::new(None) };
    static IDLE_INFLATER: RefCell<Option<Codec>> = const { RefCell::new(None) };
}

// The internal allocation moves with Codec and is exclusively accessed under
// Stream's mutex. Raw input/output pointers are cleared before each call returns.
unsafe impl Send for Codec {}

impl Codec {
    fn new(direction: Direction, end_behavior: EndBehavior) -> Self {
        Self {
            raw: z_stream::default(),
            direction,
            end_behavior,
            ended: false,
            raw_deflate: false,
            deflate_config: None,
            inflate_config: None,
        }
    }

    fn new_deflater(config: DeflateConfig) -> std::result::Result<Self, ReturnCode> {
        let cached = IDLE_DEFLATER
            .try_with(|idle| {
                let mut idle = idle.borrow_mut();
                if idle.as_ref().and_then(|codec| codec.deflate_config) == Some(config) {
                    idle.take()
                } else {
                    None
                }
            })
            .unwrap_or(None);
        if let Some(mut codec) = cached {
            // Full reset clears the match history and restores the initial
            // stream metadata, including the checksum and gzip header state.
            if codec.reset() == Ok(ReturnCode::Ok) {
                return Ok(codec);
            }
        }
        let mut codec = Self::new(Direction::Deflate, EndBehavior::Error);
        let code = deflate::init(&mut codec.raw, config);
        if code != ReturnCode::Ok {
            return Err(code);
        }
        codec.raw_deflate = config.window_bits < 0;
        codec.deflate_config = Some(config);
        Ok(codec)
    }

    fn new_inflater(
        config: InflateConfig,
        end_behavior: EndBehavior,
    ) -> std::result::Result<Self, ReturnCode> {
        let cached = IDLE_INFLATER
            .try_with(|idle| {
                let mut idle = idle.try_borrow_mut().ok()?;
                if idle.as_ref().and_then(|codec| codec.inflate_config) == Some(config) {
                    idle.take()
                } else {
                    None
                }
            })
            .ok()
            .flatten();
        if let Some(mut codec) = cached {
            // Window bits can be inferred from a previous header. Reload the
            // original configuration as well as clearing the dictionary.
            if codec.inflater().is_ok_and(|inflater| {
                inflate::reset_with_config(inflater, config) == ReturnCode::Ok
            }) {
                codec.ended = false;
                codec.end_behavior = end_behavior;
                return Ok(codec);
            }
        }
        let mut codec = Self::new(Direction::Inflate, end_behavior);
        let code = inflate::init(&mut codec.raw, config);
        if code != ReturnCode::Ok {
            return Err(code);
        }
        codec.inflate_config = Some(config);
        Ok(codec)
    }

    fn deflater(&mut self) -> Result<&mut DeflateStream<'_>> {
        if self.direction != Direction::Deflate {
            return Err("not_initialized");
        }
        // Initialization and release are private to Codec.
        unsafe { DeflateStream::from_stream_mut(&mut self.raw) }.ok_or("stream_error")
    }

    fn inflater(&mut self) -> Result<&mut InflateStream<'_>> {
        if self.direction != Direction::Inflate {
            return Err("not_initialized");
        }
        unsafe { InflateStream::from_stream_mut(&mut self.raw) }.ok_or("stream_error")
    }

    fn reset(&mut self) -> Result<ReturnCode> {
        let result = match self.direction {
            Direction::Deflate => deflate::reset(self.deflater()?),
            Direction::Inflate => inflate::reset(self.inflater()?),
        };
        self.ended = false;
        Ok(result)
    }

    fn finish(&mut self) -> Result<ReturnCode> {
        match self.direction {
            Direction::Deflate => Ok(match deflate::end(self.deflater()?) {
                Ok(_) => ReturnCode::Ok,
                Err(_) => ReturnCode::DataError,
            }),
            Direction::Inflate => {
                inflate::end(self.inflater()?);
                Ok(ReturnCode::Ok)
            }
        }
    }

    fn with_buffers<T>(
        &mut self,
        input: &[u8],
        output: &mut [MaybeUninit<u8>],
        f: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<(T, usize, usize)> {
        self.raw.next_in = input.as_ptr();
        self.raw.avail_in = u32::try_from(input.len()).map_err(|_| "stream_error")?;
        self.raw.next_out = output.as_mut_ptr().cast();
        self.raw.avail_out = u32::try_from(output.len()).map_err(|_| "stream_error")?;
        let result = f(self);
        let consumed = input.len() - self.raw.avail_in as usize;
        let produced = output.len() - self.raw.avail_out as usize;
        self.raw.next_in = null();
        self.raw.next_out = null_mut();
        self.raw.avail_in = 0;
        self.raw.avail_out = 0;
        Ok((result?, consumed, produced))
    }

    fn step(
        &mut self,
        input: &[u8],
        output: &mut [MaybeUninit<u8>],
        flush: i32,
    ) -> Result<(ReturnCode, usize, usize)> {
        self.with_buffers(input, output, |codec| match codec.direction {
            Direction::Deflate => {
                let flush = DeflateFlush::try_from(flush).map_err(|_| "stream_error")?;
                Ok(deflate::deflate(codec.deflater()?, flush))
            }
            Direction::Inflate => {
                let flush = InflateFlush::try_from(flush).map_err(|_| "stream_error")?;
                // The borrowed buffers are live through this synchronous call.
                Ok(unsafe { inflate::inflate(codec.inflater()?, flush) })
            }
        })
    }
}

impl Drop for Codec {
    fn drop(&mut self) {
        if !self.raw.state.is_null() {
            let _ = self.finish();
        }
    }
}

enum Mode {
    Idle,
    Active(Codec),
    Closed,
}

struct Stream {
    owner: Term,
    mode: Mode,
    input: ErlNifIOQueue,
    stash: Option<OwnedTerm>,
}

impl Stream {
    fn clear_input(&mut self) {
        self.input = ErlNifIOQueue::default();
        self.stash = None;
    }

    fn active(&mut self, direction: Direction) -> Result<&mut Codec> {
        match &mut self.mode {
            Mode::Active(codec) if codec.direction == direction => Ok(codec),
            _ => Err("not_initialized"),
        }
    }
}

type Resource = Mutex<Stream>;

pub(crate) fn entry() -> &'static ErlNifEntry {
    builtin::entry!(c"zlib", Some(builtin::load_resource::<Resource>);
        c"open_nif"/0 => open, 0;
        c"close_nif"/1 => close, 0;
        c"set_controller_nif"/2 => set_controller, 0;
        c"deflateInit_nif"/6 => deflate_init, 0;
        c"deflateSetDictionary_nif"/2 => deflate_dictionary, 0;
        c"deflateParams_nif"/3 => deflate_params, 0;
        c"deflateReset_nif"/1 => deflate_reset, 0;
        c"deflateEnd_nif"/1 => deflate_end, 0;
        c"deflate_nif"/4 => deflate_chunk, 0;
        c"inflateInit_nif"/3 => inflate_init, 0;
        c"inflateSetDictionary_nif"/2 => inflate_dictionary, 0;
        c"inflateGetDictionary_nif"/1 => get_dictionary, 0;
        c"inflateReset_nif"/1 => inflate_reset, 0;
        c"inflateEnd_nif"/1 => inflate_end, 0;
        c"inflate_nif"/4 => inflate_chunk, 0;
        c"enqueue_nif"/2 => enqueue, 0;
        c"setStash_nif"/2 => set_stash, 0;
        c"getStash_nif"/1 => get_stash, 0;
        c"clearStash_nif"/1 => clear_stash, 0;
    )
}

fn stream<'a>(env: &ErlNifEnv, arg: &'a Term) -> Result<MutexGuard<'a, Stream>> {
    // The load callback pairs this library with Resource.
    let resource = unsafe { builtin::get_resource::<Resource>(env, arg) }?;
    let guard = resource.lock().unwrap_or_else(|e| e.into_inner());
    if guard.owner != env.self_pid {
        return Err("not_on_controlling_process");
    }
    Ok(guard)
}

fn open(env: &mut ErlNifEnv, _: &[Term]) -> Result {
    let stream = Stream {
        owner: env.self_pid,
        mode: Mode::Idle,
        input: ErlNifIOQueue::default(),
        stash: None,
    };
    unsafe { builtin::make_resource(env, Mutex::new(stream)) }
}

fn close(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let mut stream = stream(env, &args[0])?;
    if matches!(stream.mode, Mode::Closed) {
        return Err("not_initialized");
    }
    stream.mode = Mode::Closed;
    stream.clear_input();
    Ok(heap::mk_atom("ok"))
}

fn set_controller(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    if !matches!(heap::view(args[1]), View::LocalPid(_)) {
        return Err("badarg");
    }
    stream(env, &args[0])?.owner = args[1];
    Ok(heap::mk_atom("ok"))
}

fn status(code: ReturnCode) -> Result {
    use ReturnCode::*;
    match code {
        Ok => std::result::Result::Ok(heap::mk_atom("ok")),
        StreamEnd => std::result::Result::Ok(heap::mk_atom("stream_end")),
        BufError => std::result::Result::Ok(heap::mk_atom("buf_error")),
        MemError => std::result::Result::Ok(heap::mk_atom("mem_error")),
        VersionError => std::result::Result::Ok(heap::mk_atom("version_error")),
        StreamError => Err("stream_error"),
        DataError => Err("data_error"),
        _ => std::result::Result::Ok(heap::mk_atom("unknown_error")),
    }
}

fn deflate_init(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let method: i32 = integer(args[2])?;
    if method != 8 {
        return Err("stream_error");
    }
    let config = DeflateConfig {
        level: integer(args[1])?,
        method: Method::Deflated,
        window_bits: integer(args[3])?,
        mem_level: integer(args[4])?,
        strategy: Strategy::try_from(integer::<i32>(args[5])?).map_err(|_| "stream_error")?,
    };
    let mut stream = stream(env, &args[0])?;
    if !matches!(stream.mode, Mode::Idle) {
        return Err("already_initialized");
    }
    match Codec::new_deflater(config) {
        Ok(codec) => {
            stream.mode = Mode::Active(codec);
            status(ReturnCode::Ok)
        }
        Err(code) => status(code),
    }
}

fn inflate_init(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let config = InflateConfig {
        window_bits: integer(args[1])?,
    };
    let end = match integer::<i32>(args[2])? {
        0 => EndBehavior::Error,
        1 => EndBehavior::Reset,
        2 => EndBehavior::Cut,
        _ => return Err("badarg"),
    };
    let mut stream = stream(env, &args[0])?;
    if !matches!(stream.mode, Mode::Idle) {
        return Err("already_initialized");
    }
    match Codec::new_inflater(config, end) {
        Ok(codec) => {
            stream.mode = Mode::Active(codec);
            status(ReturnCode::Ok)
        }
        Err(code) => status(code),
    }
}

fn deflate_dictionary(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let dictionary = heap::iodata_bytes(args[1]).ok_or("badarg")?;
    let mut stream = stream(env, &args[0])?;
    let codec = stream.active(Direction::Deflate)?;
    let code = deflate::set_dictionary(codec.deflater()?, &dictionary);
    if code != ReturnCode::Ok {
        return status(code);
    }
    #[allow(clippy::useless_conversion)] // c_ulong is narrower on wasm32.
    let adler = if codec.raw_deflate {
        u64::from(adler32_update(0, &dictionary))
    } else {
        u64::from(codec.raw.adler)
    };
    Ok(env.heap.uint(u64::from(adler as u32)))
}

fn inflate_dictionary(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let dictionary = heap::iodata_bytes(args[1]).ok_or("badarg")?;
    let mut stream = stream(env, &args[0])?;
    status(inflate::set_dictionary(
        stream.active(Direction::Inflate)?.inflater()?,
        &dictionary,
    ))
}

fn get_dictionary(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let mut stream = stream(env, &args[0])?;
    let codec = stream.active(Direction::Inflate)?;
    let mut dictionary = vec![0; 1 << 15];
    // One maximum-size deflate dictionary fits in the supplied allocation.
    let len = unsafe { inflate::get_dictionary(codec.inflater()?, dictionary.as_mut_ptr()) };
    Ok(env.heap.binary(&dictionary[..len]))
}

fn deflate_params(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let level = integer(args[1])?;
    let strategy = Strategy::try_from(integer::<i32>(args[2])?).map_err(|_| "stream_error")?;
    let mut stream = stream(env, &args[0])?;
    let codec = stream.active(Direction::Deflate)?;
    codec.deflate_config = None;
    // zlib.beam does a sync flush before calling this NIF. At that point
    // deflateParams may not emit anything.
    let (code, _, emitted) = codec.with_buffers(&[], &mut [MaybeUninit::uninit()], |codec| {
        Ok(deflate::params(codec.deflater()?, level, strategy))
    })?;
    if emitted != 0 {
        return Err("stream_error");
    }
    status(code)
}

fn reset(env: &mut ErlNifEnv, args: &[Term], direction: Direction) -> Result {
    let mut stream = stream(env, &args[0])?;
    let code = stream.active(direction)?.reset()?;
    stream.clear_input();
    status(code)
}

fn end(env: &mut ErlNifEnv, args: &[Term], direction: Direction) -> Result {
    let mut stream = stream(env, &args[0])?;
    let has_input = stream.input.len() != 0;
    let codec = stream.active(direction)?;
    let recycle = codec.ended
        && !has_input
        && (codec.deflate_config.is_some() || codec.inflate_config.is_some());
    let code = if recycle {
        ReturnCode::Ok
    } else {
        let incomplete = direction == Direction::Inflate && !codec.ended;
        let code = codec.finish()?;
        if code == ReturnCode::Ok && (incomplete || has_input) {
            ReturnCode::DataError
        } else {
            code
        }
    };
    let mode = std::mem::replace(&mut stream.mode, Mode::Idle);
    if let (true, Mode::Active(codec)) = (recycle, mode) {
        let slot = match direction {
            Direction::Deflate => &IDLE_DEFLATER,
            Direction::Inflate => &IDLE_INFLATER,
        };
        let _ = slot.try_with(|idle| {
            if let Ok(mut idle) = idle.try_borrow_mut() {
                *idle = Some(codec);
            }
        });
    }
    stream.clear_input();
    status(code)
}

fn deflate_reset(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    reset(env, args, Direction::Deflate)
}

fn inflate_reset(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    reset(env, args, Direction::Inflate)
}

fn deflate_end(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    end(env, args, Direction::Deflate)
}

fn inflate_end(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    end(env, args, Direction::Inflate)
}

fn deflate_chunk(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    chunk(env, args, Direction::Deflate)
}

fn inflate_chunk(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    chunk(env, args, Direction::Inflate)
}

fn chunk(env: &mut ErlNifEnv, args: &[Term], direction: Direction) -> Result {
    // The Erlang wrapper defines the per-call work budget. Validate it again at
    // the native boundary, even if an application reaches these private names.
    let input_limit = integer::<usize>(args[1])?;
    let output_size = integer::<usize>(args[2])?;
    if !(1..=8192).contains(&input_limit) || !(1..=MAX_CHUNK_OUTPUT).contains(&output_size) {
        return Err("badarg");
    }
    let flush = integer(args[3])?;
    let mut stream = stream(env, &args[0])?;
    let behavior = {
        let codec = stream.active(direction)?;
        (direction == Direction::Inflate && codec.ended).then_some(codec.end_behavior)
    };
    if stream.input.len() != 0 {
        match behavior {
            Some(EndBehavior::Error) => return Err("data_error"),
            Some(EndBehavior::Reset) => {
                let code = stream.active(direction)?.reset()?;
                if code != ReturnCode::Ok {
                    return status(code);
                }
            }
            Some(EndBehavior::Cut) => stream.clear_input(),
            None => {}
        }
    }
    let Stream { mode, input, .. } = &mut *stream;
    let Mode::Active(codec) = mode else {
        return Err("not_initialized");
    };
    with_chunk_output(|out| {
        chunk_output(env, codec, input, input_limit, out, output_size, flush)
    })
}

fn with_chunk_output<T>(mut use_output: impl FnMut(&mut ChunkOutput) -> T) -> T {
    let reused = CHUNK_OUTPUT.try_with(|scratch| {
        let mut bytes = scratch.try_borrow_mut().ok()?;
        Some(use_output(&mut bytes))
    });
    if let Ok(Some(result)) = reused {
        return result;
    }
    // A nested call or TLS teardown still needs its own output storage.
    use_output(&mut None)
}

fn chunk_buffer(output: &mut ChunkOutput) -> &mut [MaybeUninit<u8>] {
    output.get_or_insert_with(|| Box::new_uninit_slice(MAX_CHUNK_OUTPUT))
}

fn chunk_output(
    env: &mut ErlNifEnv,
    codec: &mut Codec,
    input: &mut ErlNifIOQueue,
    input_limit: usize,
    out: &mut ChunkOutput,
    output_size: usize,
    flush: i32,
) -> Result {
    let buffer = &mut chunk_buffer(out)[..output_size];
    let (code, consumed, emitted) = progress(codec, input, input_limit, buffer, flush)?;
    if consumed != 0 || emitted != 0 {
        let percent = (100 * consumed / input_limit).max(1) as i32;
        unsafe { enif_consume_timeslice(env, percent) };
    }
    let remaining = input.len();
    match code {
        ReturnCode::Ok | ReturnCode::BufError | ReturnCode::NeedDict => {}
        ReturnCode::StreamEnd => codec.ended = true,
        other => return status(other),
    }
    if consumed == 0 && emitted == 0 && remaining != 0 && code != ReturnCode::NeedDict {
        return Err("data_error");
    }
    let output = if emitted == 0 {
        NIL
    } else {
        let bytes = if emitted == MAX_CHUNK_OUTPUT {
            // The codec filled the allocation. Transfer it to the binary and
            // leave the scratch slot empty for the next chunk.
            let buffer = out.take().expect("chunk output is allocated");
            let bytes = unsafe { buffer.assume_init() }.into_vec();
            // `from_vec` may copy the bytes elsewhere and free the vector: the binary names
            // them by offset in the blob, not by the vector's address.
            env.heap.refc_binary_owned(BinBlob::from_vec(bytes), 0, emitted)
        } else {
            // The codec initializes the prefix it reports as emitted.
            let bytes = unsafe { initialized_prefix(buffer, emitted) };
            env.heap.binary(bytes)
        };
        env.heap.list(&[bytes])
    };
    Ok(if code == ReturnCode::NeedDict {
        #[allow(clippy::useless_conversion)] // c_ulong is narrower on wasm32.
        let adler = env.heap.uint(u64::from(codec.raw.adler));
        env.heap
            .tuple(&[heap::mk_atom("need_dictionary"), adler, output])
    } else {
        let tag = if remaining == 0 && emitted < output_size {
            "finished"
        } else {
            "continue"
        };
        env.heap.tuple(&[heap::mk_atom(tag), output])
    })
}

fn progress(
    codec: &mut Codec,
    input: &mut ErlNifIOQueue,
    input_limit: usize,
    out: &mut [MaybeUninit<u8>],
    flush: i32,
) -> Result<(ReturnCode, usize, usize)> {
    let (mut consumed, mut emitted, mut result) = (0, 0, ReturnCode::Ok);
    while consumed < input_limit && emitted < out.len() {
        let Some(piece) = input.chunks().next() else {
            break;
        };
        let piece = &piece[..piece.len().min(input_limit - consumed)];
        let (status, used, made) = codec.step(piece, &mut out[emitted..], 0)?;
        input.dequeue(used);
        consumed += used;
        emitted += made;
        result = status;
        if result != ReturnCode::Ok || used == 0 || made != 0 && emitted == out.len() {
            break;
        }
    }
    if result == ReturnCode::Ok && input.len() == 0 && emitted < out.len() {
        let (status, _, made) = codec.step(&[], &mut out[emitted..], flush)?;
        result = status;
        emitted += made;
    }
    Ok((result, consumed, emitted))
}

// The caller must ensure the first `len` bytes were initialized.
unsafe fn initialized_prefix(output: &[MaybeUninit<u8>], len: usize) -> &[u8] {
    let prefix = &output[..len];
    unsafe { std::slice::from_raw_parts(prefix.as_ptr().cast(), prefix.len()) }
}

fn enqueue(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let mut stream = stream(env, &args[0])?;
    if !matches!(stream.mode, Mode::Active(_)) {
        return Err("not_initialized");
    }
    let tail = stream.input.enqueue_iovec(args[1], 8192).ok_or("badarg")?;
    Ok(if tail == NIL {
        heap::mk_atom("ok")
    } else {
        env.heap.tuple(&[heap::mk_atom("continue"), tail])
    })
}

fn get_stash(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let stream = stream(env, &args[0])?;
    Ok(if let Some(stash) = &stream.stash {
        let term = heap::copy_term(stash.term(), &mut env.heap);
        ok(env, term)
    } else {
        heap::mk_atom("empty")
    })
}

fn set_stash(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let mut stream = stream(env, &args[0])?;
    if stream.stash.is_some() {
        return Err("error");
    }
    stream.stash = Some(OwnedTerm::new(args[1]));
    Ok(heap::mk_atom("ok"))
}

fn clear_stash(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    if stream(env, &args[0])?.stash.take().is_none() {
        return Err("error");
    }
    Ok(heap::mk_atom("ok"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A chunk whose output fills `MAX_CHUNK_OUTPUT` hands its buffer to the binary
    /// (`BinBlob::from_vec`, which copies a buffer of a page or more into a carrier and frees
    /// it). The binary must hold exactly the codec's bytes, as one refc binary over its blob:
    /// not a sub-binary at an address kept from the freed buffer.
    #[test]
    fn a_full_output_chunk_is_the_codecs_bytes() {
        use crate::nif::env::{EnvKind, ErlNifEnv};

        // 64 KiB that deflate cannot shrink: both directions produce more than one chunk.
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let payload: Vec<u8> = (0..64 * 1024)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                (state >> 24) as u8
            })
            .collect();

        fn whole(codec: &mut Codec, input: &[u8]) -> Vec<u8> {
            let mut out = vec![MaybeUninit::uninit(); 256 * 1024];
            let (code, used, made) = codec
                .step(input, &mut out, DeflateFlush::Finish as i32)
                .expect("deflate");
            assert_eq!((code, used), (ReturnCode::StreamEnd, input.len()));
            unsafe { initialized_prefix(&out, made) }.to_vec()
        }

        // The first chunk of output, all of `input` within the call's input budget.
        fn first_chunk(
            env: &mut ErlNifEnv,
            codec: &mut Codec,
            input: &[u8],
            flush: i32,
        ) -> Vec<u8> {
            let mut queue = ErlNifIOQueue::default();
            let bin = env.heap.binary(input);
            let bin = env.heap.list(&[bin]);
            assert!(queue.enqueue_iovec(bin, usize::MAX).is_some());
            let mut out: ChunkOutput = None;
            let result = chunk_output(
                env,
                codec,
                &mut queue,
                input.len(),
                &mut out,
                MAX_CHUNK_OUTPUT,
                flush,
            )
            .expect("chunk");
            let elems = heap::tuple_elems(result).expect("tuple");
            let (chunk, rest) = heap::cons_parts(elems[1]);
            assert_eq!(rest, NIL);
            let (root, off) = crate::binary::unwrap_root(crate::term::Eterm(chunk));
            assert_eq!(
                (root.0, off),
                (chunk, 0),
                "the chunk is one refc binary, not a sub-binary"
            );
            heap::binary_bytes(chunk).expect("binary").to_vec()
        }

        let mut env = ErlNifEnv::new(EnvKind::Independent);
        // zlib, gzip and raw streams.
        for window_bits in [15, 31, -15] {
            let config = DeflateConfig {
                window_bits,
                ..DeflateConfig::default()
            };
            let compressed = whole(&mut Codec::new_deflater(config).expect("deflate"), &payload);

            let mut inflater = Codec::new_inflater(InflateConfig { window_bits }, EndBehavior::Cut)
                .expect("inflate");
            let got = first_chunk(
                &mut env,
                &mut inflater,
                &compressed,
                InflateFlush::NoFlush as i32,
            );
            assert!(
                got == payload[..MAX_CHUNK_OUTPUT],
                "inflate, window bits {window_bits}"
            );

            let mut deflater = Codec::new_deflater(config).expect("deflate");
            let got = first_chunk(
                &mut env,
                &mut deflater,
                &payload,
                DeflateFlush::Finish as i32,
            );
            assert!(
                got == compressed[..MAX_CHUNK_OUTPUT],
                "deflate, window bits {window_bits}"
            );
        }
    }

    #[test]
    fn chunk_output_reuses_storage_and_allows_nested_calls() {
        let first = with_chunk_output(|outer| {
            let outer = chunk_buffer(outer);
            outer[0].write(17);
            with_chunk_output(|inner| {
                let inner = chunk_buffer(inner);
                assert_ne!(outer.as_ptr(), inner.as_ptr());
                inner[0].write(29);
            });
            assert_eq!(unsafe { outer[0].assume_init() }, 17);
            outer.as_ptr()
        });

        with_chunk_output(|next| {
            let next = chunk_buffer(next);
            assert_eq!(next.as_ptr(), first);
            assert_eq!(unsafe { next[0].assume_init() }, 17);
        });
    }

    #[test]
    fn finished_inflater_reuse_reloads_the_header_and_end_behavior() {
        fn encode(window_bits: i32, data: &[u8]) -> Vec<u8> {
            let config = DeflateConfig {
                window_bits,
                ..DeflateConfig::default()
            };
            let mut encoder = Codec::new_deflater(config).expect("deflate init");
            let mut output = [MaybeUninit::uninit(); 512];
            let (code, consumed, written) = encoder
                .step(data, &mut output, DeflateFlush::Finish as i32)
                .expect("deflate");
            assert_eq!(code, ReturnCode::StreamEnd);
            assert_eq!(consumed, data.len());
            unsafe { initialized_prefix(&output, written) }.to_vec()
        }

        let config = InflateConfig { window_bits: 0 };
        let mut first = Codec::new_inflater(config, EndBehavior::Cut).expect("inflate init");
        let mut output = [MaybeUninit::uninit(); 512];
        let first_bytes = b"the first independent stream";
        let second_bytes = b"the next stream has a different header and dictionary state";
        let first_input = encode(9, first_bytes);
        let second_input = encode(15, second_bytes);
        let (code, used, written) = first
            .step(&first_input, &mut output, InflateFlush::NoFlush as i32)
            .expect("inflate");
        assert_eq!((code, used), (ReturnCode::StreamEnd, first_input.len()));
        assert_eq!(unsafe { initialized_prefix(&output, written) }, first_bytes);

        let allocation = first.raw.state;
        first.ended = true;
        IDLE_INFLATER.with(|idle| idle.replace(Some(first)));
        let other = InflateConfig { window_bits: -15 };
        let unmatched = Codec::new_inflater(other, EndBehavior::Cut).expect("different window");
        assert_ne!(unmatched.raw.state, allocation);

        let mut reused = Codec::new_inflater(config, EndBehavior::Error).expect("reuse inflate");
        assert_eq!(reused.raw.state, allocation);
        assert!(!reused.ended);
        assert!(matches!(reused.end_behavior, EndBehavior::Error));
        let (code, used, written) = reused
            .step(&second_input, &mut output, InflateFlush::NoFlush as i32)
            .expect("inflate");
        assert_eq!((code, used), (ReturnCode::StreamEnd, second_input.len()));
        assert_eq!(unsafe { initialized_prefix(&output, written) }, second_bytes);
    }

    #[test]
    fn finished_deflater_can_be_reused_as_a_fresh_stream() {
        fn compress(codec: &mut Codec, input: &[u8]) -> Vec<u8> {
            let mut output = [MaybeUninit::uninit(); 512];
            let (status, consumed, written) = codec
                .step(input, &mut output, DeflateFlush::Finish as i32)
                .expect("deflate");
            assert_eq!(status, ReturnCode::StreamEnd);
            assert_eq!(consumed, input.len());
            unsafe { initialized_prefix(&output, written) }.to_vec()
        }

        for window_bits in [-15, 15, 31] {
            let config = DeflateConfig {
                window_bits,
                ..DeflateConfig::default()
            };
            let mut fresh = Codec::new_deflater(config).expect("fresh stream");
            let expected = compress(&mut fresh, b"second message second message");
            let mut first = Codec::new_deflater(config).expect("first stream");
            compress(&mut first, b"first message with unrelated history");
            let allocation = first.raw.state;
            IDLE_DEFLATER.with(|idle| idle.replace(Some(first)));

            let other = DeflateConfig { level: 1, ..config };
            let alternate = Codec::new_deflater(other).expect("different configuration");
            assert_ne!(alternate.raw.state, allocation);

            let mut reused = Codec::new_deflater(config).expect("reset stream");
            assert_eq!(reused.raw.state, allocation);
            assert_eq!(compress(&mut reused, b"second message second message"), expected);
        }
    }
}
