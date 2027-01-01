//! ML-DSA-87 (FIPS 204) for the Wasm `crypto` subset: `generate_key/2`, `sign/4` and `verify/5`
//! with `mldsa87`, as OTP 29 gives them over OpenSSL 3.5 (`pkey.c`, `evp.c`). Keys and signatures
//! are the standard's encodings, the context is empty and signing takes 32 random bytes.

use crate::bif::{set_trap, take_trap, Exc, BIF_CRYPTO_MLDSA};
#[cfg(any(target_arch = "wasm32", test))]
use crate::bif::{charge, BifResult};
use crate::bif_apps::IodataWalk;
#[cfg(any(target_arch = "wasm32", test))]
use crate::bif_apps::IODATA_BYTES_PER_RED;
use crate::binary::borrow_binary;
use crate::bif_crypto::{atom_is, nif_error};
#[cfg(any(target_arch = "wasm32", test))]
use crate::heap;
use crate::process::Process;
use crate::term::Eterm;
use fips204::ml_dsa_87::{PrivateKey, PublicKey, KG, PK_LEN, SIG_LEN, SK_LEN};
use fips204::traits::{KeyGen, SerDes, Signer, Verifier};
use std::borrow::Cow;

/// What a key or signature operation costs, one to three milliseconds: a whole slice. Its message
/// is hashed besides.
const OPERATION_REDS: i64 = 4000;

#[cfg(any(target_arch = "wasm32", test))]
fn charge_operation(p: &mut Process, message: &[u8]) {
    charge(p, OPERATION_REDS + (message.len() / IODATA_BYTES_PER_RED) as i64);
}

fn key_pair(seed: &[u8; 32]) -> ([u8; PK_LEN], [u8; SK_LEN]) {
    let (public, private) = KG::keygen_from_seed(seed);
    (public.into_bytes(), private.into_bytes())
}

/// The private key of an encoded key, or of the seed it was generated from.
fn private_key(bytes: &[u8], seed: bool) -> Option<PrivateKey> {
    if seed {
        return Some(KG::keygen_from_seed(bytes.try_into().ok()?).1);
    }
    PrivateKey::try_from_bytes(bytes.try_into().ok()?).ok()
}

fn sign_message(key: &PrivateKey, message: &[u8], random: &[u8; 32]) -> Option<[u8; SIG_LEN]> {
    key.try_sign_with_seed(random, message, &[]).ok()
}

/// `None` for a public key that is not one.
fn verify_message(key: &[u8], message: &[u8], signature: &[u8]) -> Option<bool> {
    let key = PublicKey::try_from_bytes(key.try_into().ok()?).ok()?;
    let Ok(signature) = signature.try_into() else {
        return Some(false);
    };
    Some(key.verify(message, signature, &[]))
}

fn bad_key(p: &mut Process) -> Exc {
    nif_error(p, "error", "pkey.c", 649, "Can't create PKEY fromdata")
}

fn key_bytes(p: &mut Process, key: Eterm) -> Result<Cow<'static, [u8]>, Exc> {
    // OTP says "public" for both.
    borrow_binary(key).ok_or_else(|| nif_error(p, "error", "pkey.c", 621, "Invalid public key"))
}

#[cfg(any(target_arch = "wasm32", test))]
fn random() -> Result<[u8; 32], Exc> {
    let mut bytes = [0; 32];
    crate::sys::random::fill(&mut bytes)
        .map_err(|_| Exc::error(Eterm::from_atom(crate::atom::intern("low_entropy"))))?;
    Ok(bytes)
}

/// `crypto:generate_key(mldsa87, [])`: `{PublicKey, PrivateKey}`.
#[cfg(any(target_arch = "wasm32", test))]
pub fn generate_key(p: &mut Process, x: &[Eterm]) -> BifResult {
    if !atom_is(x[0], "mldsa87") {
        return Err(nif_error(p, "notsup", "evp.c", 259, "Unsupported key type"));
    }
    if x[1] != Eterm::NIL {
        return Err(Exc::error(Eterm::from_atom(crate::atom::intern("function_clause"))));
    }
    let (public, private) = key_pair(&random()?);
    charge(p, OPERATION_REDS);
    let public = heap::make_binary(p, &public);
    let private = heap::make_binary(p, &private);
    Ok(heap::make_tuple(p, &[public, private]))
}

/// The message, read across slices as its iodata is walked.
struct MessageJob {
    walk: IodataWalk,
    message: Vec<u8>,
}

/// Checks the algorithm and digest type, and reads the message: `Msg` or `{digest, Msg}`, which
/// without a digest type is the message too.
fn message(p: &mut Process, x: &[Eterm]) -> Result<Vec<u8>, Exc> {
    let mut job = match take_trap::<MessageJob>(p, BIF_CRYPTO_MLDSA) {
        Some(job) => *job,
        None => {
            if !atom_is(x[0], "mldsa87") {
                return Err(nif_error(p, "notsup", "pkey.c", 230, "Unsupported algorithm"));
            }
            if !atom_is(x[1], "none") {
                return Err(nif_error(p, "badarg", "pkey.c", 278, "Bad digest type"));
            }
            let data = match x[2] {
                data if data.is_tuple() => match *data.tuple_elems() {
                    [tag, data] if atom_is(tag, "digest") => data,
                    [_, _] => {
                        let message = "Expected 'digest' as head";
                        return Err(nif_error(p, "badarg", "pkey.c", 331, message));
                    }
                    _ => return Err(nif_error(p, "badarg", "pkey.c", 329, "Bad list")),
                },
                data => data,
            };
            MessageJob { walk: IodataWalk::new(data), message: Vec::new() }
        }
    };
    let MessageJob { walk, message } = &mut job;
    match walk.collect(p, message) {
        Ok(true) => Ok(job.message),
        Ok(false) => Err(set_trap(p, BIF_CRYPTO_MLDSA, job)),
        Err(_) => {
            let message = "Expected a binary or a list";
            Err(nif_error(p, "badarg", "pkey.c", 346, message))
        }
    }
}

/// `crypto:sign(mldsa87, none, Msg, Key)`, where `Key` is a private key, `{expandedkey, Key}` or
/// `{seed, Seed}`.
#[cfg(any(target_arch = "wasm32", test))]
pub fn sign(p: &mut Process, x: &[Eterm]) -> BifResult {
    let message = message(p, x)?;
    let (key, seed) = match x[3] {
        key if key.is_tuple() => match *key.tuple_elems() {
            [kind, key] if atom_is(kind, "seed") => (key, true),
            [kind, key] if atom_is(kind, "expandedkey") => (key, false),
            _ => return Err(nif_error(p, "badarg", "pkey.c", 556, "Invalid key tuple format")),
        },
        key => (key, false),
    };
    let key = key_bytes(p, key)?;
    let Some(key) = private_key(&key, seed) else {
        return Err(bad_key(p));
    };
    let signature = sign_message(&key, &message, &random()?);
    charge_operation(p, &message);
    match signature {
        Some(signature) => Ok(heap::make_binary(p, &signature)),
        None => Err(nif_error(p, "error", "pkey.c", 884, "Can't EVP_PKEY_sign")),
    }
}

/// `crypto:verify(mldsa87, none, Msg, Signature, PublicKey)`.
#[cfg(any(target_arch = "wasm32", test))]
pub fn verify(p: &mut Process, x: &[Eterm]) -> BifResult {
    let message = message(p, x)?;
    let Some(signature) = borrow_binary(x[3]) else {
        return Err(nif_error(p, "badarg", "pkey.c", 1041, "Expected a binary"));
    };
    let key = key_bytes(p, x[4])?;
    let valid = verify_message(&key, &message, &signature);
    charge_operation(p, &message);
    valid.map(Eterm::from_bool).ok_or_else(|| bad_key(p))
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha256};

    fn sha256(bytes: &[u8]) -> String {
        Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
    }

    /// OpenSSL 3.5.10 gives these for the seed 00..1f (`genpkey -pkeyopt hexseed`) and the
    /// signing randomness 20..3f (`pkeyutl -sign -rawin -pkeyopt hextest-entropy`).
    #[test]
    fn keys_and_signatures_are_openssls() {
        let seed: [u8; 32] = std::array::from_fn(|i| i as u8);
        let random: [u8; 32] = std::array::from_fn(|i| 32 + i as u8);
        let (public, private) = key_pair(&seed);
        assert_eq!(sha256(&public), "91dc389cfaa01470b7f66eee45a4ae9026d154817c754dfe22298b3fa241ffcd");
        assert_eq!(sha256(&private), "764d3e223ed90c07bc91a0ab6ecd170e5c66ffe39f7039298596039a36005435");
        for key in [private_key(&private, false), private_key(&seed, true)] {
            let signature = sign_message(&key.unwrap(), b"beamc", &random).unwrap();
            assert_eq!(sha256(&signature), "87c7546a2e76d427fa82fbd4642285d47f27db6a58bdd9cc5b7bf608f61cc192");
            assert_eq!(verify_message(&public, b"beamc", &signature), Some(true));
            assert_eq!(verify_message(&public, b"beamC", &signature), Some(false));
            assert_eq!(verify_message(&public, b"beamc", &signature[1..]), Some(false));
            assert_eq!(verify_message(&public[1..], b"beamc", &signature), None);
        }
        assert!(private_key(&private[1..], false).is_none());
        assert!(private_key(&private, true).is_none());
    }
}
