//! Uniqueness of table keys for the structural validator. The keys are sorted, and every
//! sorted result is then checked directly (`is_sorted_copy`, `is_name_order`): a result that
//! fails the check is rejected, so no proof depends on the sorts being correct.
//!
//! The sorts are a second copy of the lifter's (`ssa::atoms::sort_pairs`, `sort_by_name`):
//! the decoder's extraction translates loops to recursive functions (`extract.sh`, slice
//! `beam`), where the lifter's `take_left` (a comparison computed inside an `if`) loses its
//! `Bool` type, and the sorts cannot be opaque there because the decoding proofs of concrete
//! fixtures evaluate `validate_module`. The merges below only assign literal `true`/`false`.

use alloc::string::String;
use alloc::vec::Vec;

/// Three-way comparison of two byte strings (lexicographic, shorter first on a common prefix).
pub fn cmp_bytes(a: &[u8], b: &[u8]) -> i32 {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i = 0;
    let mut res = 0;
    while i < n && res == 0 {
        if a[i] < b[i] {
            res = -1;
        } else if a[i] > b[i] {
            res = 1;
        }
        i += 1;
    }
    if res != 0 {
        res
    } else if a.len() < b.len() {
        -1
    } else if a.len() > b.len() {
        1
    } else {
        0
    }
}

fn merge_keyed(src: &[(u64, u32)], dst: &mut [(u64, u32)], lo: usize, mid: usize, hi: usize) {
    let mut i = lo;
    let mut j = mid;
    let mut k = lo;
    while k < hi {
        let mut take_left = false;
        if i < mid {
            if j < hi {
                if src[i].0 <= src[j].0 {
                    take_left = true;
                }
            } else {
                take_left = true;
            }
        }
        if take_left {
            dst[k] = src[i];
            i += 1;
        } else {
            dst[k] = src[j];
            j += 1;
        }
        k += 1;
    }
}

/// Stable bottom-up merge sort of `(key, payload)` pairs by `key`.
pub fn sort_keyed(v: &mut [(u64, u32)]) {
    let n = v.len();
    let mut buf: Vec<(u64, u32)> = Vec::new();
    buf.resize(n, (0, 0));
    let mut width = 1;
    while width < n {
        let mut lo = 0;
        while lo < n {
            let mid = if lo + width < n { lo + width } else { n };
            let hi = if lo + 2 * width < n {
                lo + 2 * width
            } else {
                n
            };
            merge_keyed(v, &mut buf, lo, mid, hi);
            lo += 2 * width;
        }
        let mut k = 0;
        while k < n {
            v[k] = buf[k];
            k += 1;
        }
        width *= 2;
    }
}

fn merge_by_name(src: &[u32], dst: &mut [u32], lo: usize, mid: usize, hi: usize, names: &[String]) {
    let mut i = lo;
    let mut j = mid;
    let mut k = lo;
    while k < hi {
        let mut take_left = false;
        if i < mid {
            if j < hi {
                let a: &str = &names[src[i] as usize];
                let b: &str = &names[src[j] as usize];
                if cmp_bytes(a.as_bytes(), b.as_bytes()) <= 0 {
                    take_left = true;
                }
            } else {
                take_left = true;
            }
        }
        if take_left {
            dst[k] = src[i];
            i += 1;
        } else {
            dst[k] = src[j];
            j += 1;
        }
        k += 1;
    }
}

/// Stable bottom-up merge sort of positions by name.
pub fn sort_by_name(idx: &mut [u32], names: &[String]) {
    let n = idx.len();
    let mut buf: Vec<u32> = Vec::new();
    buf.resize(n, 0);
    let mut width = 1;
    while width < n {
        let mut lo = 0;
        while lo < n {
            let mid = if lo + width < n { lo + width } else { n };
            let hi = if lo + 2 * width < n {
                lo + 2 * width
            } else {
                n
            };
            merge_by_name(idx, &mut buf, lo, mid, hi, names);
            lo += 2 * width;
        }
        let mut k = 0;
        while k < n {
            idx[k] = buf[k];
            k += 1;
        }
        width *= 2;
    }
}

/// Whether `sorted` is `keys` sorted by key, checked directly (so the proofs need nothing about
/// `sort_keyed`): the payloads of `sorted` are the positions `0..n` of `keys`, each exactly
/// once, every entry carries the key of the position it names, and keys never decrease.
fn is_sorted_copy(keys: &[(u64, u32)], sorted: &[(u64, u32)]) -> bool {
    let n = keys.len();
    let mut ok = sorted.len() == n;
    let mut seen: Vec<bool> = Vec::new();
    seen.resize(n, false);
    let mut k = 0;
    while ok && k < sorted.len() {
        let p = sorted[k].1 as usize;
        if p >= n || seen[p] || keys[p].0 != sorted[k].0 {
            ok = false;
        } else {
            seen[p] = true;
            if k > 0 && sorted[k - 1].0 > sorted[k].0 {
                ok = false;
            }
        }
        k += 1;
    }
    ok
}

/// Position (in `keys`) of a key that occurs twice, if any: sort `(key, position)` pairs,
/// check the sorted copy (`is_sorted_copy`), then compare neighbours. A sorted copy that fails
/// the check is reported as position `u32::MAX` (never happens; rejecting keeps it fail-closed).
pub fn first_repeated_key(keys: &[u64]) -> Option<u32> {
    let mut pairs: Vec<(u64, u32)> = Vec::with_capacity(keys.len());
    let mut i = 0;
    while i < keys.len() {
        pairs.push((keys[i], i as u32));
        i += 1;
    }
    let mut sorted = pairs.clone();
    sort_keyed(&mut sorted);
    if !is_sorted_copy(&pairs, &sorted) {
        return Some(u32::MAX);
    }
    let mut found = None;
    let mut k = 1;
    while k < sorted.len() {
        if sorted[k].0 == sorted[k - 1].0 {
            found = Some(sorted[k].1);
            k = sorted.len();
        } else {
            k += 1;
        }
    }
    found
}

/// Whether `order` lists the positions `0..names.len()` each exactly once, in non-decreasing
/// name order (checked directly, as `is_sorted_copy`).
fn is_name_order(names: &[String], order: &[u32]) -> bool {
    let n = names.len();
    let mut ok = order.len() == n;
    let mut seen: Vec<bool> = Vec::new();
    seen.resize(n, false);
    let mut k = 0;
    while ok && k < order.len() {
        let p = order[k] as usize;
        if p >= n || seen[p] {
            ok = false;
        } else {
            seen[p] = true;
            if k > 0 {
                let q = order[k - 1] as usize;
                let a: &str = &names[q];
                let b: &str = &names[p];
                if cmp_bytes(a.as_bytes(), b.as_bytes()) > 0 {
                    ok = false;
                }
            }
        }
        k += 1;
    }
    ok
}

/// `name_ids(names)[i]`: the first position, in name order, holding the same name as
/// `names[i]`, so two positions get the same id exactly when their names are equal. `None` if
/// the sorted order fails its check (never happens; callers reject).
pub fn name_ids(names: &[String]) -> Option<Vec<u32>> {
    let n = names.len();
    let mut order: Vec<u32> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        order.push(i as u32);
        i += 1;
    }
    sort_by_name(&mut order, names);
    if !is_name_order(names, &order) {
        return None;
    }
    let mut ids: Vec<u32> = Vec::new();
    ids.resize(names.len(), 0);
    let mut k = 0;
    while k < order.len() {
        let a = order[k];
        let mut same = false;
        if k > 0 {
            let p = order[k - 1];
            let x: &str = &names[p as usize];
            let y: &str = &names[a as usize];
            if cmp_bytes(x.as_bytes(), y.as_bytes()) == 0 {
                same = true;
            }
        }
        if same {
            ids[a as usize] = ids[order[k - 1] as usize];
        } else {
            ids[a as usize] = a;
        }
        k += 1;
    }
    Some(ids)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;
    use alloc::vec;

    #[test]
    fn sorted_copy_check_rejects_wrong_sorts() {
        let keys = vec![(5, 0), (7, 1), (5, 2)];
        assert!(is_sorted_copy(&keys, &[(5, 0), (5, 2), (7, 1)]));
        // Not a permutation of the positions: one position twice, one missing.
        assert!(!is_sorted_copy(&keys, &[(5, 0), (5, 0), (7, 1)]));
        // A position out of range.
        assert!(!is_sorted_copy(&keys, &[(5, 0), (5, 2), (7, 9)]));
        // A key that is not the key of the position it names.
        assert!(!is_sorted_copy(&keys, &[(5, 0), (5, 2), (8, 1)]));
        // Keys out of order.
        assert!(!is_sorted_copy(&keys, &[(7, 1), (5, 0), (5, 2)]));
        // Wrong length.
        assert!(!is_sorted_copy(&keys, &[(5, 0), (7, 1)]));
    }

    #[test]
    fn name_order_check_rejects_wrong_orders() {
        let names: Vec<String> = ["b", "a", "b"].iter().map(|s| s.to_string()).collect();
        assert!(is_name_order(&names, &[1, 0, 2]));
        assert!(!is_name_order(&names, &[0, 1, 2]));
        assert!(!is_name_order(&names, &[1, 0, 0]));
        assert!(!is_name_order(&names, &[1, 0, 3]));
        assert!(!is_name_order(&names, &[1, 0]));
    }

    #[test]
    fn repeated_keys_are_found() {
        assert_eq!(first_repeated_key(&[5, 7, 9]), None);
        assert_eq!(first_repeated_key(&[5, 7, 5]), Some(2));
    }

    #[test]
    fn equal_names_share_an_id() {
        let names: Vec<String> = ["b", "a", "b", "c", "a"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        assert_eq!(name_ids(&names), Some(vec![0, 1, 0, 3, 1]));
    }
}
