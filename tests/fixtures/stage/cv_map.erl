-module(cv_map).
-export([a/1, b/2, c/1, d/1, e/2, f/1, g/2]).
a(#{a := X}) -> X; a(_) -> no.
b(#{a := X, b := Y, c := Z}, K) -> {X, Y, Z, K}; b(M, K) -> M#{K => 1}.
c(M) -> M#{a => 1, b => 2, c => 3, d => 4, e => 5, f => 6, g => 7, h => 8, i => 9, j => 10, k => 11, l => 12, m => 13, n => 14, o => 15, p => 16, q => 17, r => 18}.
d(#{a := A, b := B, c := C, d := D, e := E, f := F, g := G, h := H, i := I, j := J, k := K, l := L, m := M, n := N, o := O, p := P, q := Q, r := R}) -> {A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R}.
e(M, K) -> case M of #{K := V} -> V; #{} -> none end.
f(M) -> M#{a := 1}.
g(M, X) -> M#{X := X, y => X}.
