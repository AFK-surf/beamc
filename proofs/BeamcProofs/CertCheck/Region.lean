import BeamcProofs.CertCheck.MemReadSem
import BeamcProofs.RouteB.Checker.MachInv
import BeamcProofs.CertCheck.PathValBridge
import BeamcProofs.CertCheck.AddSound

/-!
# `region_of` after the base

`region_of ar st addr width` reads the arena only through `base_off` (the address's base node `b`
and offset `k`) and `get` (the base's node `n`); the rest (`regionAt`, the extracted body
verbatim) is a function of `n`, `b`, `k`, `width` and the state's region fields. So a region
premise stated over `regionAt` does not depend on the arena (`region_of_eq`).
-/

namespace BeamcProofs.CertCheck.Region

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.MemReadSem (ByteApart RegionApart AddrVal base_off_sound get_ok)

/-- The extracted body of `region_of`'s `match n` arm (before the `RG_CURSOR` pre-check). -/
def regionAtBase (n : BeamcCore.Opt.ssa_sym.sym.Node) (b : Std.U32) (k : Std.I64) (width : Std.U8)
    (st : certcheck_mach.MState) : Result Std.U8 := do
  let i ← lift (UScalar.hcast .I64 width)
  let «end» ← lift (core.num.I64.saturating_add k i)
  match n with
  | BeamcCore.Opt.ssa_sym.sym.Node.Val _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Int _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.AtomC _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.NilC =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.FloatC _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.LitC _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.I64C _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.BoolC _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.F64C _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Op _ _ _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Fails _ _ _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Imm _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Fresh _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.SpEntry =>
    let i1 ← lift (UScalar.hcast .I64 mach_verify.cert.STACK_GUARD)
    let guard ← i1 + 16#i64
    let lo ← if st.stack_lo < guard
               then ok st.stack_lo
               else ok guard
    if st.stack_lo > 0#i64
    then
      let i2 ← -. lo
      if k >= i2
      then
        if «end» <= st.stack_hi
        then ok certcheck_mach.RG_STACK
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
    else
      if st.stack_hi > 0#i64
      then
        let i2 ← -. lo
        if k >= i2
        then
          if «end» <= st.stack_hi
          then ok certcheck_mach.RG_STACK
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Ctx =>
    if width = 8#u8
    then
      let b1 ← certcheck_mach.ctx_real_offset k
      if b1
      then ok certcheck_mach.RG_CTX
      else ok certcheck_mach.RG_NONE
    else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Csr _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.CallRet _ _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.CallExc _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Add _ _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Sub _ _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.And _ _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Or _ _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Xor _ _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Mul _ _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Shift _ _ _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Load _ _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.SetCC _ _ _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Literal _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.XEntry _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.XRet =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.PrimDesc _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  | BeamcCore.Opt.ssa_sym.sym.Node.Opaque _ _ _ =>
    if b = st.heap0
    then
      if st.room > 0#i64
      then
        if k >= 0#i64
        then
          if «end» <= st.room
          then ok certcheck_mach.RG_ALLOC
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else
        let s := alloc.vec.Vec.deref st.tags
        let tag ← certcheck_mach.fact_of s b
        let boxed ←
          if tag = abi.TAG_PRIMARY_BOXED
          then
            if k >= (-2)#i64
            then
              do
              let i1 ← k + 2#i64
              let i2 ← i1 % 8#i64
              if i2 = 0#i64
              then
                let i3 ← i1 / 8#i64
                let s1 := alloc.vec.Vec.deref st.sizes
                let i4 ← certcheck_mach.size_of_obj s1 b
                ok (i3 < i4)
              else ok false
            else ok false
          else ok false
        let cons ←
          if tag = abi.TAG_PRIMARY_LIST
          then if k = (-1)#i64
               then ok true
               else ok (k = 7#i64)
          else ok false
        let s1 := alloc.vec.Vec.deref st.terms
        let b1 ← certcheck_mach.contains s1 b
        if b1
        then
          if width = 8#u8
          then
            if boxed
            then ok certcheck_mach.RG_HEAP
            else
              if cons
              then ok certcheck_mach.RG_HEAP
              else ok certcheck_mach.RG_NONE
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE

/-- The extracted body of `region_of` after `base_off` and `get`, including the `RG_CURSOR`
pre-check (Option 3 `MatchCtx` cursor words). -/
def regionAt (n : BeamcCore.Opt.ssa_sym.sym.Node) (b : Std.U32) (k : Std.I64) (width : Std.U8)
    (st : certcheck_mach.MState) : Result Std.U8 := do
  if b != st.heap0 then
    match n with
    | .SpEntry => regionAtBase n b k width st
    | .Ctx => regionAtBase n b k width st
    | _ =>
      let cr ← certcheck_mach.cursor_region_of st b k width
      if cr = certcheck_mach.RG_CURSOR then ok cr
      else regionAtBase n b k width st
  else
    regionAtBase n b k width st

set_option maxHeartbeats 800000 in
theorem region_of_eq (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : certcheck_mach.MState)
    (addr : Std.U32) (width : Std.U8) :
    certcheck_mach.region_of ar st addr width = (do
      let (b, k) ← certcheck_mach.base_off ar addr
      let n ← ssa_sym.sym.Arena.get ar b
      regionAt n b k width st) := by
  unfold certcheck_mach.region_of
  refine congrArg (fun (f : Std.U32 × Std.I64 → Result Std.U8) =>
    Bind.bind (certcheck_mach.base_off ar addr) f) (funext fun p => ?_)
  rcases p with ⟨b, k⟩
  change (if (b != st.heap0) = true then _ else _) = _
  by_cases hb : (b != st.heap0) = true
  · rw [if_pos hb]
    refine congrArg (fun (f : BeamcCore.Opt.ssa_sym.sym.Node → Result Std.U8) =>
      Bind.bind (ssa_sym.sym.Arena.get ar b) f) (funext fun n => ?_)
    cases n <;> simp only [regionAt, hb, ↓reduceIte, lift, bind_ok]
    all_goals
      try rfl
      try (unfold regionAtBase; simp only [lift, bind_ok]; done)
      try
        refine congrArg (fun (f : Std.U8 → Result Std.U8) =>
          Bind.bind (certcheck_mach.cursor_region_of st b k width) f) (funext fun cr => ?_)
        split <;> first | rfl | (unfold regionAtBase; simp only [lift, bind_ok])
  · rw [if_neg hb]
    have hbe : b = st.heap0 := UScalar.eq_of_val_eq (by simpa using hb)
    simp only [lift, bind_ok]
    refine congrArg (fun (f : BeamcCore.Opt.ssa_sym.sym.Node → Result Std.U8) =>
      Bind.bind (ssa_sym.sym.Arena.get ar b) f) (funext fun n => ?_)
    cases n <;> simp only [regionAt, hb, hbe, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] <;>
      first | rfl | (unfold regionAtBase; simp only [hbe, ↓reduceIte, lift, bind_ok])

/-- `regionAt` at a base that is neither `SpEntry` nor `Ctx` (the extracted branch, verbatim). -/
def regionOther (b : Std.U32) (k : Std.I64) (width : Std.U8) (st : certcheck_mach.MState) :
    Result Std.U8 := do
  let i ← lift (UScalar.hcast .I64 width)
  let «end» ← lift (core.num.I64.saturating_add k i)
  if b = st.heap0
  then
    if st.room > 0#i64
    then
      if k >= 0#i64
      then
        if «end» <= st.room
        then ok certcheck_mach.RG_ALLOC
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
    else
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ←
        if tag = abi.TAG_PRIMARY_BOXED
        then
          if k >= (-2)#i64
          then
            do
            let i1 ← k + 2#i64
            let i2 ← i1 % 8#i64
            if i2 = 0#i64
            then
              let i3 ← i1 / 8#i64
              let s1 := alloc.vec.Vec.deref st.sizes
              let i4 ← certcheck_mach.size_of_obj s1 b
              ok (i3 < i4)
            else ok false
          else ok false
        else ok false
      let cons ←
        if tag = abi.TAG_PRIMARY_LIST
        then if k = (-1)#i64
             then ok true
             else ok (k = 7#i64)
        else ok false
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
  else
    let s := alloc.vec.Vec.deref st.tags
    let tag ← certcheck_mach.fact_of s b
    let boxed ←
      if tag = abi.TAG_PRIMARY_BOXED
      then
        if k >= (-2)#i64
        then
          do
          let i1 ← k + 2#i64
          let i2 ← i1 % 8#i64
          if i2 = 0#i64
          then
            let i3 ← i1 / 8#i64
            let s1 := alloc.vec.Vec.deref st.sizes
            let i4 ← certcheck_mach.size_of_obj s1 b
            ok (i3 < i4)
          else ok false
        else ok false
      else ok false
    let cons ←
      if tag = abi.TAG_PRIMARY_LIST
      then if k = (-1)#i64
           then ok true
           else ok (k = 7#i64)
      else ok false
    let s1 := alloc.vec.Vec.deref st.terms
    let b1 ← certcheck_mach.contains s1 b
    if b1
    then
      if width = 8#u8
      then
        if boxed
        then ok certcheck_mach.RG_HEAP
        else
          if cons
          then ok certcheck_mach.RG_HEAP
          else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE
    else ok certcheck_mach.RG_NONE

theorem regionAtBase_other {n : BeamcCore.Opt.ssa_sym.sym.Node} (h1 : n ≠ .SpEntry) (h2 : n ≠ .Ctx)
    (b : Std.U32) (k : Std.I64) (width : Std.U8) (st : certcheck_mach.MState) :
    regionAtBase n b k width st = regionOther b k width st := by
  cases n <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem regionAt_eq_base_of_sp {b : Std.U32} {k : Std.I64} {width : Std.U8}
    {st : certcheck_mach.MState} :
    regionAt .SpEntry b k width st = regionAtBase .SpEntry b k width st := by
  unfold regionAt; split <;> rfl

theorem regionAt_eq_base_of_ctx {b : Std.U32} {k : Std.I64} {width : Std.U8}
    {st : certcheck_mach.MState} :
    regionAt .Ctx b k width st = regionAtBase .Ctx b k width st := by
  unfold regionAt; split <;> rfl

theorem regionAt_other_eq {n : BeamcCore.Opt.ssa_sym.sym.Node} (h1 : n ≠ .SpEntry) (h2 : n ≠ .Ctx)
    (b : Std.U32) (k : Std.I64) (width : Std.U8) (st : certcheck_mach.MState) :
    regionAt n b k width st =
      if b != st.heap0 then do
        let cr ← certcheck_mach.cursor_region_of st b k width
        if cr = certcheck_mach.RG_CURSOR then ok cr
        else regionOther b k width st
      else regionOther b k width st := by
  unfold regionAt
  by_cases hb : b != st.heap0
  · simp only [hb, ↓reduceIte]
    cases n <;> first | exact absurd rfl h1 | exact absurd rfl h2 |
      exact congrArg (fun f => Bind.bind (certcheck_mach.cursor_region_of st b k width) f)
        (funext fun cr => by split <;> first | rfl | exact regionAtBase_other h1 h2 b k width st)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact regionAtBase_other h1 h2 b k width st

/-- A known region at another base: the base is the fresh heap's `heap0` (with room), or one of
the terms. -/
theorem regionOther_some {b : Std.U32} {k : Std.I64} {width : Std.U8}
    {st : certcheck_mach.MState} {r : Std.U8} (h : regionOther b k width st = ok r)
    (hr : r ≠ certcheck_mach.RG_NONE) :
    (b = st.heap0 ∧ st.room > 0#i64) ∨
      certcheck_mach.contains (alloc.vec.Vec.deref st.terms) b = ok true := by
  by_cases hb : b = st.heap0
  · by_cases hroom : st.room > 0#i64
    · exact .inl ⟨hb, hroom⟩
    right
    unfold regionOther at h
    simp only [lift, bind_ok, hb, hroom, ↓reduceIte] at h
    obtain ⟨tag, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨boxed, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨cons, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact absurd (Result.ok_injective h).symm hr
    · rw [hb]; exact hb1
  right
  unfold regionOther at h
  simp only [lift, bind_ok, hb, ↓reduceIte] at h
  obtain ⟨tag, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨boxed, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨cons, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact absurd (Result.ok_injective h).symm hr
  · exact hb1

/-- `contains` finds a member. -/
theorem contains_mem {xs : Slice Std.U32} {x : Std.U32}
    (h : certcheck_mach.contains xs x = ok true) : x ∈ xs.val := by
  unfold certcheck_mach.contains certcheck_mach.contains_loop at h
  have post := BeamcProofs.Opt.Escape.loop_success
    (fun (p : Std.Usize × Bool) => certcheck_mach.contains_loop.body xs x p.1 p.2)
    (fun p => p.2 = true → x ∈ xs.val) (fun b => b = true → x ∈ xs.val)
    (by
      rintro ⟨i, f⟩ ⟨i', f'⟩ inv step
      simp only [certcheck_mach.contains_loop.body] at step
      by_cases hi : i < Slice.len xs
      · cases f
        · simp only [hi, Bool.false_eq_true, ↓reduceIte] at step
          obtain ⟨y, hy, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨j, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          have e := Result.ok_injective step
          simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
          obtain ⟨-, rfl⟩ := e
          obtain ⟨_, hyv⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hy
          intro hf
          have hyx : y = x := by simpa using hf
          rw [← hyx, hyv]; exact List.getElem_mem _
        · simp only [hi, ↓reduceIte] at step; exact absurd (Result.ok_injective step) (by simp)
      · simp only [hi, ↓reduceIte] at step; exact absurd (Result.ok_injective step) (by simp))
    (by
      rintro ⟨i, f⟩ b inv step
      simp only [certcheck_mach.contains_loop.body] at step
      by_cases hi : i < Slice.len xs
      · cases f
        · simp only [hi, Bool.false_eq_true, ↓reduceIte] at step
          obtain ⟨y, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨j, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          exact absurd (Result.ok_injective step) (by simp)
        · simp only [hi, ↓reduceIte] at step
          have e := Result.ok_injective step
          simp only [ControlFlow.done.injEq] at e
          subst e; exact inv
      · simp only [hi, ↓reduceIte] at step
        have e := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at e
        subst e; exact inv)
  exact post _ _ (fun h => by cases h) h rfl

/-! ### Which range a known region is (classification of `regionAt`) -/

/-- The boxed-object test of `regionAt` (extracted, verbatim): `k` addresses word `(k+2)/8` of
the object (a boxed pointer is the object's address plus 2), inside its size. -/
def boxedTest (tag : Std.U64) (k : Std.I64) (b : Std.U32) (st : certcheck_mach.MState) :
    Result Bool :=
  if tag = abi.TAG_PRIMARY_BOXED
  then
    if k >= (-2)#i64
    then
      do
      let i1 ← k + 2#i64
      let i2 ← i1 % 8#i64
      if i2 = 0#i64
      then
        let i3 ← i1 / 8#i64
        let s1 := alloc.vec.Vec.deref st.sizes
        let i4 ← certcheck_mach.size_of_obj s1 b
        ok (i3 < i4)
      else ok false
    else ok false
  else ok false

/-- The cons-cell test of `regionAt` (extracted, verbatim): a list pointer is the cell's address
plus 1, so the head is at `-1` and the tail at `7`. -/
def consTest (tag : Std.U64) (k : Std.I64) : Result Bool :=
  if tag = abi.TAG_PRIMARY_LIST
  then if k = (-1)#i64
       then ok true
       else ok (k = 7#i64)
  else ok false

/-- A term object's word: the base is one of the state's terms, the width a word, and the offset
inside a boxed object or a cons cell (by the base's tag fact). -/
def TermWord (b : Std.U32) (k : Std.I64) (width : Std.U8) (st : certcheck_mach.MState) : Prop :=
  certcheck_mach.contains (alloc.vec.Vec.deref st.terms) b = ok true ∧ width = 8#u8 ∧
    ∃ tag, certcheck_mach.fact_of (alloc.vec.Vec.deref st.tags) b = ok tag ∧
      (boxedTest tag k b st = ok true ∨ consTest tag k = ok true)

theorem regionOther_terms {b : Std.U32} {k : Std.I64} {width : Std.U8}
    {st : certcheck_mach.MState} {r : Std.U8}
    (h : (do
      let s := alloc.vec.Vec.deref st.tags
      let tag ← certcheck_mach.fact_of s b
      let boxed ← boxedTest tag k b st
      let cons ← consTest tag k
      let s1 := alloc.vec.Vec.deref st.terms
      let b1 ← certcheck_mach.contains s1 b
      if b1
      then
        if width = 8#u8
        then
          if boxed
          then ok certcheck_mach.RG_HEAP
          else
            if cons
            then ok certcheck_mach.RG_HEAP
            else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE
      else ok certcheck_mach.RG_NONE) = ok r)
    (hr : r ≠ certcheck_mach.RG_NONE) :
    r = certcheck_mach.RG_HEAP ∧ TermWord b k width st := by
  obtain ⟨tag, htag, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨boxed, hbx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨cons, hcn, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact absurd (Result.ok_injective h).symm hr
  simp only [↓reduceIte] at h
  by_cases hw : width = 8#u8
  · rw [if_pos hw] at h
    cases boxed
    · cases cons
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact absurd (Result.ok_injective h).symm hr
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨(Result.ok_injective h).symm, hb1, hw, tag, htag, .inr hcn⟩
    · simp only [↓reduceIte] at h
      exact ⟨(Result.ok_injective h).symm, hb1, hw, tag, htag, .inl hbx⟩
  · rw [if_neg hw] at h
    exact absurd (Result.ok_injective h).symm hr

/-- The young-heap range: `heap0`'s allocation this epoch, `[0, room)`. -/
def HeapWord (b : Std.U32) (k : Std.I64) (width : Std.U8) (st : certcheck_mach.MState) : Prop :=
  b = st.heap0 ∧ st.room > 0#i64 ∧ k >= 0#i64 ∧
    core.num.I64.saturating_add k (UScalar.hcast .I64 width) <= st.room

/-- **A known region at another base is the heap**: the young allocation or a term object. -/
theorem regionOther_heap {b : Std.U32} {k : Std.I64} {width : Std.U8}
    {st : certcheck_mach.MState} {r : Std.U8} (h : regionOther b k width st = ok r)
    (hr : r ≠ certcheck_mach.RG_NONE) :
    (r = certcheck_mach.RG_ALLOC ∧ HeapWord b k width st) ∨
      (r = certcheck_mach.RG_HEAP ∧ TermWord b k width st) := by
  unfold regionOther at h
  simp only [lift, bind_ok] at h
  by_cases hb : b = st.heap0
  · rw [if_pos hb] at h
    by_cases hroom : st.room > 0#i64
    · rw [if_pos hroom] at h
      by_cases hk : k >= 0#i64
      · rw [if_pos hk] at h
        by_cases he : core.num.I64.saturating_add k (UScalar.hcast .I64 width) <= st.room
        · rw [if_pos he] at h
          exact .inl ⟨(Result.ok_injective h).symm, ⟨hb, hroom, hk, he⟩⟩
        · rw [if_neg he] at h
          exact absurd (Result.ok_injective h).symm hr
      · rw [if_neg hk] at h
        exact absurd (Result.ok_injective h).symm hr
    · rw [if_neg hroom] at h
      obtain ⟨e, t⟩ := regionOther_terms h hr
      exact .inr ⟨e, t⟩
  · rw [if_neg hb] at h
    obtain ⟨e, t⟩ := regionOther_terms h hr
    exact .inr ⟨e, t⟩

/-- The stack range: offsets `[-lo, stack_hi)` from the entry SP, `lo = min(stack_lo,
STACK_GUARD + 16)`. -/
def StackWord (k : Std.I64) (width : Std.U8) (st : certcheck_mach.MState) : Prop :=
  ∃ guard nl, (do
      let i1 ← lift (UScalar.hcast .I64 mach_verify.cert.STACK_GUARD)
      i1 + 16#i64) = ok guard ∧
    (-. (if st.stack_lo < guard then st.stack_lo else guard)) = ok nl ∧
    k >= nl ∧ core.num.I64.saturating_add k (UScalar.hcast .I64 width) <= st.stack_hi

/-- **The classification of a known region**: the stack (base `SpEntry`), a `ctx` word (base
`Ctx`, a real offset), or the heap (any other base: the young allocation or a term object), or a
live `MatchCtx` cursor word (`RG_CURSOR`, Option 3). -/
theorem regionAt_cases {n : BeamcCore.Opt.ssa_sym.sym.Node} {b : Std.U32} {k : Std.I64}
    {width : Std.U8} {st : certcheck_mach.MState} {r : Std.U8} (h : regionAt n b k width st = ok r)
    (hr : r ≠ certcheck_mach.RG_NONE) :
    (n = .SpEntry ∧ r = certcheck_mach.RG_STACK ∧ StackWord k width st) ∨
    (n = .Ctx ∧ r = certcheck_mach.RG_CTX ∧ width = 8#u8 ∧
      certcheck_mach.ctx_real_offset k = ok true) ∨
    (n ≠ .SpEntry ∧ n ≠ .Ctx ∧ ((r = certcheck_mach.RG_ALLOC ∧ HeapWord b k width st) ∨
      (r = certcheck_mach.RG_HEAP ∧ TermWord b k width st))) ∨
    (n ≠ .SpEntry ∧ n ≠ .Ctx ∧ b ≠ st.heap0 ∧ r = certcheck_mach.RG_CURSOR ∧
      certcheck_mach.cursor_region_of st b k width = ok certcheck_mach.RG_CURSOR) := by
  by_cases e1 : n = .SpEntry
  · subst e1
    left
    refine ⟨rfl, ?_⟩
    rw [regionAt_eq_base_of_sp] at h
    unfold regionAtBase at h
    simp only [lift, bind_ok] at h
    obtain ⟨guard, hg, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨lo, hlo, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hlo' : lo = (if st.stack_lo < guard then st.stack_lo else guard) := by
      by_cases hc : st.stack_lo < guard <;> simp only [hc, ↓reduceIte] at hlo ⊢ <;>
        exact (Result.ok_injective hlo).symm
    subst hlo'
    have core_ : ∀ (h : (do
        let i2 ← -. (if st.stack_lo < guard then st.stack_lo else guard)
        if k >= i2
        then
          if core.num.I64.saturating_add k (UScalar.hcast .I64 width) <= st.stack_hi
          then ok certcheck_mach.RG_STACK
          else ok certcheck_mach.RG_NONE
        else ok certcheck_mach.RG_NONE) = ok r),
        r = certcheck_mach.RG_STACK ∧ StackWord k width st := by
      intro h
      obtain ⟨nl, hnl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      by_cases hk : k >= nl
      · rw [if_pos hk] at h
        by_cases he : core.num.I64.saturating_add k (UScalar.hcast .I64 width) <= st.stack_hi
        · rw [if_pos he] at h
          exact ⟨(Result.ok_injective h).symm, guard, nl, by simpa [lift] using hg, hnl, hk, he⟩
        · rw [if_neg he] at h
          exact absurd (Result.ok_injective h).symm hr
      · rw [if_neg hk] at h
        exact absurd (Result.ok_injective h).symm hr
    by_cases hlo0 : st.stack_lo > 0#i64
    · rw [if_pos hlo0] at h
      exact core_ h
    · rw [if_neg hlo0] at h
      by_cases hhi : st.stack_hi > 0#i64
      · rw [if_pos hhi] at h
        exact core_ h
      · rw [if_neg hhi] at h
        exact absurd (Result.ok_injective h).symm hr
  by_cases e2 : n = .Ctx
  · subst e2
    right; left
    refine ⟨rfl, ?_⟩
    rw [regionAt_eq_base_of_ctx] at h
    unfold regionAtBase at h
    simp only [lift, bind_ok] at h
    by_cases hw : width = 8#u8
    · rw [if_pos hw] at h
      obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact absurd (Result.ok_injective h).symm hr
      · simp only [↓reduceIte] at h
        exact ⟨(Result.ok_injective h).symm, hw, hb1⟩
    · rw [if_neg hw] at h
      exact absurd (Result.ok_injective h).symm hr
  rw [regionAt_other_eq e1 e2] at h
  by_cases hb : b != st.heap0
  · rw [if_pos hb] at h
    obtain ⟨cr, hcr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    by_cases hcg : cr = certcheck_mach.RG_CURSOR
    · subst hcg
      rw [if_pos rfl] at h
      right; right; right
      exact ⟨e1, e2, by simpa using hb, (Result.ok_injective h).symm, hcr⟩
    · rw [if_neg hcg] at h
      right; right; left
      exact ⟨e1, e2, regionOther_heap h hr⟩
  · rw [if_neg hb] at h
    right; right; left
    exact ⟨e1, e2, regionOther_heap h hr⟩

/-- The region's base nodes lie in the arena (below `n`). -/
def RegionBelow (st : certcheck_mach.MState) (n : Nat) : Prop :=
  (st.room > 0#i64 → st.heap0.val < n) ∧ (∀ t ∈ st.terms.val, t.val < n) ∧
    (∀ b ∈ st.ctx_slots.val, b.val < n)

/-- The word of a base node: the environment's for `SpEntry` / `Ctx` (every such node has it,
`PathVal`), else the valuation's. -/
def baseWord (E : WEnv) (ρ : Nat → BitVec 64) : BeamcCore.Opt.ssa_sym.sym.Node → Std.U32 → BitVec 64
  | .SpEntry, _ => E.spEntry
  | .Ctx, _ => E.ctx
  | _, b => ρ b.val

/-- **`REGION-APART`, arena-free**: two ranges `regionAt` places in different known regions are
apart, their words read off the base (`baseWord`) plus the offset. Only the environment's entry
SP and `ctx`, the valuation at the state's `heap0` and `terms`, and the state's region fields
matter, so the walk keeps it as the arena grows. Given at a path's start from `MachEv.Separated`
/ `OffSeparated` (through `MachRel`). -/
def RegionApartE (E : WEnv) (ρ : Nat → BitVec 64) (st : certcheck_mach.MState) : Prop :=
  ∀ (n1 n2 : BeamcCore.Opt.ssa_sym.sym.Node) (b1 b2 : Std.U32) (k1 k2 : Std.I64) (w1 w2 : Std.U8)
    (r1 r2 : Std.U8), 0 < w1.val → 0 < w2.val →
    regionAt n1 b1 k1 w1 st = ok r1 → regionAt n2 b2 k2 w2 st = ok r2 →
    r1 ≠ certcheck_mach.RG_NONE → r2 ≠ certcheck_mach.RG_NONE → r1 ≠ r2 →
    ByteApart (baseWord E ρ n1 b1 + k1.bv) w1.val (baseWord E ρ n2 b2 + k2.bv) w2.val

theorem baseWord_eq {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv} {ρ : Nat → BitVec 64}
    (pv : PathVal (wArena ar) E ρ) {b : Std.U32} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (hn : ar.nodes.val[b.val]? = some n) : baseWord E ρ n b = ρ b.val := by
  cases n <;> try rfl
  · exact (pv.spEntry b.val (BeamcProofs.CertCheck.PathValBridge.w_of hn)).symm
  · exact (pv.ctx b.val (BeamcProofs.CertCheck.PathValBridge.w_of hn)).symm

/-- **The arena-free premise gives `MemReadSem.RegionApart`** on any arena `ρ` is coherent on. -/
theorem regionApart_of {ar arF : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv}
    {ρ : Nat → BitVec 64} {st : certcheck_mach.MState} (pre : ar.nodes.val <+: arF.nodes.val)
    (pv : PathVal (wArena arF) E ρ)
    (val : AddrVal (fun x => ρ x.val) ar) (h : RegionApartE E ρ st) :
    RegionApart (fun x => ρ x.val) ar st := by
  intro a c wa wc ra rc pa pc ha hc h1 h2 h3
  rw [region_of_eq] at ha hc
  obtain ⟨⟨b1, k1⟩, hb1, ha⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ha
  obtain ⟨n1, hn1, ha⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ha
  obtain ⟨⟨b2, k2⟩, hb2, hc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hc
  obtain ⟨n2, hn2, hc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hc
  have e1 := base_off_sound val hb1
  have e2 := base_off_sound val hb2
  have w1 := baseWord_eq pv (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (get_ok hn1))
  have w2 := baseWord_eq pv (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (get_ok hn2))
  have := h n1 n2 b1 b2 k1 k2 wa wc ra rc pa pc ha hc h1 h2 h3
  rw [w1, w2] at this
  beta_reduce
  try simp only at e1 e2
  rw [e1, e2]
  exact this

/-- The state's region fields agree (`regionAt` reads only these), and the epoch's entry
registers (`LiveCover` reads them; only `new_epoch` sets them), and the heap register's name
(`heap_reg_rises` reads it; set once, at the walk's start), and the record of closed epochs (`moved`, `past`; only a
collection adds to it). -/
def RegionSame (st st' : certcheck_mach.MState) : Prop :=
  st'.stack_lo = st.stack_lo ∧ st'.stack_hi = st.stack_hi ∧ st'.terms = st.terms ∧
    st'.tags = st.tags ∧ st'.sizes = st.sizes ∧ st'.heap0 = st.heap0 ∧ st'.room = st.room ∧
    st'.epoch_regs = st.epoch_regs ∧ st'.mem_facts = st.mem_facts ∧ st'.unboxed = st.unboxed ∧
    st'.csr_homes = st.csr_homes ∧ st'.heap_reg = st.heap_reg ∧ st'.moved = st.moved ∧
    st'.past = st.past ∧ st'.ctx_slots = st.ctx_slots

theorem RegionSame.refl (st : certcheck_mach.MState) : RegionSame st st :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem RegionSame.symm {a b : certcheck_mach.MState} (h : RegionSame a b) : RegionSame b a := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h
  exact ⟨a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, a7.symm, a8.symm, a9.symm, a10.symm,
    a11.symm, a12.symm, a13.symm, a14.symm, a15.symm⟩

theorem RegionSame.trans {a b c : certcheck_mach.MState} (h1 : RegionSame a b)
    (h2 : RegionSame b c) : RegionSame a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7,
    b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13,
    b14.trans a14, b15.trans a15⟩

theorem regionAt_congr {st st' : certcheck_mach.MState} (h : RegionSame st st')
    (n : BeamcCore.Opt.ssa_sym.sym.Node) (b : Std.U32) (k : Std.I64) (w : Std.U8) :
    regionAt n b k w st' = regionAt n b k w st := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -, -, -, -, -, h15⟩ := h
  cases st; cases st'
  simp only at h1 h2 h3 h4 h5 h6 h7 h15
  subst h1 h2 h3 h4 h5 h6 h7 h15
  rfl

/-- **`REGION-APART` is kept** by a move that keeps the region fields, the environment's entry SP
and `ctx`, and the valuation at the region's base nodes (`heap0`, the terms, `ctx_slots`). -/
theorem RegionApartE.mono {E E' : WEnv} {ρ ρ' : Nat → BitVec 64} {st st' : certcheck_mach.MState}
    (h : RegionApartE E ρ st) (hsp : E'.spEntry = E.spEntry) (hctx : E'.ctx = E.ctx)
    (hρ : ∀ b : Std.U32, ((b = st.heap0 ∧ st.room > 0#i64) ∨
      certcheck_mach.contains (alloc.vec.Vec.deref st.terms) b = ok true ∨
      certcheck_mach.contains (alloc.vec.Vec.deref st.ctx_slots) b = ok true) → ρ' b.val = ρ b.val)
    (hst : RegionSame st st') : RegionApartE E' ρ' st' := by
  intro n1 n2 b1 b2 k1 k2 w1 w2 r1 r2 p1 p2 h1 h2 n1' n2' ne
  rw [regionAt_congr hst] at h1 h2
  have base : ∀ n b k w r, regionAt n b k w st = ok r → r ≠ certcheck_mach.RG_NONE →
      baseWord E' ρ' n b = baseWord E ρ n b := by
    intro n b k w r hr hn
    by_cases e1 : n = .SpEntry
    · subst e1; exact hsp
    by_cases e2 : n = .Ctx
    · subst e2; exact hctx
    have hmem : (b = st.heap0 ∧ st.room > 0#i64) ∨
        certcheck_mach.contains (alloc.vec.Vec.deref st.terms) b = ok true ∨
        certcheck_mach.contains (alloc.vec.Vec.deref st.ctx_slots) b = ok true := by
      rcases regionAt_cases hr hn with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, -, ⟨-, hh⟩ | ⟨-, ht⟩⟩ | ⟨-, -, -, -, hc⟩
      · exact absurd e e1
      · exact absurd e e2
      · exact .inl ⟨hh.1, hh.2.1⟩
      · exact .inr (.inl ht.1)
      · unfold certcheck_mach.cursor_region_of at hc
        by_cases hw : w = 8#u8
        · rw [if_pos hw] at hc
          obtain ⟨b1, hb1, hc⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hc
          cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte] at hc
            have hne := Result.ok_injective hc
            unfold certcheck_mach.RG_NONE certcheck_mach.RG_CURSOR at hne
            cases hne
          · exact .inr (.inr hb1)
        · rw [if_neg hw] at hc
          have hne := Result.ok_injective hc
          unfold certcheck_mach.RG_NONE certcheck_mach.RG_CURSOR at hne
          cases hne
    have := hρ b hmem
    cases n <;> first | exact absurd rfl e1 | exact absurd rfl e2 | exact this
  rw [base n1 b1 k1 w1 r1 h1 n1', base n2 b2 k2 w2 r2 h2 n2']
  exact h n1 n2 b1 b2 k1 k2 w1 w2 r1 r2 p1 p2 h1 h2 n1' n2' ne

/-- `REGION-APART` is kept when the valuation only grows above the region's base nodes. -/
theorem RegionApartE.extend {E E' : WEnv} {ρ ρ' : Nat → BitVec 64} {st st' : certcheck_mach.MState}
    {n0 : Nat} (h : RegionApartE E ρ st) (hsp : E'.spEntry = E.spEntry) (hctx : E'.ctx = E.ctx)
    (below : RegionBelow st n0) (hctx_below : ∀ c ∈ st.ctx_slots.val, c.val < n0)
    (hold : ∀ x, x < n0 → ρ' x = ρ x) (hst : RegionSame st st') :
    RegionApartE E' ρ' st' :=
  RegionApartE.mono h hsp hctx (fun b hb => hold _ (by
    rcases hb with ⟨rfl, hr⟩ | hc | hc
    · exact below.1 hr
    · exact below.2.1 _ (by simpa [alloc.vec.Vec.deref] using contains_mem hc)
    · exact hctx_below _ (by simpa [alloc.vec.Vec.deref] using contains_mem hc))) hst


/-- Two byte ranges that do not wrap and do not overlap (as naturals, distinct starts) are apart
(modular). -/
theorem byteApart_of_disjoint {A B : BitVec 64} {wa wb : Nat}
    (ha : A.toNat + wa ≤ 2 ^ 64) (hb : B.toNat + wb ≤ 2 ^ 64)
    (h : (A.toNat + wa ≤ B.toNat ∧ A.toNat < B.toNat) ∨ (B.toNat + wb ≤ A.toNat ∧ B.toNat < A.toNat)) :
    ByteApart A wa B wb := by
  unfold ByteApart
  have hA := A.isLt
  have hB := B.isLt
  have big : ∀ x y : Nat, x ≤ y → y < 2 ^ 64 → (2 ^ 64 - x + y) % 2 ^ 64 = y - x := by
    intro x y hxy hy
    rw [show 2 ^ 64 - x + y = (y - x) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have small : ∀ x y : Nat, y < x → x < 2 ^ 64 → (2 ^ 64 - x + y) % 2 ^ 64 = 2 ^ 64 - x + y := by
    intro x y hxy hx
    exact Nat.mod_eq_of_lt (by omega)
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · constructor
    · rw [BitVec.toNat_sub, big _ _ (by omega) hB]; omega
    · rw [BitVec.toNat_sub, small _ _ (by omega) hB]; omega
  · constructor
    · rw [BitVec.toNat_sub, small _ _ (by omega) hA]; omega
    · rw [BitVec.toNat_sub, big _ _ (by omega) hA]; omega

/-- **`REGION-APART` from zones**: if every known region's range lies (without wrapping) in its
region's zone, and the zones of different regions are apart, the premise holds. The machine
instance takes the zones from `MachEv.Separated` / `OffSeparated` at the epoch's start. -/
theorem regionApartE_of_zones {E : WEnv} {ρ : Nat → BitVec 64} {st : certcheck_mach.MState}
    (Z : Std.U8 → Nat → Nat → Prop)
    (mem : ∀ n b k w r, 0 < w.val → regionAt n b k w st = ok r → r ≠ certcheck_mach.RG_NONE →
      (baseWord E ρ n b + k.bv).toNat + w.val ≤ 2 ^ 64 ∧
        Z r (baseWord E ρ n b + k.bv).toNat w.val)
    (apart : ∀ r1 r2 a1 w1 a2 w2, r1 ≠ r2 → Z r1 a1 w1 → Z r2 a2 w2 →
      (a1 + w1 ≤ a2 ∧ a1 < a2) ∨ (a2 + w2 ≤ a1 ∧ a2 < a1)) :
    RegionApartE E ρ st := by
  intro n1 n2 b1 b2 k1 k2 w1 w2 r1 r2 p1 p2 h1 h2 n1' n2' ne
  obtain ⟨o1, z1⟩ := mem n1 b1 k1 w1 r1 p1 h1 n1'
  obtain ⟨o2, z2⟩ := mem n2 b2 k2 w2 r2 p2 h2 n2'
  exact byteApart_of_disjoint o1 o2 (apart _ _ _ _ _ _ ne z1 z2)

/-! ### `RegionFacts`: the semantic premise behind `REGION-APART`

The region fields grow inside an epoch (`branch_facts` pushes tag facts), so the invariant `Coh`
keeps is semantic: every range a known region names lies in that region's **zone**, the zones
(stack, `ctx` words, heap) being apart. `MachEv.Separated` / `OffSeparated` give the zones at an
epoch's start; `RegionApartE` follows (`RegionFacts.apart`). -/

/-- Two ranges are apart as naturals, with distinct starts. -/
def Sep (a1 w1 a2 w2 : Nat) : Prop := (a1 + w1 ≤ a2 ∧ a1 < a2) ∨ (a2 + w2 ≤ a1 ∧ a2 < a1)

theorem Sep.symm {a1 w1 a2 w2 : Nat} (h : Sep a1 w1 a2 w2) : Sep a2 w2 a1 w1 := by
  unfold Sep at *; omega

/-- An epoch's zones: `stack a w` / `ctx a w` / `heap a w` say the bytes `[a, a + w)` lie in the
stack, in a `ctx` word, in the heap (young generation, old generation, constant area); different
zones are apart. -/
structure Zones where
  stack : Nat → Nat → Prop
  ctx : Nat → Nat → Prop
  heap : Nat → Nat → Prop
  /-- The epoch's allocation area `[heap0, heap0 + room)` (#1720 `RG_ALLOC`). -/
  alloc : Nat → Nat → Prop
  stack_ctx : ∀ a1 w1 a2 w2, stack a1 w1 → ctx a2 w2 → Sep a1 w1 a2 w2
  stack_heap : ∀ a1 w1 a2 w2, stack a1 w1 → heap a2 w2 → Sep a1 w1 a2 w2
  ctx_heap : ∀ a1 w1 a2 w2, ctx a1 w1 → heap a2 w2 → Sep a1 w1 a2 w2
  stack_alloc : ∀ a1 w1 a2 w2, stack a1 w1 → alloc a2 w2 → Sep a1 w1 a2 w2
  ctx_alloc : ∀ a1 w1 a2 w2, ctx a1 w1 → alloc a2 w2 → Sep a1 w1 a2 w2
  /-- The allocation area is apart from every term object of the epoch. `heap` is the heap as of
  the **epoch's opening** (it does not grow with the heap register as the code bumps it through
  `[heap0, heap0 + room)`); `st.terms` lies outside the allocation area at the opening
  (`gc_filter_facts` keeps a term across a collection only for a root-held `Val`, #1802), and what a
  branch adds to it (`name_field`) is a field of such an object, read from the epoch's entry memory,
  so a `TermWord` learned mid-epoch (a later tag / size fact) is a word of an object as it was at
  the opening. -/
  alloc_heap : ∀ a1 w1 a2 w2, alloc a1 w1 → heap a2 w2 → Sep a1 w1 a2 w2
  /-- Option 3 mutable `MatchCtx` cursor zone (`RG_CURSOR`), disjoint from the other 4 zones. -/
  cursor : Nat → Nat → Prop := fun _ _ => False
  stack_cursor : ∀ a1 w1 a2 w2, stack a1 w1 → cursor a2 w2 → Sep a1 w1 a2 w2 := by
    intro _ _ _ _ _ h; exact False.elim h
  ctx_cursor : ∀ a1 w1 a2 w2, ctx a1 w1 → cursor a2 w2 → Sep a1 w1 a2 w2 := by
    intro _ _ _ _ _ h; exact False.elim h
  alloc_cursor : ∀ a1 w1 a2 w2, alloc a1 w1 → cursor a2 w2 → Sep a1 w1 a2 w2 := by
    intro _ _ _ _ _ h; exact False.elim h
  heap_cursor : ∀ a1 w1 a2 w2, heap a1 w1 → cursor a2 w2 → Sep a1 w1 a2 w2 := by
    intro _ _ _ _ _ h; exact False.elim h

/-- **Every known region's range lies in its zone** (without wrapping). -/
structure RegionFacts (Zn : Zones) (E : WEnv) (ρ : Nat → BitVec 64) (st : certcheck_mach.MState) :
    Prop where
  stack : ∀ k w, 0 < w.val → StackWord k w st →
    (E.spEntry + k.bv).toNat + w.val ≤ 2 ^ 64 ∧ Zn.stack (E.spEntry + k.bv).toNat w.val
  ctx : ∀ k, certcheck_mach.ctx_real_offset k = ok true →
    (E.ctx + k.bv).toNat + 8 ≤ 2 ^ 64 ∧ Zn.ctx (E.ctx + k.bv).toNat 8
  alloc : ∀ b k w, 0 < w.val → HeapWord b k w st →
    (ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧ Zn.alloc (ρ b.val + k.bv).toNat w.val
  term : ∀ b k w, 0 < w.val → TermWord b k w st →
    (ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧ Zn.heap (ρ b.val + k.bv).toNat w.val
  /-- Every `RG_CURSOR` access (`SUB_BIN_SIZE` / `SUB_BIN_OFFSET` on `st.ctx_slots`) lies in
  `Zn.cursor` (without wrapping). -/
  cursor : ∀ b k w, 0 < w.val → certcheck_mach.cursor_region_of st b k w = ok certcheck_mach.RG_CURSOR →
    (ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧ Zn.cursor (ρ b.val + k.bv).toNat w.val

/-- If `x ∈ xs.val`, `contains xs x` returns `ok true`. -/
theorem contains_of_mem {xs : Slice Std.U32} {x : Std.U32} (hx : x ∈ xs.val) :
    certcheck_mach.contains xs x = ok true := by
  have len : (Slice.len xs).val = xs.val.length := by simp
  have key : ∀ (n : Nat) (i : Std.Usize) (f : Bool), xs.val.length - i.val = n →
      (f = true ∨ ∃ j, ∃ hj : j < xs.val.length, i.val ≤ j ∧ xs.val[j] = x) →
      loop (fun (p : Std.Usize × Bool) => certcheck_mach.contains_loop.body xs x p.1 p.2) (i, f) = ok true := by
    intro n
    induction n with
    | zero =>
      rintro i f hn hf
      have ht : f = true := hf.resolve_right fun ⟨j, hj, hle, _⟩ => by omega
      have hge : ¬ i < Slice.len xs := fun hc => by
        have : i.val < (Slice.len xs).val := hc
        omega
      rw [loop.eq_1]
      have hb : certcheck_mach.contains_loop.body xs x i f = ok (.done true) := by
        unfold certcheck_mach.contains_loop.body
        simp [hge, ht]
      simp only [hb, bind_ok]
    | succ n ih =>
      rintro i f hn hf
      have hi : i.val < xs.val.length := by omega
      have hlt : i < Slice.len xs := by
        show i.val < (Slice.len xs).val
        omega
      rw [loop.eq_1]
      cases f with
      | true =>
        have hb : certcheck_mach.contains_loop.body xs x i true = ok (.done true) := by
          unfold certcheck_mach.contains_loop.body
          simp [hlt]
        simp only [hb, bind_ok]
      | false =>
        obtain ⟨i', hi', hv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
          (UScalar.add_spec (x := i) (y := 1#usize) (by
            have := (Slice.len xs).hBounds; scalar_tac))
        have hx' : Slice.index_usize xs i = ok xs.val[i.val] := by
          unfold Slice.index_usize
          rw [show xs[i]? = xs.val[i.val]? from rfl, List.getElem?_eq_getElem hi]
          rfl
        have hb : certcheck_mach.contains_loop.body xs x i false = ok (.cont (i', decide (xs.val[i.val] = x))) := by
          unfold certcheck_mach.contains_loop.body
          simp [hlt, hx', hi']
        simp only [hb, bind_ok]
        have hv' : i'.val = i.val + 1 := by simpa using hv
        refine ih i' _ (by omega) ?_
        obtain hf | ⟨j, hj, hle, he⟩ := hf
        · cases hf
        by_cases hji : j = i.val
        · subst hji
          exact .inl (by simp only [decide_eq_true_eq]; exact he)
        · exact .inr ⟨j, hj, by omega, he⟩
  unfold certcheck_mach.contains certcheck_mach.contains_loop
  obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx
  exact key xs.val.length 0#usize false (by simp) (.inr ⟨j, hj, Nat.zero_le _, hxj⟩)

/-- Empty `ctx_slots` satisfies `RegionFacts.no_cursor`. -/
theorem no_cursor_of_nil {st : certcheck_mach.MState} (h : st.ctx_slots.val = []) :
    ∀ b k w, certcheck_mach.cursor_region_of st b k w ≠ ok certcheck_mach.RG_CURSOR := by
  intro b k w he
  unfold certcheck_mach.cursor_region_of at he
  split at he
  · obtain ⟨b1, hb1, he⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp he
    split at he
    · rename_i ht
      have hb1t : certcheck_mach.contains (alloc.vec.Vec.deref st.ctx_slots) b = ok true := by
        simpa [ht] using hb1
      have hmem : b ∈ st.ctx_slots.val := by
        simpa [BeamcProofs.Ssa.deref_val] using contains_mem hb1t
      simp [h] at hmem
    · exact absurd (Result.ok_injective he) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
  · exact absurd (Result.ok_injective he) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])

/-- Empty `ctx_slots` satisfies `RegionFacts.cursor`. -/
theorem cursor_of_nil {Zn : Zones} {ρ : Nat → BitVec 64} {st : certcheck_mach.MState}
    (h : st.ctx_slots.val = []) :
    ∀ b k w, 0 < w.val → certcheck_mach.cursor_region_of st b k w = ok certcheck_mach.RG_CURSOR →
      (ρ b.val + k.bv).toNat + w.val ≤ 2 ^ 64 ∧ Zn.cursor (ρ b.val + k.bv).toNat w.val :=
  fun b k w _ he => absurd he (no_cursor_of_nil h b k w)

/-- The premise `Coh` keeps: some zones the known regions lie in. -/
def RegionFactsE (E : WEnv) (ρ : Nat → BitVec 64) (st : certcheck_mach.MState) : Prop :=
  ∃ Zn : Zones, RegionFacts Zn E ρ st

theorem baseWord_other {n : BeamcCore.Opt.ssa_sym.sym.Node} (h1 : n ≠ .SpEntry) (h2 : n ≠ .Ctx)
    (E : WEnv) (ρ : Nat → BitVec 64) (b : Std.U32) : baseWord E ρ n b = ρ b.val := by
  cases n <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

/-- **`REGION-APART` from the facts.** -/
theorem RegionFacts.apart {Zn : Zones} {E : WEnv} {ρ : Nat → BitVec 64}
    {st : certcheck_mach.MState} (h : RegionFacts Zn E ρ st) : RegionApartE E ρ st := by
  refine regionApartE_of_zones (fun r a w => (r = certcheck_mach.RG_STACK ∧ Zn.stack a w) ∨
      (r = certcheck_mach.RG_CTX ∧ Zn.ctx a w) ∨ (r = certcheck_mach.RG_ALLOC ∧ Zn.alloc a w) ∨
      (r = certcheck_mach.RG_HEAP ∧ Zn.heap a w) ∨ (r = certcheck_mach.RG_CURSOR ∧ Zn.cursor a w))
    ?_ ?_
  · intro n b k w r hw hreg hr
    rcases regionAt_cases hreg hr with ⟨rfl, rfl, hs⟩ | ⟨rfl, rfl, hw8, hc⟩ |
      ⟨n1, n2, ⟨rfl, hh⟩ | ⟨rfl, ht⟩⟩ | ⟨n1, n2, -, rfl, hcur⟩
    · obtain ⟨o, z⟩ := h.stack k w hw hs
      exact ⟨o, .inl ⟨rfl, z⟩⟩
    · subst hw8
      obtain ⟨o, z⟩ := h.ctx k hc
      exact ⟨o, .inr (.inl ⟨rfl, z⟩)⟩
    · rw [baseWord_other n1 n2]
      obtain ⟨o, z⟩ := h.alloc b k w hw hh
      exact ⟨o, .inr (.inr (.inl ⟨rfl, z⟩))⟩
    · rw [baseWord_other n1 n2]
      obtain ⟨o, z⟩ := h.term b k w hw ht
      exact ⟨o, .inr (.inr (.inr (.inl ⟨rfl, z⟩)))⟩
    · rw [baseWord_other n1 n2]
      obtain ⟨o, z⟩ := h.cursor b k w hw hcur
      exact ⟨o, .inr (.inr (.inr (.inr ⟨rfl, z⟩)))⟩
  · intro r1 r2 a1 w1 a2 w2 ne z1 z2
    rcases z1 with ⟨rfl, z1⟩ | ⟨rfl, z1⟩ | ⟨rfl, z1⟩ | ⟨rfl, z1⟩ | ⟨rfl, z1⟩ <;>
      rcases z2 with ⟨rfl, z2⟩ | ⟨rfl, z2⟩ | ⟨rfl, z2⟩ | ⟨rfl, z2⟩ | ⟨rfl, z2⟩ <;>
      first
        | exact absurd rfl ne
        | exact Zn.stack_ctx _ _ _ _ z1 z2
        | exact (Zn.stack_ctx _ _ _ _ z2 z1).symm
        | exact Zn.stack_heap _ _ _ _ z1 z2
        | exact (Zn.stack_heap _ _ _ _ z2 z1).symm
        | exact Zn.ctx_heap _ _ _ _ z1 z2
        | exact (Zn.ctx_heap _ _ _ _ z2 z1).symm
        | exact Zn.stack_alloc _ _ _ _ z1 z2
        | exact (Zn.stack_alloc _ _ _ _ z2 z1).symm
        | exact Zn.ctx_alloc _ _ _ _ z1 z2
        | exact (Zn.ctx_alloc _ _ _ _ z2 z1).symm
        | exact Zn.alloc_heap _ _ _ _ z1 z2
        | exact (Zn.alloc_heap _ _ _ _ z2 z1).symm
        | exact Zn.stack_cursor _ _ _ _ z1 z2
        | exact (Zn.stack_cursor _ _ _ _ z2 z1).symm
        | exact Zn.ctx_cursor _ _ _ _ z1 z2
        | exact (Zn.ctx_cursor _ _ _ _ z2 z1).symm
        | exact Zn.alloc_cursor _ _ _ _ z1 z2
        | exact (Zn.alloc_cursor _ _ _ _ z2 z1).symm
        | exact Zn.heap_cursor _ _ _ _ z1 z2
        | exact (Zn.heap_cursor _ _ _ _ z2 z1).symm

theorem RegionFactsE.apart {E : WEnv} {ρ : Nat → BitVec 64} {st : certcheck_mach.MState}
    (h : RegionFactsE E ρ st) : RegionApartE E ρ st :=
  let ⟨_, h⟩ := h; h.apart

/-- The facts stay when only `ρ` off the region bases, `E` off the entry SP and `ctx`, and the
state off its region fields change. -/
theorem RegionFacts.mono {Zn : Zones} {E E' : WEnv} {ρ ρ' : Nat → BitVec 64}
    {st st' : certcheck_mach.MState}
    (h : RegionFacts Zn E ρ st) (hsp : E'.spEntry = E.spEntry) (hctx : E'.ctx = E.ctx)
    (hρ : ∀ b : Std.U32, ((b = st.heap0 ∧ st.room > 0#i64) ∨
      certcheck_mach.contains (alloc.vec.Vec.deref st.terms) b = ok true ∨
      certcheck_mach.contains (alloc.vec.Vec.deref st.ctx_slots) b = ok true) → ρ' b.val = ρ b.val)
    (hst : RegionSame st st') : RegionFacts Zn E' ρ' st' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, -, -, -, -, -, -, -, e15⟩ := hst
  refine ⟨fun k w hw hs => ?_, fun k hc => ?_, fun b k w hw hh => ?_, fun b k w hw ht => ?_,
    fun b k w hw hcur => ?_⟩
  · unfold StackWord at hs
    rw [e1, e2] at hs
    rw [hsp]; exact h.stack k w hw hs
  · rw [hctx]; exact h.ctx k hc
  · unfold HeapWord at hh
    rw [e6, e7] at hh
    rw [hρ b (.inl ⟨hh.1, hh.2.1⟩)]; exact h.alloc b k w hw hh
  · unfold TermWord boxedTest at ht
    rw [e3, e4, e5] at ht
    rw [hρ b (.inr (.inl ht.1))]; exact h.term b k w hw ht
  · have hce : certcheck_mach.cursor_region_of st' b k w = certcheck_mach.cursor_region_of st b k w := by
      unfold certcheck_mach.cursor_region_of; rw [e15]
    rw [hce] at hcur
    have hmem : certcheck_mach.contains (alloc.vec.Vec.deref st.ctx_slots) b = ok true := by
      unfold certcheck_mach.cursor_region_of at hcur
      split at hcur
      · obtain ⟨b1, hb1, hcur⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcur
        split at hcur
        · rename_i ht; simpa [ht] using hb1
        · exact absurd (Result.ok_injective hcur) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
      · exact absurd (Result.ok_injective hcur) (by simp [certcheck_mach.RG_NONE, certcheck_mach.RG_CURSOR])
    rw [hρ b (.inr (.inr hmem))]; exact h.cursor b k w hw hcur

theorem RegionFactsE.mono {E E' : WEnv} {ρ ρ' : Nat → BitVec 64} {st st' : certcheck_mach.MState}
    (h : RegionFactsE E ρ st) (hsp : E'.spEntry = E.spEntry) (hctx : E'.ctx = E.ctx)
    (hρ : ∀ b : Std.U32, ((b = st.heap0 ∧ st.room > 0#i64) ∨
      certcheck_mach.contains (alloc.vec.Vec.deref st.terms) b = ok true ∨
      certcheck_mach.contains (alloc.vec.Vec.deref st.ctx_slots) b = ok true) → ρ' b.val = ρ b.val)
    (hst : RegionSame st st') : RegionFactsE E' ρ' st' :=
  let ⟨Zn, h⟩ := h; ⟨Zn, h.mono hsp hctx hρ hst⟩

/-- The facts are kept when the valuation only grows above the region's base nodes. -/
theorem RegionFactsE.extend {E E' : WEnv} {ρ ρ' : Nat → BitVec 64} {st st' : certcheck_mach.MState}
    {n0 : Nat} (h : RegionFactsE E ρ st) (hsp : E'.spEntry = E.spEntry) (hctx : E'.ctx = E.ctx)
    (below : RegionBelow st n0) (hold : ∀ x, x < n0 → ρ' x = ρ x) (hst : RegionSame st st') :
    RegionFactsE E' ρ' st' :=
  RegionFactsE.mono h hsp hctx (fun b hb => hold _ (by
    rcases hb with ⟨rfl, hr⟩ | hc | hcs
    · exact below.1 hr
    · exact below.2.1 _ (by simpa [alloc.vec.Vec.deref] using contains_mem hc)
    · exact below.2.2 _ (by simpa [alloc.vec.Vec.deref] using contains_mem hcs))) hst

/-- `RegionFacts.mono` when the valuation only grows above the region's base nodes (zones fixed). -/
theorem RegionFacts.extend {Zn : Zones} {E E' : WEnv} {ρ ρ' : Nat → BitVec 64}
    {st st' : certcheck_mach.MState} {n0 : Nat} (h : RegionFacts Zn E ρ st)
    (hsp : E'.spEntry = E.spEntry) (hctx : E'.ctx = E.ctx)
    (below : RegionBelow st n0) (hold : ∀ x, x < n0 → ρ' x = ρ x) (hst : RegionSame st st') :
    RegionFacts Zn E' ρ' st' :=
  RegionFacts.mono h hsp hctx (fun b hb => hold _ (by
    rcases hb with ⟨rfl, hr⟩ | hc | hcs
    · exact below.1 hr
    · exact below.2.1 _ (by simpa [alloc.vec.Vec.deref] using contains_mem hc)
    · exact below.2.2 _ (by simpa [alloc.vec.Vec.deref] using contains_mem hcs))) hst

end BeamcProofs.CertCheck.Region
