import BeamcProofs.CertCheck.SegprodLink

/-!
# Three pushed steps, linked in a row

`segprod`'s `TailMfa` arm pushes a barrier, the `FrameExit`'s reloads and the return's `End`, and
links each to the next: from `n = steps.length` on they are steps `n`, `n + 1` and `n + 2`, each
with its `next`, and the only end added is `(n + 2, e)`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck

/-- `push_step` then `link`: the new step is at `steps.length`, the linked one gets its `next`,
everything else stays. `link`'s index check bounds `v`: it is a step pushed before, or the new
step itself (then the new step's `next`, `nx`, is set). -/
theorem push_link {p p1 p2 : Prod'} {f f' v i : U32} {kind : StepKind}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h1 : p1.steps.val = p.steps.val ++ [fresh kind ws]) (hi : i.val = p.steps.val.length)
    (h2 : mach_verify.segprod.link p1 f v i = ok (p2, f')) :
    p2.steps.val.length = p.steps.val.length + 1 ∧
      (∃ nx, p2.steps.val[p.steps.val.length]? = some { fresh kind ws with next := nx } ∧
        (v = opt_verify.seg.NONE ∨ v.val < p.steps.val.length → nx = opt_verify.seg.NONE)) ∧
      (∀ j, j < p.steps.val.length → j ≠ v.val → p2.steps.val[j]? = p.steps.val[j]?) ∧
      (v ≠ opt_verify.seg.NONE → ∀ b, p.steps.val[v.val]? = some b →
        p2.steps.val[v.val]? = some { b with next := i }) := by
  obtain ⟨-, -, -, hn, hs⟩ := link_ok h2
  by_cases hN : v = opt_verify.seg.NONE
  · have e := hn hN
    rw [e, h1]
    refine ⟨by simp, ⟨opt_verify.seg.NONE, by simp [fresh], fun _ => rfl⟩,
      fun j hj _ => List.getElem?_append_left hj, fun c => absurd hN c⟩
  · obtain ⟨hlt1, e⟩ := hs hN
    refine ⟨by rw [e, List.length_set, h1]; simp, ?_, fun j hj hjv => ?_, fun _ b hb => ?_⟩
    · by_cases hvn : v.val = p.steps.val.length
      · refine ⟨i, ?_, fun c => ?_⟩
        · have hnew : p1.steps.val[v.val]? = some (fresh kind ws) := by rw [h1, hvn]; simp
          rw [e, ← hvn, List.getElem?_set_self hlt1, (List.getElem?_eq_some_iff.mp hnew).2]
        · rcases c with c | c
          · exact absurd c hN
          · omega
      · exact ⟨opt_verify.seg.NONE, by
          rw [e, List.getElem?_set_ne hvn, h1]; simp [fresh], fun _ => rfl⟩
    · rw [e, List.getElem?_set_ne (Ne.symm hjv), h1]; exact List.getElem?_append_left hj
    · have hlt : v.val < p.steps.val.length := (List.getElem?_eq_some_iff.mp hb).1
      have hget : p1.steps.val[v.val]? = p.steps.val[v.val]? := by
        rw [h1]; exact List.getElem?_append_left hlt
      rw [e, List.getElem?_set_self hlt1]
      have hb1 := List.getElem?_eq_some_iff.mp (hget.trans hb)
      rw [hb1.2]

/-- **The `TailMfa` arm's steps**: barrier, reloads, `End` at `n`, `n + 1`, `n + 2`. -/
theorem push_three {p p1 p2 p3 p4 p5 p6 : Prod'} {first prev b x e f1 f2 f3 : U32}
    {kb kx : StepKind} {wb wx : alloc.vec.Vec opt_verify.seg.Write} {en : opt_verify.seg.SegEnd}
    (h1 : mach_verify.segprod.push_step p kb wb = ok (.Ok b, p1))
    (l1 : mach_verify.segprod.link p1 first prev b = ok (p2, f1))
    (h2 : mach_verify.segprod.push_step p2 kx wx = ok (.Ok x, p3))
    (l2 : mach_verify.segprod.link p3 f1 b x = ok (p4, f2))
    (h3 : mach_verify.segprod.push_end p4 en = ok (.Ok e, p5))
    (l3 : mach_verify.segprod.link p5 f2 x e = ok (p6, f3)) :
    b.val = p.steps.val.length ∧ x.val = p.steps.val.length + 1 ∧
      e.val = p.steps.val.length + 2 ∧
      p6.steps.val.length = p.steps.val.length + 3 ∧
      p6.steps.val[p.steps.val.length]? = some { fresh kb wb with next := x } ∧
      p6.steps.val[p.steps.val.length + 1]? = some { fresh kx wx with next := e } ∧
      p6.steps.val[p.steps.val.length + 2]? = some (fresh .End (alloc.vec.Vec.new _)) ∧
      p6.ends.val = p.ends.val ++ [(e, en)] ∧ Rest p p6 ∧
      f3 = (if first = opt_verify.seg.NONE then b else first) ∧
      (∀ j, j < p.steps.val.length → j ≠ prev.val → p6.steps.val[j]? = p.steps.val[j]?) ∧
      (prev ≠ opt_verify.seg.NONE → ∀ a, p.steps.val[prev.val]? = some a →
        p6.steps.val[prev.val]? = some { a with next := b }) := by
  have hbN := push_step_none h1 _ rfl
  have hxN := push_step_none h2 _ rfl
  rcases push_step_ok h1 with ⟨c, -⟩ | ⟨b', eb, hb, s1, r1, d1⟩
  · cases c
  cases eb
  rcases push_step_ok h2 with ⟨c, -⟩ | ⟨x', ex, hx, s2, r2, d2⟩
  · cases c
  cases ex
  rcases push_end_ok h3 with ⟨c, -⟩ | ⟨e', ee, he, s3, r3, d3⟩
  · exact absurd rfl (c _)
  cases ee
  obtain ⟨n1, ⟨nx1, a1, -⟩, k1, v1⟩ := push_link s1 hb l1
  obtain ⟨n2, ⟨nx2, a2, -⟩, k2, v2⟩ := push_link s2 hx l2
  obtain ⟨n3, ⟨nx3, a3, z3⟩, k3, v3⟩ := push_link s3 he l3
  obtain ⟨g1, q1, m1, -, -⟩ := link_ok l1
  obtain ⟨g2, q2, m2, -, -⟩ := link_ok l2
  obtain ⟨g3, q3, m3, -, -⟩ := link_ok l3
  have f1N : f1 ≠ opt_verify.seg.NONE := by rw [g1]; split <;> assumption
  have x' : x.val = p.steps.val.length + 1 := by omega
  have e' : e.val = p.steps.val.length + 2 := by omega
  obtain rfl := z3 (.inr (by omega))
  rw [n2, n1] at a3
  rw [n1] at a2 k2
  rw [n2, n1] at k3
  have b2 := v2 hbN { fresh kb wb with next := nx1 } (by rw [hb]; exact a1)
  have c3 := v3 hxN { fresh kx wx with next := nx2 } (by rw [x']; exact a2)
  refine ⟨hb, x', e', by omega, ?_, ?_, a3, ?_, ?_, ?_, fun j hj hjp => ?_, fun hp a ha => ?_⟩
  · rw [k3 _ (by omega) (by omega), ← hb]; exact b2
  · rw [← x']; exact c3
  · rw [m3, d3, m2, d2, m1, d1]
  · exact ⟨by rw [q3.ri, r3.ri, q2.ri, r2.ri, q1.ri, r1.ri],
      by rw [q3.labelPos, r3.labelPos, q2.labelPos, r2.labelPos, q1.labelPos, r1.labelPos],
      by rw [q3.isCut, r3.isCut, q2.isCut, r2.isCut, q1.isCut, r1.isCut],
      by rw [q3.frame, r3.frame, q2.frame, r2.frame, q1.frame, r1.frame]⟩
  · have f2e : f2 = f1 := by rw [g2, if_neg f1N]
    rw [g3, f2e, if_neg f1N, g1]
  · rw [k3 j (by omega) (by omega), k2 j (by omega) (by omega), k1 j hj hjp]
  · have hlt : prev.val < p.steps.val.length := (List.getElem?_eq_some_iff.mp ha).1
    rw [k3 _ (by omega) (by omega), k2 _ (by omega) (by omega)]
    exact v1 hp a ha

end BeamcProofs.CertCheck.SegprodTrace
