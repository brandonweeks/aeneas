module

public import Aeneas.Std.WP
public import Aeneas.Std.RangeIter

/-! Invariant rules for `for i in a..b` loops over `usize`.
Aeneas turns such a loop into `loop body (iter, state)`, whose body asks the range for its next
index and stops when there is none. `loop.spec_range` supplies the measure and carries the range,
and `IteratorRange.next_Usize_bind_spec` splits a body into its last turn and any other. A proof
of a loop then states its invariant over the index reached and the loop's state, and nothing about
the iterator. -/

public section

namespace Aeneas.Std

open Result WP

/-- `it1` is `it` after it gave out the index `it.start`. -/
structure core.ops.range.Range.Advanced (it it1 : core.ops.range.Range Usize) : Prop where
  inside : it.start.val < it.end.val
  same_end : it1.end = it.end
  next : it1.start.val = it.start.val + 1

/-- The index given out is inside the range the loop started with. -/
theorem core.ops.range.Range.Advanced.lt {it it1 iter : core.ops.range.Range Usize}
    (h : it.Advanced it1) (hend : it.end = iter.end) : it.start.val < iter.end.val :=
  hend ▸ h.inside

/-- A range loop meets `post` when each turn keeps `inv`, which is stated over the index reached
and the loop's state. -/
theorem loop.spec_range {α β : Type}
    {body : core.ops.range.Range Usize × α →
      Result (ControlFlow (core.ops.range.Range Usize × α) β)}
    {iter : core.ops.range.Range Usize} {x : α} {post : β → Prop}
    (inv : Nat → α → Prop) (h0 : inv iter.start.val x)
    (hbody : ∀ it a, it.end = iter.end → inv it.start.val a →
      body (it, a) ⦃ r =>
        match r with
        | .done y => post y
        | .cont (it1, a1) => it.Advanced it1 ∧ inv (it.start.val + 1) a1 ⦄) :
    loop body (iter, x) ⦃ post ⦄ := by
  apply loop.spec_decr_nat (fun p => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = iter.end ∧ inv p.1.start.val p.2)
  · rintro ⟨it, a⟩ ⟨hend, hinv⟩
    apply WP.spec_mono (hbody it a hend hinv)
    rintro (⟨it1, a1⟩ | y) h
    · obtain ⟨hadv, hinv1⟩ := h
      have := hadv.inside
      have := hadv.next
      refine ⟨⟨hadv.same_end.trans hend, ?_⟩, ?_⟩
      · simpa [hadv.next] using hinv1
      · simp only [hadv.same_end]; omega
    · exact h
  · exact ⟨rfl, h0⟩

/-- `loop.spec_range` with an invariant over the index reached, for a loop whose only state is
the range. -/
theorem loop.spec_range_scan_inv {β : Type}
    {body : core.ops.range.Range Usize →
      Result (ControlFlow (core.ops.range.Range Usize) β)}
    {iter : core.ops.range.Range Usize} {post : β → Prop}
    (inv : Nat → Prop) (h0 : inv iter.start.val)
    (hbody : ∀ it, it.end = iter.end → inv it.start.val →
      body it ⦃ r =>
        match r with
        | .done y => post y
        | .cont it1 => it.Advanced it1 ∧ inv (it.start.val + 1) ⦄) :
    loop body iter ⦃ post ⦄ := by
  apply loop.spec_decr_nat (fun p => p.end.val - p.start.val)
    (fun p => p.end = iter.end ∧ inv p.start.val)
  · rintro it ⟨hend, hinv⟩
    apply WP.spec_mono (hbody it hend hinv)
    rintro (it1 | y) h
    · obtain ⟨hadv, hinv1⟩ := h
      have := hadv.inside
      have := hadv.next
      refine ⟨⟨hadv.same_end.trans hend, by simpa [hadv.next] using hinv1⟩, ?_⟩
      simp only [hadv.same_end]; omega
    · exact h
  · exact ⟨rfl, h0⟩

/-- `loop.spec_range` for a loop whose only state is the range. -/
theorem loop.spec_range_scan {β : Type}
    {body : core.ops.range.Range Usize →
      Result (ControlFlow (core.ops.range.Range Usize) β)}
    {iter : core.ops.range.Range Usize} {post : β → Prop}
    (hbody : ∀ it, it.end = iter.end →
      body it ⦃ r =>
        match r with
        | .done y => post y
        | .cont it1 => it.Advanced it1 ⦄) :
    loop body iter ⦃ post ⦄ :=
  loop.spec_range_scan_inv (fun _ => True) trivial fun it hend _ =>
    WP.spec_mono (hbody it hend) fun r h => by
      rcases r with it1 | y
      · exact ⟨h, trivial⟩
      · exact h

/-- One turn of a range loop: either the range is spent, or it gives out `it.start` and moves on
by one. -/
theorem core.iter.range.IteratorRange.next_Usize_bind_spec {γ : Type}
    {it : core.ops.range.Range Usize}
    {k : Option Usize → core.ops.range.Range Usize → Result γ} {Q : γ → Prop}
    (hlast : it.end.val ≤ it.start.val → ∀ it1, k none it1 ⦃ Q ⦄)
    (hturn : ∀ it1, it.Advanced it1 → k (some it.start) it1 ⦃ Q ⦄) :
    (do
      let (o, it1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      k o it1) ⦃ Q ⦄ := by
  apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_spec it)
  rintro ⟨o, it1⟩ ⟨hit, hend⟩
  by_cases hlt : it.start.val < it.end.val
  · simp only [hlt, ite_true] at hit
    obtain ⟨rfl, hs⟩ := hit
    exact hturn it1 ⟨hlt, hend, hs⟩
  · simp only [hlt, ite_false] at hit
    obtain ⟨rfl, _⟩ := hit
    exact hlast (by omega) it1

end Aeneas.Std
