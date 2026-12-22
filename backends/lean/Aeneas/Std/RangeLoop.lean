module

public import Aeneas.Std.WP
public import Aeneas.Std.RangeIter

/-! Invariant rules for `for i in a..b` loops over unsigned integers.
Aeneas turns such a loop into `loop body (iter, state)`, whose body asks the range for its next
index and stops when there is none. `loop.spec_range` supplies the measure and carries the range,
and `IteratorRange.next_*_bind_spec` splits a body into its last turn and any other. A proof
of a loop then states its invariant over the index reached and the loop's state, and nothing about
the iterator. -/

public section

namespace Aeneas.Std

open Result WP ScalarElab

/-- `it1` is `it` after it gave out the index `it.start`. -/
structure core.ops.range.Range.Advanced {ty : UScalarTy}
    (it it1 : core.ops.range.Range (UScalar ty)) : Prop where
  inside : it.start.val < it.end.val
  same_end : it1.end = it.end
  next : it1.start.val = it.start.val + 1

/-- The index given out is inside the range the loop started with. -/
theorem core.ops.range.Range.Advanced.lt {ty : UScalarTy}
    {it it1 iter : core.ops.range.Range (UScalar ty)}
    (h : it.Advanced it1) (hend : it.end = iter.end) : it.start.val < iter.end.val :=
  hend ▸ h.inside

/-- A range loop meets `post` when each turn keeps `inv`, which is stated over the index reached
and the loop's state. -/
theorem loop.spec_range {ty : UScalarTy} {α : Type u} {β : Type v}
    {body : core.ops.range.Range (UScalar ty) × α →
      Result (ControlFlow (core.ops.range.Range (UScalar ty) × α) β)}
    {iter : core.ops.range.Range (UScalar ty)} {x : α} {post : β → Prop}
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
    · obtain ⟨⟨hlt, hend1, hnext⟩, hinv1⟩ := h
      refine ⟨⟨hend1.trans hend, by simpa [hnext] using hinv1⟩, ?_⟩
      simp only [hend1]; omega
    · exact h
  · exact ⟨rfl, h0⟩

/-- `loop.spec_range` for a loop whose only state is the range. -/
theorem loop.spec_range_scan_inv {ty : UScalarTy} {β : Type v}
    {body : core.ops.range.Range (UScalar ty) →
      Result (ControlFlow (core.ops.range.Range (UScalar ty)) β)}
    {iter : core.ops.range.Range (UScalar ty)} {post : β → Prop}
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
    · obtain ⟨⟨hlt, hend1, hnext⟩, hinv1⟩ := h
      refine ⟨⟨hend1.trans hend, by simpa [hnext] using hinv1⟩, ?_⟩
      simp only [hend1]; omega
    · exact h
  · exact ⟨rfl, h0⟩

/-- `loop.spec_range_scan_inv` for a loop which needs no invariant. -/
theorem loop.spec_range_scan {ty : UScalarTy} {β : Type v}
    {body : core.ops.range.Range (UScalar ty) →
      Result (ControlFlow (core.ops.range.Range (UScalar ty)) β)}
    {iter : core.ops.range.Range (UScalar ty)} {post : β → Prop}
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
theorem core.iter.range.IteratorRange.next_UScalar_bind_spec {ty : UScalarTy} {γ : Type u}
    {cloneInst : core.clone.Clone (UScalar ty)}
    {partialOrdInst : core.cmp.PartialOrd (UScalar ty) (UScalar ty)}
    (h_clone : ∀ x : UScalar ty, cloneInst.clone x = ok x)
    (h_lt : ∀ a b : UScalar ty, partialOrdInst.lt a b = ok (decide (a.val < b.val)))
    {it : core.ops.range.Range (UScalar ty)}
    {k : Option (UScalar ty) → core.ops.range.Range (UScalar ty) → Result γ} {Q : γ → Prop}
    (hlast : it.end.val ≤ it.start.val → ∀ it1, k none it1 ⦃ Q ⦄)
    (hturn : ∀ it1, it.Advanced it1 → k (some it.start) it1 ⦃ Q ⦄) :
    (do
      let (o, it1) ← core.iter.range.IteratorRange.next
        (core.iter.range.UScalarStep ty cloneInst partialOrdInst) it
      k o it1) ⦃ Q ⦄ := by
  apply WP.spec_bind (core.iter.range.IteratorRange.next_UScalar_spec h_clone h_lt it)
  rintro ⟨o, it1⟩ ⟨hit, hend⟩
  by_cases hlt : it.start.val < it.end.val
  · simp only [hlt, ite_true] at hit
    obtain ⟨rfl, hs⟩ := hit
    exact hturn it1 ⟨hlt, hend, hs⟩
  · simp only [hlt, ite_false] at hit
    obtain ⟨rfl, _⟩ := hit
    exact hlast (by omega) it1

uscalar
theorem core.iter.range.IteratorRange.next_'S_bind_spec {γ : Type u}
    {it : core.ops.range.Range «%S»}
    {k : Option «%S» → core.ops.range.Range «%S» → Result γ} {Q : γ → Prop}
    (hlast : it.end.val ≤ it.start.val → ∀ it1, k none it1 ⦃ Q ⦄)
    (hturn : ∀ it1, it.Advanced it1 → k (some it.start) it1 ⦃ Q ⦄) :
    (do
      let (o, it1) ← core.iter.range.IteratorRange.next core.iter.range.Step'S it
      k o it1) ⦃ Q ⦄ :=
  core.iter.range.IteratorRange.next_UScalar_bind_spec (by simp) (by intros; rfl) hlast hturn

end Aeneas.Std
