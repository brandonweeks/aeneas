module
import Aeneas.Std.RangeLoop
import Aeneas.Tactic.Step

/-! Tests that the rules for range loops apply to code shaped like what Aeneas generates. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace range_loop

/-! ## A loop with a state: `for i in 0..n { x += 2; }`, over `u32` -/

def double_loop.body (iter : core.ops.range.Range U32) (x : U32) :
    Result (ControlFlow ((core.ops.range.Range U32) × U32) U32) := do
  let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done x)
  | some _ =>
    let x1 ← x + 2#u32
    ok (cont (iter1, x1))

def double (n : U32) : Result U32 :=
  loop (fun (iter, x) => double_loop.body iter x) ({ start := 0#u32, «end» := n }, 0#u32)

example (n : U32) (h : 2 * n.val ≤ U32.max) : double n ⦃ r => r.val = 2 * n.val ⦄ := by
  unfold double
  apply loop.spec_range (fun i (x : U32) => i ≤ n.val ∧ x.val = 2 * i)
  · simp
  · rintro it x hend ⟨hle, hx⟩
    unfold double_loop.body
    apply core.iter.range.IteratorRange.next_U32_bind_spec
    · intro hlast _
      simp only [WP.spec_ok]
      grind
    · intro it1 hadv
      have := hadv.lt hend
      step*

/-! ## A loop whose only state is the range, with an early exit
(the extraction of `tests/src/issue-1206-loop-break.rs`) -/

def first_nonzero_loop.body (xs : Slice U8) (idx : Usize) (iter : core.ops.range.Range Usize) :
    Result (ControlFlow (core.ops.range.Range Usize) Usize) := do
  let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done idx)
  | some i =>
    let i1 ← Slice.index_usize xs i
    if i1 != 0#u8
    then ok (done i)
    else ok (cont iter1)

def first_nonzero (xs : Slice U8) : Result Usize :=
  loop (fun iter => first_nonzero_loop.body xs (Slice.len xs) iter)
    { start := 0#usize, «end» := Slice.len xs }

/-- No invariant: the result is in bounds. -/
example (xs : Slice U8) : first_nonzero xs ⦃ r => r.val ≤ xs.length ⦄ := by
  unfold first_nonzero
  apply loop.spec_range_scan
  intro it hend
  unfold first_nonzero_loop.body
  apply core.iter.range.IteratorRange.next_Usize_bind_spec
  · intro _ _; simp
  · intro it1 hadv
    have := hadv.lt hend
    step*

/-- With an invariant: every entry before the result is zero. -/
example (xs : Slice U8) :
    first_nonzero xs ⦃ r => ∀ j < r.val, ∀ h : j < xs.length, xs.val[j] = 0#u8 ⦄ := by
  unfold first_nonzero
  apply loop.spec_range_scan_inv
    (fun i => ∀ j < i, ∀ h : j < xs.length, xs.val[j] = 0#u8)
  · simp
  · intro it hend hinv
    unfold first_nonzero_loop.body
    apply core.iter.range.IteratorRange.next_Usize_bind_spec
    · intro hlast _
      simp only [WP.spec_ok]
      grind
    · intro it1 hadv
      have := hadv.lt hend
      step*

end range_loop
