module

public import Aeneas.Std.WP
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact results for loops accumulating a sum, a count, or a polynomial evaluation.
The state and output encodings let callers keep the mathematical accumulator separate
from its Rust representation. Each step must succeed, including checked arithmetic. -/

public section

namespace Aeneas.Std

open Result

variable {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)}

/-- A loop that adds one term per iteration computes the sum over its index range. -/
theorem loop.eq_sum {R : Type w} [AddCommMonoid R] (n : Nat) (f : Nat → R)
    (state : Nat → R → α) (out : R → β)
    (done : ∀ a, body (state n a) = ok (.done (out a)))
    (step : ∀ i < n, ∀ a, body (state i a) = ok (.cont (state (i + 1) (a + f i)))) :
    loop body (state 0 0) = ok (out (∑ i ∈ Finset.range n, f i)) := by
  refine loop.eq_of_steps (fun i => state i (∑ j ∈ Finset.range i, f j)) n (by simp) (done _) ?_
  intro i hi
  rw [step i hi, Finset.sum_range_succ]

/-- Count matching indices. The bound on the current count is available when proving
that an increment fits the counter type. -/
theorem loop.eq_count (n : Nat) (p : Nat → Prop) [DecidablePred p]
    (state : Nat → Nat → α) (out : Nat → β)
    (done : ∀ c ≤ n, body (state n c) = ok (.done (out c)))
    (step : ∀ i < n, ∀ c ≤ i,
      body (state i c) = ok (.cont (state (i + 1) (c + if p i then 1 else 0)))) :
    loop body (state 0 0) = ok (out ((Finset.range n).filter p).card) := by
  let count := fun i => ((Finset.range i).filter p).card
  have bound (i) : count i ≤ i :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_range i)
  refine loop.eq_of_steps (fun i => state i (count i)) n (by simp [count]) (done _ (bound n)) ?_
  intro i hi
  rw [step i hi _ (bound i)]
  unfold count
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : p i <;> simp [h]

/-- A descending loop with Horner updates evaluates the power sum. The accumulator
is multiplied on the right, so coefficients need not commute with the argument. -/
theorem loop.eq_horner {R : Type w} [Semiring R] (n : Nat) (f : Nat → R) (x : R)
    (state : Nat → R → α) (out : R → β)
    (done : ∀ a, body (state 0 a) = ok (.done (out a)))
    (step : ∀ i < n, ∀ a, body (state (i + 1) a) = ok (.cont (state i (a * x + f i)))) :
    loop body (state n 0) = ok (out (∑ i ∈ Finset.range n, f i * x ^ i)) := by
  suffices ∀ m ≤ n, ∀ a, loop body (state m a) =
      ok (out (a * x ^ m + ∑ j ∈ Finset.range m, f j * x ^ j)) by
    simpa only [zero_mul, zero_add] using this n le_rfl 0
  intro m hm a
  induction m generalizing a with
  | zero => rw [loop.eq_1, done, bind_ok]; simp
  | succ m ih =>
    rw [loop.eq_1, step m hm, bind_ok]
    dsimp only
    rw [ih (by omega), add_mul, mul_assoc, ← pow_succ',
      add_assoc, add_comm (f m * x ^ m), Finset.sum_range_succ]

end Aeneas.Std
