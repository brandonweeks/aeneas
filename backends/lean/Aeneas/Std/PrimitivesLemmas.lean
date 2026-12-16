module
public import Aeneas.Std.Primitives
public meta import Aeneas.Tactic.Step.Init
public meta import Aeneas.Tactic.Conv.Bvify.Init
public section

namespace Aeneas.Std

open Result WP

@[step]
theorem massert_spec (b : Prop) [Decidable b] (h : b) :
  massert b ⦃ _ => b ⦄ := by
  simp [massert, *]

@[simp, step_pre_simps, bvify]
theorem massert_ok (b : Prop) [Decidable b] : massert b = ok () ↔ b := by
  grind [massert, fail_not_ok]

@[simp, step_pre_simps, bvify]
theorem spec_massert (b : Prop) [Decidable b] : Std.WP.spec (massert b) P ↔ (b ∧ P ()) := by
  simp [massert]
  split <;> simp <;> grind

@[simp, global_simps] theorem massert_True : massert True = ok () := by simp [massert]
@[simp, global_simps] theorem massert_False : massert False = fail .assertionFailure := by simp [massert]

/-- Converting a result to an option preserves exactly its successful values. -/
theorem Option.ofResult_eq_some_iff {α : Type u} {r : Result α} {x : α} :
    Option.ofResult r = some x ↔ r = ok x := by
  cases r <;> simp [Option.ofResult]

/-- A successful Boolean check on a result supplies both the returned value and
the fact that it passed the check. -/
theorem Option.any_ofResult_eq_true {α : Type u} {r : Result α} {p : α → Bool} :
    (Option.ofResult r).any p = true ↔ ∃ x, r = ok x ∧ p x = true := by
  rw [Option.any_eq_true]
  simp only [Option.ofResult_eq_some_iff]

end Aeneas.Std
