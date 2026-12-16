module
public import Aeneas.Std.Scalar.Core
public import Aeneas.Std.Scalar.Misc
public import Aeneas.Std.Scalar.Elab
public import Aeneas.Tactic.Solver.ScalarTac
public import Mathlib.Data.BitVec
public section

namespace Aeneas.Std

open Result Error Arith ScalarElab WP

/-!
# Subtraction: Definitions
-/

@[expose] def UScalar.sub {ty : UScalarTy} (x y : UScalar ty) : Result (UScalar ty) :=
  if x.val < y.val then fail .integerOverflow
  else ok ⟨ BitVec.ofNat _ (x.val - y.val) ⟩

@[expose] def IScalar.sub {ty : IScalarTy} (x y : IScalar ty) : Result (IScalar ty) :=
  IScalar.tryMk ty (x.val - y.val)

@[expose] def UScalar.try_sub {ty : UScalarTy} (x y : UScalar ty) : Option (UScalar ty) :=
  Option.ofResult (sub x y)

@[expose] def IScalar.try_sub {ty : IScalarTy} (x y : IScalar ty) : Option (IScalar ty) :=
  Option.ofResult (sub x y)

instance {ty} : HSub (UScalar ty) (UScalar ty) (Result (UScalar ty)) where
  hSub x y := UScalar.sub x y

instance {ty} : HSub (IScalar ty) (IScalar ty) (Result (IScalar ty)) where
  hSub x y := IScalar.sub x y


/-!
# Subtraction: Theorems
-/

theorem UScalar.sub_equiv {ty} (x y : UScalar ty) :
  match (x - y).match with
  | .ok z =>
    y.val ≤ x.val ∧
    x.val = z.val + y.val ∧
    z.bv = x.bv - y.bv
  | .vis (.fail _) _ => x.val < y.val
  | _ => ⊥ := by
  have : x - y = sub x y := by rfl
  simp [this, sub]
  dcases h : x.val < y.val <;> simp [h]
  simp_all
  simp only [UScalar.val]
  simp
  split_conjs
  . have: (x.val - y.val) % 2^ty.numBits = x.val - y.val := by
      have : 0 < 2^ty.numBits := by simp
      have := x.hBounds
      apply Nat.mod_eq_of_lt; omega
    simp [this]
    omega
  . zify; simp
    have : (x.val - y.val : Nat) = (x.val : Int) - y.val := by omega
    rw [this]; clear this
    ring_nf
    rw [Int.add_emod]
    have : ((2^ty.numBits - y.val) : Nat) % (2^ty.numBits : Int) =
           (- (y.val : Int)) % (2^ty.numBits : Int) := by
      have : (2^ty.numBits - y.val : Nat) = (2^ty.numBits : Int) - y.val := by
        have hBounds := y.hBounds
        zify at *; simp at *
        have : (2^ty.numBits : Nat) = (2^ty.numBits : Int) := by simp
        omega
      rw [this]
      -- TODO: Int.emod_sub_emod not in this version of mathlib
      have := Int.emod_add_emod (2^ty.numBits) (2^ty.numBits) (-y.val)
      ring_nf at this
      ring_nf
      rw [← this]
      simp
    rw [this]
    rw [← Int.add_emod]
    ring_nf

theorem IScalar.sub_equiv {ty} (x y : IScalar ty) :
  match (x - y).match with
  | .ok z =>
    IScalar.inBounds ty (x.val - y.val) ∧
    z.val = x.val - y.val ∧
    z.bv = x.bv - y.bv
  | .vis (.fail _) _ => ¬ (IScalar.inBounds ty (x.val - y.val))
  | _ => ⊥ := by
  have : x - y = sub x y := by rfl
  simp [this, sub]
  have h := tryMk_eq ty (↑x - ↑y)
  simp [inBounds] at h
  split at h <;> simp_all
  apply BitVec.eq_of_toInt_eq
  simp
  have := bmod_pow_numBits_eq_of_lt ty (x.val - y.val) (by omega) (by omega)
  simp [*]

/-!
Theorems with a specification which uses integers and bit-vectors
-/

/- Generic theorem - shouldn't be used much -/
theorem UScalar.sub_bv_spec {ty} {x y : UScalar ty}
  (h : y.val ≤ x.val) :
  x - y ⦃ z => z.val = x.val - y.val ∧ y.val ≤ x.val ∧ z.bv = x.bv - y.bv ⦄ := by
  have h := @sub_equiv ty x y
  split at h <;> simp_all
  omega

/- Generic theorem - shouldn't be used much -/
theorem IScalar.sub_bv_spec {ty} {x y : IScalar ty}
  (hmin : IScalar.min ty ≤ ↑x - ↑y)
  (hmax : ↑x - ↑y ≤ IScalar.max ty) :
  x - y ⦃ z => (↑z : Int) = ↑x - ↑y ∧ z.bv = x.bv - y.bv ⦄ := by
  have h := @sub_equiv ty x y
  split at h <;> simp_all [min, max]
  omega

uscalar theorem «%S».sub_bv_spec {x y : «%S»} (h : y.val ≤ x.val) :
  x - y ⦃ z => z.val = x.val - y.val ∧ y.val ≤ x.val ∧ z.bv = x.bv - y.bv ⦄ :=
  UScalar.sub_bv_spec h

iscalar theorem «%S».sub_bv_spec {x y : «%S»}
  (hmin : «%S».min ≤ ↑x - ↑y) (hmax : ↑x - ↑y ≤ «%S».max) :
  x - y ⦃ z => (↑z : Int) = ↑x - ↑y ∧ z.bv = x.bv - y.bv ⦄ :=
  IScalar.sub_bv_spec (by scalar_tac) (by scalar_tac)

/-!
Theorems with a specification which only uses integers
-/

/- Generic theorem - shouldn't be used much -/
@[step]
theorem UScalar.sub_spec {ty} {x y : UScalar ty}
  (h : y.val ≤ x.val) :
  x - y ⦃ z => z.val = x.val - y.val ∧ y.val ≤ x.val ⦄ := by
  have h := @sub_equiv ty x y
  split at h <;> simp_all
  omega

/- Generic theorem - shouldn't be used much -/
@[step]
theorem IScalar.sub_spec {ty} {x y : IScalar ty}
  (hmin : IScalar.min ty ≤ ↑x - ↑y)
  (hmax : ↑x - ↑y ≤ IScalar.max ty) :
  x - y ⦃ z => (↑z : Int) = ↑x - ↑y ⦄ := by
  have h := @sub_equiv ty x y
  split at h <;> simp_all [min, max]
  omega

uscalar @[step] theorem «%S».sub_spec {x y : «%S»} (h : y.val ≤ x.val) :
  x - y ⦃ z => z.val = x.val - y.val ∧ y.val ≤ x.val ⦄ :=
  UScalar.sub_spec h

iscalar @[step] theorem «%S».sub_spec {x y : «%S»}
  (hmin : «%S».min ≤ ↑x - ↑y) (hmax : ↑x - ↑y ≤ «%S».max) :
  x - y ⦃ z => (↑z : Int) = ↑x - ↑y ⦄ :=
  IScalar.sub_spec (by scalar_tac) (by scalar_tac)

/-- Exact result of checked unsigned subtraction within bounds. -/
theorem UScalar.sub_eq_ok {ty} (x y : UScalar ty) (h : y.val ≤ x.val) :
    x - y = ok (ofNatTrunc (x.val - y.val)) := by
  apply spec_eq_iff.mp
  apply spec_mono (sub_spec h)
  intro z hv
  rw [← hv.1, ofNatTrunc_val_self]

/-- A natural offset bounded by an unsigned index fits its type and can be subtracted. -/
theorem UScalar.sub_ofNatTrunc {ty} (x : UScalar ty) {j : Nat} (h : j ≤ x.val) :
    x - ofNatTrunc (ty := ty) j = ok (ofNatTrunc (x.val - j)) := by
  have hj := ofNatTrunc_val (h.trans_lt x.hBounds)
  rw [sub_eq_ok _ _ (by rwa [hj]), hj]

theorem UScalar.ofNatTrunc_sub {ty : UScalarTy} {i j : Nat}
    (h : j ≤ i) (hi : i < 2 ^ ty.numBits) :
    ofNatTrunc (ty := ty) i - ofNatTrunc (ty := ty) j = ok (ofNatTrunc (i - j)) := by
  have hx := ofNatTrunc_val hi
  rw [sub_ofNatTrunc _ (by rwa [hx]), hx]

uscalar theorem «%S».ofNatTrunc_sub_one {i : Nat} (h : i + 1 < 2 ^ UScalarTy.«%S».numBits) :
    UScalar.ofNatTrunc (ty := UScalarTy.«%S») (i + 1) - («%S».ofNat 1 (by decide)) = ok (UScalar.ofNatTrunc i) := by
  rw [← UScalar.ofNatTrunc_val_self («%S».ofNat 1 (by decide))]
  exact UScalar.ofNatTrunc_sub (ty := UScalarTy.«%S») (j := 1) (Nat.succ_pos _) h

/-- Both checked subtractions in `len - 1 - i` succeed for an in-bounds index. -/
theorem Usize.ofNatTrunc_rev {n : Nat} (hn : n < 2 ^ UScalarTy.Usize.numBits) (i : Fin n) :
    bind (UScalar.ofNatTrunc (ty := .Usize) n - Usize.ofNat 1 (by decide))
      (fun last => last - UScalar.ofNatTrunc (ty := .Usize) i.val) =
      ok (UScalar.ofNatTrunc i.rev.val) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [Usize.ofNatTrunc_sub_one hn, bind_ok, Fin.val_rev, Nat.succ_sub_succ_eq_sub]
    exact UScalar.ofNatTrunc_sub (ty := .Usize) (Nat.le_of_lt_succ i.isLt) (by omega)

/-- Compute an index in forward or reversed order without unsigned underflow. -/
theorem Usize.ofNatTrunc_rev_if {n : Nat} (hn : n < 2 ^ UScalarTy.Usize.numBits)
    (rev : Bool) (i : Fin n) :
    (if rev then
      bind (UScalar.ofNatTrunc (ty := .Usize) n - Usize.ofNat 1 (by decide))
        (fun last => last - UScalar.ofNatTrunc (ty := .Usize) i.val)
    else ok (UScalar.ofNatTrunc i.val)) =
      ok (UScalar.ofNatTrunc (if rev then i.rev else i).val) := by
  cases rev
  · rfl
  · exact Usize.ofNatTrunc_rev hn i

end Aeneas.Std
