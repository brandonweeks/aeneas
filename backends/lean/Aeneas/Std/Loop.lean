module

public import Aeneas.Std.WP
public import Aeneas.Std.Slice
public import Aeneas.Std.Array.Array
public import Aeneas.Std.Scalar.Notations
public import Aeneas.Std.Scalar.Ops.Sub
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin

/-! Exact results for loops traversing arrays and accumulating values.
The state and output encodings let callers keep the mathematical accumulator separate
from its Rust representation. Each step must succeed, including checked arithmetic. -/

public section

namespace Aeneas.Std

open Result

variable {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)}

/-- Traverse a range backwards, stopping at `lo`. A step from `i + 1` to `i`
is required only when `lo ≤ i < hi`. -/
theorem loop.eq_of_steps_down (state : Nat → α) {lo hi : Nat} (hle : lo ≤ hi)
    {out : β} (done : body (state lo) = ok (.done out))
    (step : ∀ i, lo ≤ i → i < hi → body (state (i + 1)) = ok (.cont (state i))) :
    loop body (state hi) = ok out := by
  refine loop.eq_of_steps (fun i => state (hi - i)) (hi - lo) rfl ?_ ?_
  · simpa only [Nat.sub_sub_self hle] using done
  intro i hi'
  rw [show hi - i = hi - (i + 1) + 1 by omega]
  exact step _ (by omega) (by omega)

/-- A forward traversal of a finite family computes the left fold in index order.
The state may encode the accumulator differently from the final result. -/
theorem loop.eq_foldl {X : Type w} {A : Type x} {n : Nat} (xs : Fin n → X)
    (f : A → X → A) (a₀ : A) (state : Nat → A → α) (out : A → β)
    {start : α} (init : start = state 0 a₀)
    (done : ∀ a, body (state n a) = ok (.done (out a)))
    (step : ∀ i (hi : i < n) a, body (state i a) =
      ok (.cont (state (i + 1) (f a (xs ⟨i, hi⟩))))) :
    loop body start = ok (out ((List.ofFn xs).foldl f a₀)) := by
  let acc := fun i => ((List.ofFn xs).take i).foldl f a₀
  refine loop.eq_of_steps (fun i => state i (acc i)) n (by simpa [acc] using init) ?_ ?_
  · simpa [acc, List.take_of_length_le (show (List.ofFn xs).length ≤ n by simp)] using
      done ((List.ofFn xs).foldl f a₀)
  intro i hi
  rw [step i hi]
  simp only [acc, List.take_succ_eq_append_getElem (show i < (List.ofFn xs).length by simpa),
    List.getElem_ofFn, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The slice contains the encodings of the members of `s` exactly once each,
in any order. The witness enumerates the elements before encoding them. -/
@[expose] def Slice.Enumerates {X : Type w} {Y : Type x} [DecidableEq X]
    (v : Slice Y) (encode : X → Y) (s : Finset X) : Prop :=
  ∃ e : Fin s.card → X, v.val = List.ofFn (encode ∘ e) ∧ Finset.univ.image e = s

section
variable {X : Type w} {Y : Type x} [DecidableEq X]
    {v : Slice Y} {encode : X → Y} {s : Finset X}

theorem Slice.Enumerates.len_val (h : v.Enumerates encode s) : v.len.val = s.card := by
  obtain ⟨_, hv, _⟩ := h
  rw [Slice.len_val]
  change v.val.length = _
  simp [hv]

theorem Slice.Enumerates.len (h : v.Enumerates encode s) :
    v.len = UScalar.ofNatTrunc s.card := by
  rw [← h.len_val, UScalar.ofNatTrunc_val_self]

/-- An enumeration can equivalently be specified on a natural range.
Nonemptiness is only needed to extend the enumeration past the end. -/
theorem Slice.enumerates_iff_image_range [Nonempty X] :
    v.Enumerates encode s ↔ ∃ e : Nat → X,
      v.val = List.ofFn (fun j : Fin s.card => encode (e j.val)) ∧
      (Finset.range s.card).image e = s := by
  simp only [← Finset.image_fin_univ, Finset.image_image]
  constructor
  · rintro ⟨e, hv, he⟩
    let g := fun j => if h : j < s.card then e ⟨j, h⟩ else Classical.arbitrary X
    refine ⟨g, ?_, ?_⟩
    · simpa [g, Function.comp_def] using hv
    · simpa [g, Function.comp_def] using he
  · rintro ⟨e, hv, he⟩
    exact ⟨fun i => e i.val, hv, he⟩

/-- Traverse a slice enumerating a finite set. The invariant can depend on the
set of elements seen so far. Each step gets a duplicate-free prefix, a successful
read and a checked increment. The slice length bounds the counter. -/
theorem loop.eq_fold_finset (hv : v.Enumerates encode s)
    (state : Finset X → Usize → α) {start : α} {out : β}
    (init : start = state ∅ 0#usize)
    (done : body (state s v.len) = ok (.done out))
    (step : ∀ (e : Nat → X) (i : Nat), Set.InjOn e ↑(Finset.range (i + 1)) →
      UScalar.ofNatTrunc i < v.len →
      v.index_usize (UScalar.ofNatTrunc i) = ok (encode (e i)) →
      UScalar.ofNatTrunc (ty := .Usize) i + 1#usize = ok (UScalar.ofNatTrunc (i + 1)) →
      body (state ((Finset.range i).image e) (UScalar.ofNatTrunc i)) =
        ok (.cont (state ((Finset.range (i + 1)).image e) (UScalar.ofNatTrunc (i + 1))))) :
    loop body start = ok out := by
  rcases isEmpty_or_nonempty X with empty | inhabited
  · refine loop.eq_of_steps (fun _ => state s v.len) 0 ?_ done (by simp)
    simpa [hv.len, Finset.eq_empty_of_isEmpty s, Usize.ofNatTrunc_zero] using init
  obtain ⟨e, he, hs⟩ := Slice.enumerates_iff_image_range.mp hv
  have len := hv.len_val
  have inj : Set.InjOn e ↑(Finset.range s.card) :=
    Finset.card_image_iff.mp (by rw [hs, Finset.card_range])
  refine loop.eq_of_steps (fun i => state ((Finset.range i).image e) (UScalar.ofNatTrunc i))
    s.card ?_ ?_ ?_
  · simpa [Usize.ofNatTrunc_zero] using init
  · rw [hs, ← len, UScalar.ofNatTrunc_val_self]
    exact done
  intro i hi
  have lt := hi.trans_eq len.symm
  have bound := v.len.hBounds
  refine step e i (inj.mono (Finset.range_mono hi)) ?_ (Slice.index_usize_ofFn he hi)
    (Usize.ofNatTrunc_add_one (lt_of_le_of_lt lt bound))
  rw [UScalar.lt_equiv, UScalar.ofNatTrunc_val (lt.trans bound)]
  exact lt

end

/-- Reverse an index read from a slice. The read can occur between the two
subtractions, as in `n - 1 - indices[i]`. -/
theorem Slice.index_usize_rev {n : Nat} (hn : n < 2 ^ UScalarTy.Usize.numBits)
    {v : Slice Usize} {i : Usize} {j : Fin n}
    (read : v.index_usize i = ok (UScalar.ofNatTrunc j.val)) (k : Usize → Result β) :
    bind (UScalar.ofNatTrunc (ty := .Usize) n - 1#usize) (fun last =>
      bind (v.index_usize i) (fun x => bind (last - x) k)) =
      k (UScalar.ofNatTrunc j.rev.val) := by
  simp only [read, bind_ok]
  rw [← Std.bind_assoc, Usize.ofNatTrunc_rev hn j, bind_ok]

/-- A checked scan of a constant prefix. The body may stop early on other inputs.
For each visited index the guard succeeds, the read returns the known value, and
the counter can advance without overflowing. Nothing is required of the suffix. -/
theorem loop.eq_scan_prefix_ofFn {X : Type w} {n : Usize} (f : Fin n.val → X) {k : Nat}
    (hk : k ≤ n.val) (x : X) (hpref : ∀ i : Fin n.val, i.val < k → f i = x)
    {body : Usize → Result (ControlFlow Usize β)} {out : β}
    (done : body (UScalar.ofNatTrunc k) = ok (.done out))
    (step : ∀ i : Usize, i < UScalar.ofNatTrunc k →
      (Array.ofFn n f).index_usize i = ok x →
      ∀ j, i + 1#usize = ok j → body i = ok (.cont j)) :
    loop body 0#usize = ok out := by
  refine loop.eq_of_steps UScalar.ofNatTrunc k Usize.ofNatTrunc_zero.symm done ?_
  intro i hi
  have h := hk.trans_lt n.hBounds
  apply step _ ((UScalar.ofNatTrunc_lt (hi.trans h) h).mpr hi)
  · rw [Array.index_ofFn _ (hi.trans_le hk), hpref _ hi]
  · exact Usize.ofNatTrunc_add_one (lt_of_le_of_lt hi h)

/-- Scan a constant prefix of an array tabulated on natural indices. -/
theorem loop.eq_scan_prefix {X : Type w} {n : Usize} (f : Nat → X) {k : Nat}
    (hk : k ≤ n.val) (x : X) (hpref : ∀ i < k, f i = x)
    {body : Usize → Result (ControlFlow Usize β)} {out : β}
    (done : body (UScalar.ofNatTrunc k) = ok (.done out))
    (step : ∀ i : Usize, i < UScalar.ofNatTrunc k →
      (Array.tabulate n f).index_usize i = ok x →
      ∀ j, i + 1#usize = ok j → body i = ok (.cont j)) :
    loop body 0#usize = ok out :=
  loop.eq_scan_prefix_ofFn (n := n) (fun i => f i.val) hk x (fun i => hpref i.val) done step

/-- A left-to-right array pass, including passes that skip unchanged entries.
The step can read the original entry, write its replacement or keep an equal
entry. The array length guarantees that the checked counter increment succeeds. -/
theorem loop.eq_tabulate {X : Type w} (n : Usize) (src dst : Nat → X)
    (state : Array X n → Usize → α) {out : β}
    (done : body (state (Array.tabulate n dst) n) = ok (.done out))
    (step : ∀ i < n.val, ∀ a b : Array X n,
      a.index_usize (UScalar.ofNatTrunc i) = ok (src i) →
      a.update (UScalar.ofNatTrunc i) (dst i) = ok b →
      (src i = dst i → a = b) →
      UScalar.ofNatTrunc (ty := .Usize) i + 1#usize = ok (UScalar.ofNatTrunc (i + 1)) →
      body (state a (UScalar.ofNatTrunc i)) =
        ok (.cont (state b (UScalar.ofNatTrunc (i + 1))))) :
    loop body (state (Array.tabulate n src) 0#usize) = ok out := by
  refine loop.eq_of_steps
    (fun i => state (Array.tabulatePrefix n src dst i) (UScalar.ofNatTrunc i)) n.val
    (by simp [Usize.ofNatTrunc_zero]) ?_ ?_
  · simpa only [Array.tabulatePrefix_length, UScalar.ofNatTrunc_val_self] using done
  intro i hi
  exact step i hi _ _ (Array.index_tabulatePrefix src dst hi)
    (Array.update_tabulatePrefix src dst hi) (Array.tabulatePrefix_skip src dst)
    (Usize.ofNatTrunc_add_one (lt_of_le_of_lt hi n.hBounds))

/-- A left-to-right array pass specified by finite families. The step receives a
valid index, the Rust loop guard, and successful reads, writes and increments. -/
theorem loop.eq_ofFn {X : Type w} (n : Usize) (src dst : Fin n.val → X)
    (state : Array X n → Usize → α) {out : β}
    (done : body (state (Array.ofFn n dst) n) = ok (.done out))
    (step : ∀ i : Fin n.val, ∀ a b : Array X n,
      UScalar.ofNatTrunc i.val < n →
      a.index_usize (UScalar.ofNatTrunc i.val) = ok (src i) →
      a.update (UScalar.ofNatTrunc i.val) (dst i) = ok b →
      (src i = dst i → a = b) →
      UScalar.ofNatTrunc (ty := .Usize) i.val + 1#usize = ok (UScalar.ofNatTrunc (i.val + 1)) →
      body (state a (UScalar.ofNatTrunc i.val)) =
        ok (.cont (state b (UScalar.ofNatTrunc (i.val + 1))))) :
    loop body (state (Array.ofFn n src) 0#usize) = ok out := by
  by_cases hn : n.val = 0
  · have h : src = dst := funext fun i => False.elim (by have := i.isLt; omega)
    refine loop.eq_of_steps (fun _ => state (Array.ofFn n dst) n) 0 ?_ done (by simp)
    rw [h, show 0#usize = n from UScalar.eq_of_val_eq hn.symm]
  let : NeZero n.val := ⟨hn⟩
  have extend (f : Fin n.val → X) :
      Array.ofFn n f = Array.tabulate n (fun i => f (Fin.ofNat n.val i)) :=
    Array.ofFn_eq_tabulate _ fun i => congrArg f (Fin.ofNat_val_eq_self i)
  rw [extend] at done ⊢
  refine loop.eq_tabulate n _ _ state done ?_
  intro i hi
  have lt : UScalar.ofNatTrunc i < n := by
    rw [UScalar.lt_equiv, UScalar.ofNatTrunc_val (hi.trans n.hBounds)]
    exact hi
  rw [show Fin.ofNat n.val i = ⟨i, hi⟩ from Fin.ext (Nat.mod_eq_of_lt hi)]
  exact fun a b => step ⟨i, hi⟩ a b lt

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

/-- Count the true entries of a Boolean array representing a finite set.
The bound on the index also bounds the running count, so neither increment overflows. -/
theorem loop.eq_count_flags (n : Usize) (s : Finset (Fin n.val))
    (state : Usize → Usize → α) (out : Usize → β)
    (done : ∀ c, body (state n c) = ok (.done (out c)))
    (step : ∀ i c : Usize, i < n → ∀ (b : Bool) (c' i' : Usize),
      (Array.ofFn n (fun j => decide (j ∈ s))).index_usize i = ok b →
      (if b then c + 1#usize else ok c) = ok c' →
      i + 1#usize = ok i' → body (state i c) = ok (.cont (state i' c'))) :
    loop body (state 0#usize 0#usize) = ok (out (UScalar.ofNatTrunc s.card)) := by
  let t := s.map Fin.valEmbedding
  have sub : t ⊆ Finset.range n.val := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_range.mpr j.isLt
  have card : ((Finset.range n.val).filter (· ∈ t)).card = s.card := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub, Finset.card_map]
  rw [← card, ← Usize.ofNatTrunc_zero]
  refine loop.eq_count n.val (· ∈ t)
    (fun i c => state (UScalar.ofNatTrunc i) (UScalar.ofNatTrunc c))
    (fun c => out (UScalar.ofNatTrunc c)) ?_ ?_
  · intro c _
    rw [UScalar.ofNatTrunc_val_self]
    exact done _
  intro i hi c hc
  have lt : UScalar.ofNatTrunc i < n := by
    rw [UScalar.lt_equiv, UScalar.ofNatTrunc_val (hi.trans n.hBounds)]
    exact hi
  refine step _ _ lt _ _ _ (Array.index_ofFn _ hi) ?_
    (Usize.ofNatTrunc_add_one (lt_of_le_of_lt hi n.hBounds))
  have mem : i ∈ t ↔ (⟨i, hi⟩ : Fin n.val) ∈ s :=
    Finset.mem_map' Fin.valEmbedding (a := ⟨i, hi⟩) (s := s)
  by_cases h : i ∈ t
  · rw [ite_eq_left h, ite_eq_left (decide_eq_true (mem.mp h))]
    exact Usize.ofNatTrunc_add_one (lt_of_le_of_lt (hc.trans_lt hi) n.hBounds)
  · simp [h, mt mem.mpr h]

/-- Evaluate a countdown with a changing accumulator. Each step must return a
smaller counter and preserve the predicted final result. The prediction may
depend on both the accumulator and the number of remaining steps. -/
theorem loop.eq_countdown {A : Type w} (n : Nat) (state : Nat → A → α)
    (result : Nat → A → β) (a : A)
    (done : ∀ v, body (state 0 v) = ok (.done (result 0 v)))
    (step : ∀ i < n, ∀ v, ∃ w, body (state (i + 1) v) = ok (.cont (state i w)) ∧
      result i w = result (i + 1) v) :
    loop body (state n a) = ok (result n a) := by
  induction n generalizing a with
  | zero => rw [loop.eq_1, done, bind_ok]
  | succ n ih =>
    obtain ⟨w, h, hw⟩ := step n (Nat.lt_succ_self _) a
    rw [loop.eq_1, h, bind_ok]
    exact (ih w (fun i hi => step i (Nat.lt_succ_of_lt hi))).trans (congrArg ok hw)

/-- A descending loop with Horner updates evaluates the power sum. The accumulator
is multiplied on the right, so coefficients need not commute with the argument. -/
theorem loop.eq_horner {R : Type w} [Semiring R] (n : Nat) (f : Nat → R) (x : R)
    (state : Nat → R → α) (out : R → β)
    (done : ∀ a, body (state 0 a) = ok (.done (out a)))
    (step : ∀ i < n, ∀ a, body (state (i + 1) a) = ok (.cont (state i (a * x + f i)))) :
    loop body (state n 0) = ok (out (∑ i ∈ Finset.range n, f i * x ^ i)) := by
  let result := fun m a => out (a * x ^ m + ∑ j ∈ Finset.range m, f j * x ^ j)
  suffices loop body (state n 0) = ok (result n 0) by simpa [result] using this
  refine loop.eq_countdown n state result 0 ?_ ?_
  · intro a
    simpa [result] using done a
  intro i hi a
  refine ⟨_, step i hi a, ?_⟩
  unfold result
  rw [add_mul, mul_assoc, ← pow_succ', add_assoc, add_comm (f i * x ^ i), Finset.sum_range_succ]

/-- Horner evaluation of a finite family with a checked Rust countdown.
The step sees a valid coefficient index and the successful counter decrement.
No coefficient is needed when the length is zero. -/
theorem loop.eq_horner_ofFn {R : Type w} [Semiring R] {n : Nat}
    (hn : n < 2 ^ UScalarTy.Usize.numBits) (f : Fin n → R) (x : R)
    (state : Usize → R → α) (out : R → β)
    (done : ∀ a, body (state 0#usize a) = ok (.done (out a)))
    (step : ∀ (i : Fin n) a,
      UScalar.ofNatTrunc (i.val + 1) > 0#usize →
      UScalar.ofNatTrunc (ty := .Usize) (i.val + 1) - 1#usize = ok (UScalar.ofNatTrunc i.val) →
      body (state (UScalar.ofNatTrunc (i.val + 1)) a) =
        ok (.cont (state (UScalar.ofNatTrunc i.val) (a * x + f i)))) :
    loop body (state (UScalar.ofNatTrunc n) 0) = ok (out (∑ i, f i * x ^ i.val)) := by
  let g := fun j => if h : j < n then f ⟨j, h⟩ else 0
  have sum : ∑ i ∈ Finset.range n, g i * x ^ i = ∑ i, f i * x ^ i.val := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [g]
  rw [← sum]
  refine loop.eq_horner n g x (fun j => state (UScalar.ofNatTrunc j)) out ?_ ?_
  · rwa [Usize.ofNatTrunc_zero]
  intro j hj a
  have bound := lt_of_le_of_lt hj hn
  simp only [g, dite_eq_left hj]
  exact step ⟨j, hj⟩ a (Usize.ofNatTrunc_succ_pos bound) (Usize.ofNatTrunc_sub_one bound)

end Aeneas.Std
