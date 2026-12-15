/- Reading edition
Defines the labeled height of a tensor through a submultiplicative functional. Shows it is
monotone, multiplicative, power-compatible, subadditive and push-invariant, so its
logarithm gives a tensor valuation.
-/

module

public import P.Auxiliary.R.RationalRestrictionsForPoints
public import Q.Analytic.T.TripleEqualityTensorDistances

@[expose] public section

open Finset

namespace AuxiliaryTheory.RationalPoint2

set_option linter.unusedSectionVars false

variable {P V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [Fintype P] [DecidableEq P] [Inhabited P] {φ : TensorRestrictions.FiniteTensor ℚ P → ℝ}

def labeledHeight (φ : TensorRestrictions.FiniteTensor ℚ P → ℝ) (y : V → P) (T : (∀ v, X v) → ℚ) : ℝ :=
  φ (TensorRestrictions.ofFunction (push y T))

variable (h : TensorRestrictions.SubFamily φ) (y : V → P)
include h

theorem labeledHeight_zero : labeledHeight φ y (0 : (∀ v, X v) → ℚ) = 0 := h.zero _

theorem one_le_labeledHeight {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : 1 ≤ labeledHeight φ y T := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hT
  exact h.one_le_height _ (fun _ => t) ht

theorem labeledHeight_mono {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (H : RatRestricts S T) :
    labeledHeight φ y S ≤ labeledHeight φ y T :=
  h.upper_companion (H.push y)

theorem labeledHeight_tensor (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    labeledHeight φ y (tensor2 S T) = labeledHeight φ y S * labeledHeight φ y T := by
  rw [labeledHeight, labeledHeight, labeledHeight, ← h.mul']
  exact le_antisymm (h.sub2 (fun _ z => (fun v => (z v).1, fun v => (z v).2)) fun _ => rfl)
    (h.sub2 (fun _ w v => (w.1 v, w.2 v)) fun _ => rfl)

theorem labeledHeight_tensorPow (T : (∀ v, X v) → ℚ) (n : ℕ) : labeledHeight φ y (scale2 n T) = labeledHeight φ y T ^ n := by
  rw [labeledHeight, labeledHeight, ← h.pow]
  exact le_antisymm (h.sub2 (fun _ z i v => z v i) fun _ => rfl)
    (h.sub2 (fun _ w v i => w i v) fun _ => rfl)

theorem labeledHeight_sum_le {ι : Type} (s : Finset ι) (W : ι → (∀ v, X v) → ℚ) :
    labeledHeight φ y (∑ i ∈ s, W i) ≤ ∑ i ∈ s, labeledHeight φ y (W i) := by
  have : push y (∑ i ∈ s, W i) = ∑ i ∈ s, push y (W i) :=
    funext fun z => by simp [push, Finset.sum_apply]
  rw [labeledHeight, this]
  exact h.sum2 s _

omit y in
theorem labeledHeight_push {V' : Type} [Fintype V'] [DecidableEq V'] (f : V → V') (T : (∀ v, X v) → ℚ)
    (y : V' → P) : labeledHeight φ y (push f T) = labeledHeight φ (y ∘ f) T :=
  le_antisymm (h.sub2 (fun _ z v => z (f v) v) fun _ => rfl) (h.sub2 (fun _ w _ => w) fun _ => rfl)

theorem labeledHeight_add_le_max_mul [Nonempty V] {S T : (∀ v, X v) → ℚ} (hS : S ≠ 0) :
    labeledHeight φ y (S + T) ≤
      max (labeledHeight φ y S) (labeledHeight φ y T) *
        labeledHeight φ y (diagonalIndicator (A := Bool) (univ : Finset V)) := by
  set m := max (labeledHeight φ y S) (labeledHeight φ y T)
  set u := labeledHeight φ y (diagonalIndicator (A := Bool) (univ : Finset V))
  have hm : 1 ≤ m := (one_le_labeledHeight h y hS).trans (le_max_left _ _)
  have hu : 1 ≤ u := one_le_labeledHeight h y (diagonal_ne_zero _)
  refine TensorRestrictions.le_of_pow_le_poly_mul_pow (C := 1) 1 (mul_pos (by linarith) (by linarith)) fun n => ?_
  obtain ⟨W, hW, hres⟩ := exists_tensorPow_add_expansion S T n
  rw [← labeledHeight_tensorPow h y, hW]
  refine (labeledHeight_sum_le h y _ _).trans <| (sum_le_card_nsmul _ _ ((m * u) ^ n) fun k hk => ?_).trans
    (le_of_eq (by rw [card_range, nsmul_eq_mul]; push_cast; ring))
  refine (labeledHeight_mono h y (hres k)).trans ?_
  rw [labeledHeight_tensor h, labeledHeight_tensor h, labeledHeight_tensorPow h, labeledHeight_tensorPow h]
  have h1 : labeledHeight φ y (diagonalIndicator (A := powersetCard k (univ : Finset (Fin n))) univ) ≤ u ^ n :=
    (labeledHeight_mono h y (diagonal_le_of_card_le (B := Fin n → Bool) univ
      (by simp [Nat.choose_le_two_pow])).upper_companion).trans
      ((labeledHeight_mono h y (tensorPow_diagonal (A := Bool) univ n).2.upper_companion).trans (labeledHeight_tensorPow h y _ n).le)
  have hTNonneg : 0 ≤ labeledHeight φ y T := h.nonneg2 _
  have hS0 : 0 ≤ labeledHeight φ y S := h.nonneg2 _
  have h2 : labeledHeight φ y S ^ k * labeledHeight φ y T ^ (n - k) ≤ m ^ k * m ^ (n - k) :=
    mul_le_mul (pow_le_pow_left₀ hS0 (le_max_left _ _) k)
      (pow_le_pow_left₀ hTNonneg (le_max_right _ _) _) (pow_nonneg hTNonneg _)
      (pow_nonneg (zero_le_one.trans hm) _)
  refine (mul_le_mul h1 h2 (mul_nonneg (pow_nonneg hS0 _) (pow_nonneg hTNonneg _))
    (pow_nonneg (zero_le_one.trans hu) _)).trans (le_of_eq ?_)
  rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (mem_range.1 hk)), mul_pow, mul_comm]

theorem log_labeledHeight_eq_zero_of_constant (T : (∀ v, X v) → ℚ) (hy : ∀ u v, y u = y v) :
    Real.log (labeledHeight φ y T) = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    exacts [⟨default, fun u => hV.elim u⟩, ⟨y v, fun u => hy u v⟩]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [labeledHeight_zero h, Real.log_zero]
  have : push y T = fun z => T (z p) := funext fun z => by simp only [push, hp]
  refine (congrArg Real.log (le_antisymm ?_ (one_le_labeledHeight h y hT))).trans Real.log_one
  rw [labeledHeight, this]
  exact h.single_coordinate_le_one p T

omit y in
noncomputable def logTensorValuation : TensorValuation P where
  val x := Real.log (labeledHeight φ x.y x.T)
  zero y := by rw [labeledHeight_zero h, Real.log_zero]
  mono S T y H hS := Real.log_le_log (one_pos.trans_le (one_le_labeledHeight h y hS)) (labeledHeight_mono h y H)
  mul S T y hS hT := by
    rw [labeledHeight_tensor h, Real.log_mul (one_pos.trans_le (one_le_labeledHeight h y hS)).ne'
      (one_pos.trans_le (one_le_labeledHeight h y hT)).ne']
  push f T y _ := by rw [labeledHeight_push h]
  add := fun {V X} _ _ _ S T y hS hT hST => by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp only [log_labeledHeight_eq_zero_of_constant h y _ fun u => hV.elim u, max_self, add_zero, le_refl]
    have h1 := one_pos.trans_le (one_le_labeledHeight h y hS)
    have h2 := one_pos.trans_le (one_le_labeledHeight h y hT)
    have h3 :=
      one_pos.trans_le (one_le_labeledHeight h y (diagonal_ne_zero (A := Bool) (univ : Finset V)))
    refine (Real.log_le_log (one_pos.trans_le (one_le_labeledHeight h y hST))
      (labeledHeight_add_le_max_mul h y hS)).trans ?_
    rw [Real.log_mul (lt_max_of_lt_left h1).ne' h3.ne']
    gcongr
    rcases max_choice (labeledHeight φ y S) (labeledHeight φ y T) with H | H <;> rw [H]
    exacts [le_max_left .., le_max_right ..]
  preservesRelation2 T y hy := log_labeledHeight_eq_zero_of_constant h y T hy

end AuxiliaryTheory.RationalPoint2
