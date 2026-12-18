/- Reading edition
Defines equalFiberWeights, branchCounts, and split-gadget hasCountedExpansion on
LaurentPoly, proving closure under reindexing, padding, products, and weighted sums.
-/

module

public import P.Auxiliary.T.TruncatedProductsAndSeparationRank

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section

section
variable {S A B J C C' : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype J]

def equalFiberWeights (c : S → C) (v : S → LaurentPoly) (n : A → C) (v' : A → LaurentPoly) : Prop :=
  ∀ k, ∑ s, indicator2 (c s = k) * v s = ∑ a, indicator2 (n a = k) * v' a

namespace equalFiberWeights
variable {c : S → C} {v : S → LaurentPoly} {n : A → C} {v' : A → LaurentPoly}

private lemma sum_mul_eq_sum_fibers (G : C → LaurentPoly) {T : Finset C} (hT : ∀ s, c s ∈ T) :
    ∑ s, G (c s) * v s = ∑ k ∈ T, G k * ∑ s, indicator2 (c s = k) * v s := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s) fun k _ hk => by rw [bool_indicator_of_false hk.symm, zero_mul, mul_zero], bool_indicator_of_true rfl,
    one_mul]

lemma sum_mul_eq (h : equalFiberWeights c v n v') (G : C → LaurentPoly) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [sum_mul_eq_sum_fibers G (T := univ.image c ∪ univ.image n) (by simp),
    sum_mul_eq_sum_fibers G (T := univ.image c ∪ univ.image n) (by simp)]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma pi_product {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → LaurentPoly} {n : J → A → C}
    {v' : J → A → LaurentPoly} (h : ∀ j, equalFiberWeights (c j) (v j) (n j) (v' j)) :
    equalFiberWeights (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  simp only [funext_iff, ← prod_boolIndicator, ← prod_mul_distrib]
  rw [sum_prod_pi fun j s => indicator2 (c j s = k j) * v j s, sum_prod_pi fun j a => indicator2 (n j a = k j) * v' j a]
  exact prod_congr rfl fun j _ => h j (k j)
end equalFiberWeights
end

def branchCounts {U : Type} [Fintype U] (st : U → TriState) (c : Bool) : ℕ := #{v | st v = some c}

def hasCountedExpansion (D i : ℕ) (p : GadgetParams) (U : Type) [Fintype U] (m : ℕ) {A : Type} [Fintype A] (w : LaurentPoly) (w' : A → LaurentPoly)
    (n : A → Bool → ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Y → LaurentPoly) (I : Y → U → Prop) (g : Y → U → TriState → LaurentPoly),
    (∀ y, VarsInRange 0 i (L y)) ∧ ∑ y, weightedCoeffNorm D (L y) ≤ 2 ^ m ∧ (∀ y v, IsSplitGadget D i p (I y v) (g y v)) ∧
    w = ∑ y, L y * ∏ v, indicator2 (I y v) ∧
    ∀ G : (Bool → ℕ) → LaurentPoly, ∑ y, L y * ∑ st : U → TriState, G (branchCounts st) * ∏ v, g y v (st v) = ∑ a, G (n a) * w' a

section
variable {U U' J Y : Type} [Fintype U] [Fintype U'] [Fintype J] [Fintype Y]
lemma branch_counts_reindex (e : U' ≃ U) (st : U → TriState) : branchCounts (fun v => st (e v)) = branchCounts st := by
  funext c
  simp only [branchCounts, card_filter]
  exact e.sum_comp fun v => if st v = some c then 1 else 0
lemma branch_counts_pad_none (st : U → TriState) : branchCounts (Sum.elim st fun _ : U' => none) = branchCounts st := by
  funext c
  simp only [branchCounts, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false,
    sum_const_zero, add_zero]
  rfl
lemma branch_counts_prod_type (st : J × U → TriState) : branchCounts st = ∑ j, branchCounts fun v => st (j, v) := by
  funext c
  simp only [branchCounts, card_filter, Fintype.sum_prod_type, Finset.sum_apply]

lemma weighted_branch_sum_eq_sum_pairs (L : Y → LaurentPoly) (g : Y → U → TriState → LaurentPoly) (G : (Bool → ℕ) → LaurentPoly) :
    ∑ y, L y * ∑ st : U → TriState, G (branchCounts st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → TriState), G (branchCounts t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  simp only [Fintype.sum_prod_type, mul_sum, mul_left_comm]
end

namespace hasCountedExpansion
variable {D i u m m' : ℕ} {p : GadgetParams} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : LaurentPoly} {w' : A → LaurentPoly} {n : A → Bool → ℕ}

lemma rename (h : hasCountedExpansion D i p U m w w' n) (e : U' ≃ U) : hasCountedExpansion D i p U' m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y v => I y (e v), fun y v => g y (e v), hL, hn, fun y v => hg y (e v), ?_, fun G => ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => indicator2 (I y v)]
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ (Fintype.sum_equiv (e.arrowCongr (.refl _)) _ _ fun st => ?_)
    rw [← branch_counts_reindex e, ← e.prod_comp]
    simp

lemma pad (h : hasCountedExpansion D i p U m w w' n) (U' : Type) [Fintype U'] : hasCountedExpansion D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y => Sum.elim (I y) fun _ => True, fun y => Sum.elim (g y) fun _ s => indicator2 (s = none), hL, hn,
    ?_, ?_, fun G => ?_⟩
  · rintro y (v | v)
    exacts [hg y v, IsSplitGadget.trivial_extension p]
  · simpa [Fintype.prod_sum_type] using hw
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ ?_
    rw [sum_sum_type_fun]
    refine sum_congr rfl fun st _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_boolIndicator, ← funext_iff, ← mul_assoc,
      mul_comm _ (indicator2 _)]
    simp only [mul_assoc]
    rw [sum_indicator_eq_mul_right (fun _ => none) fun st' : U' → TriState => G (branchCounts (Sum.elim st st')) * ∏ v, g y v (st v),
      branch_counts_pad_none]

lemma fin (h : hasCountedExpansion D i p U m w w' n) (hu : card U ≤ u) : hasCountedExpansion D i p (Fin u) m w w' n :=
  (h.pad (Fin (u - card U))).rename (Fintype.equivOfCardEq (by simp; omega))

lemma indexed_product {w : J → LaurentPoly} {w' : J → A → LaurentPoly} {n : J → A → Bool → ℕ} (h : ∀ j, hasCountedExpansion D i p U m (w j) (w' j) (n j)) :
    hasCountedExpansion D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => VarsInRange.finset_prod fun j _ => hL j _, ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : ∀ j, Y j, ∏ j, weightedCoeffNorm D (L j (y j)) := sum_le_sum fun y _ => norm_prod_le _ _
      _ = ∏ j, ∑ y, weightedCoeffNorm D (L j y) := sum_prod_pi fun j y => weightedCoeffNorm D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => normOf_nonneg _ _) fun j _ => hn j
      _ = _ := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · simp only [hw, ← sum_prod_pi, prod_mul_distrib, Fintype.prod_prod_type]
  · have hFactor j : equalFiberWeights (fun t : Y j × (U → TriState) => branchCounts t.2) (fun t => L j t.1 * ∏ v, g j t.1 v (t.2 v))
        (n j) (w' j) :=
      fun k => (weighted_branch_sum_eq_sum_pairs (L j) (g j) fun c => indicator2 (c = k)).symm.trans (hG j fun c => indicator2 (c = k))
    rw [← (equalFiberWeights.pi_product hFactor).sum_mul_eq fun k => G (∑ j, k j), weighted_branch_sum_eq_sum_pairs]
    refine Fintype.sum_equiv ⟨fun t j => (t.1 j, fun v => t.2 (j, v)),
      fun t => (fun j => (t j).1, fun v => (t v.1).2 v.2), fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
    simp only [Equiv.coe_fn_mk, branch_counts_prod_type t.2, Fintype.prod_prod_type, prod_mul_distrib]

lemma weighted_sum2 {w : B → LaurentPoly} {w' : B → A → LaurentPoly} {n : B → A → Bool → ℕ} (h : ∀ b, hasCountedExpansion D i p U m (w b) (w' b) (n b))
    (M : B → LaurentPoly) (he : ∀ b, VarsInRange 0 i (M b)) (hM : ∑ b, weightedCoeffNorm D (M b) ≤ 2 ^ m') :
    hasCountedExpansion D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨Σ b, Y b, inferInstance, fun y => M y.1 * L y.1 y.2, fun y => I y.1 y.2, fun y => g y.1 y.2,
    fun y => (he _).mul (hL _ _), ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : Σ b, Y b, weightedCoeffNorm D (M y.1) * weightedCoeffNorm D (L y.1 y.2) := sum_le_sum fun y _ => norm_mul_le2
      _ = ∑ b, weightedCoeffNorm D (M b) * ∑ y, weightedCoeffNorm D (L b y) := by simp only [Fintype.sum_sigma, mul_sum]
      _ ≤ ∑ b, weightedCoeffNorm D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hn b) (normOf_nonneg _ _)
      _ ≤ _ := by
          rw [← sum_mul, pow_add]
          exact mul_le_mul_of_nonneg_right hM (by positivity)
  · simp only [hw, Fintype.sum_sigma, mul_sum, mul_assoc]
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, mul_assoc, mul_left_comm _ (M _), ← mul_sum, hG]
end hasCountedExpansion

end
end AuxiliaryTheory.SignedSumProduct
