/- Reading edition
Defines equality of weighted fibre counts and counted expansions through tri-state branch
counts, then shows stability under renaming, padding, product types, finite products and
bounded linear combinations of expansions.
-/

module
public import P.Auxiliary.L.LowRankTensorDecompositions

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
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s)]
  · rw [bool_indicator_of_true rfl, one_mul]
  · intro k _ hk
    rw [bool_indicator_of_false (Ne.symm hk), zero_mul, mul_zero]

lemma sum_mul_eq (h : equalFiberWeights c v n v') (G : C → LaurentPoly) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [sum_mul_eq_sum_fibers G (T := univ.image c ∪ univ.image n) fun s => mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
    sum_mul_eq_sum_fibers (c := n) (v := v') G fun a => mem_union_right _ (mem_image_of_mem _ (mem_univ _))]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma pi_product {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → LaurentPoly} {n : J → A → C}
    {v' : J → A → LaurentPoly} (h : ∀ j, equalFiberWeights (c j) (v j) (n j) (v' j)) :
    equalFiberWeights (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  have e1 : ∀ s : ∀ j, S j, (indicator2 ((fun j => c j (s j)) = k) : LaurentPoly) * ∏ j, v j (s j) =
      ∏ j, indicator2 (c j (s j) = k j) * v j (s j) := fun s => by
    rw [prod_mul_distrib, prod_boolIndicator, bool_indicator_congr funext_iff]
  have e2 : ∀ a : J → A, (indicator2 ((fun j => n j (a j)) = k) : LaurentPoly) * ∏ j, v' j (a j) =
      ∏ j, indicator2 (n j (a j) = k j) * v' j (a j) := fun a => by
    rw [prod_mul_distrib, prod_boolIndicator, bool_indicator_congr funext_iff]
  rw [sum_congr rfl fun s _ => e1 s, sum_congr rfl fun a _ => e2 a,
    sum_prod_pi (fun j x => (indicator2 (c j x = k j) : LaurentPoly) * v j x),
    sum_prod_pi (X := fun _ => A) (fun j x => (indicator2 (n j x = k j) : LaurentPoly) * v' j x)]
  exact prod_congr rfl fun j _ => h j (k j)
end equalFiberWeights
end

def branchCounts {U : Type} [Fintype U] (st : U → TriState) (c : Bool) : ℕ := #{v | st v = some c}

def hasCountedExpansion (D i : ℕ) (p : GadgetParams) (U : Type) [Fintype U] (m : ℕ) {A : Type} [Fintype A] (w : LaurentPoly) (w' : A → LaurentPoly)
    (n : A → Bool → ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Y → LaurentPoly) (I : Y → U → Prop) (g : Y → U → TriState → LaurentPoly),
    (∀ y, VarsInRange 0 i (L y)) ∧ ∑ y, norm2 D (L y) ≤ 2 ^ m ∧ (∀ y v, IsSplitGadget D i p (I y v) (g y v)) ∧
    w = ∑ y, L y * ∏ v, indicator2 (I y v) ∧
    ∀ G : (Bool → ℕ) → LaurentPoly, ∑ y, L y * ∑ st : U → TriState, G (branchCounts st) * ∏ v, g y v (st v) = ∑ a, G (n a) * w' a

section
variable {U U' J Y : Type} [Fintype U] [Fintype U'] [Fintype J] [Fintype Y]
lemma branch_counts_reindex (e : U' ≃ U) (st : U → TriState) : branchCounts (fun v => st (e v)) = branchCounts st := by
  funext b
  simp only [branchCounts, card_filter]
  exact e.sum_comp fun v => if st v = some b then 1 else 0
lemma branch_counts_pad_none (st : U → TriState) : branchCounts (Sum.elim st fun _ : U' => none) = branchCounts st := by
  funext b
  simp only [branchCounts, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte,
    sum_const_zero, add_zero]
  exact sum_congr rfl fun a _ => by congr
lemma branch_counts_prod_type (st : J × U → TriState) : branchCounts st = ∑ j, branchCounts fun v => st (j, v) := by
  funext b
  simp only [branchCounts, card_filter, Finset.sum_apply, Fintype.sum_prod_type]

lemma weighted_branch_sum_eq_sum_pairs (L : Y → LaurentPoly) (g : Y → U → TriState → LaurentPoly) (G : (Bool → ℕ) → LaurentPoly) :
    ∑ y, L y * ∑ st : U → TriState, G (branchCounts st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → TriState), G (branchCounts t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun st _ => mul_left_comm _ _ _
end

namespace hasCountedExpansion
variable {D i u m m' : ℕ} {p : GadgetParams} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : LaurentPoly} {w' : A → LaurentPoly} {n : A → Bool → ℕ}

lemma rename (h : hasCountedExpansion D i p U m w w' n) (e : U' ≃ U) : hasCountedExpansion D i p U' m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y v => I y (e v), fun y v => g y (e v), hL, hN, fun y v => hT y (e v), ?_, ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => (indicator2 (I y v) : LaurentPoly)]
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ => congrArg (L y * ·) ?_
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl TriState)) _ _ fun st => ?_
    show _ = G (branchCounts fun v => st (e.symm v)) * ∏ v, g y v (st (e.symm v))
    rw [branch_counts_reindex e.symm st, ← e.prod_comp fun v => g y v (st (e.symm v))]
    simp

lemma tensorPow_regroup (h : hasCountedExpansion D i p U m w w' n) (U' : Type) [Fintype U'] : hasCountedExpansion D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y => Sum.elim (I y) fun _ => True,
    fun y => Sum.elim (g y) fun _ s => indicator2 (s = none), hL, hN, fun y v => ?_, ?_, ?_⟩
  · cases v with
    | inl u => exact hT y u
    | inr _ => exact IsSplitGadget.trivial_extension2 p
  · rw [hw]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.prod_sum_type]
    simp
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ => congrArg (L y * ·) ?_
    rw [sum_sum_type_fun]
    refine sum_congr rfl fun s _ => ?_
    have key : ∀ t : U' → TriState,
        G (branchCounts (Sum.elim s t)) * ∏ v, Sum.elim (g y) (fun _ (x : TriState) => (indicator2 (x = none) : LaurentPoly)) v (Sum.elim s t v)
          = indicator2 (t = fun _ => none) * (G (branchCounts (Sum.elim s t)) * ∏ u, g y u (s u)) := fun t => by
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [prod_boolIndicator, bool_indicator_congr (p := ∀ x, t x = none) (q := t = fun _ => none)
        ⟨fun h => funext h, fun h x => by rw [h]⟩]
      ring
    refine (sum_congr rfl fun t _ => key t).trans ?_
    rw [sum_indicator_eq_mul_right, branch_counts_pad_none]

lemma fin (h : hasCountedExpansion D i p U m w w' n) (hu : card U ≤ u) : hasCountedExpansion D i p (Fin u) m w w' n := by
  exact (h.tensorPow_regroup (Fin (u - card U))).rename
    (Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sum]; omega))

lemma abelianProd {w : J → LaurentPoly} {w' : J → A → LaurentPoly} {n : J → A → Bool → ℕ} (h : ∀ j, hasCountedExpansion D i p U m (w j) (w' j) (n j)) :
    hasCountedExpansion D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ j, Fintype (Y j) := hY
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => VarsInRange.abelianProd fun j _ => hL j (y j), ?_, fun y v => hT v.1 (y v.1) v.2, ?_, ?_⟩
  · calc ∑ y : (∀ j, Y j), norm2 D (∏ j, L j (y j)) ≤ ∑ y : (∀ j, Y j), ∏ j, norm2 D (L j (y j)) :=
          sum_le_sum fun y _ => norm_prod_le _ _
      _ = ∏ j, ∑ y, norm2 D (L j y) := sum_prod_pi fun j y => norm2 D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => normOf_nonneg _ _) fun j _ => hN j
      _ = 2 ^ (card J * m) := by rw [prod_const, card_univ, ← pow_mul, mul_comm m]
  · rw [prod_congr rfl fun j _ => hw j, ← sum_prod_pi fun j y => L j y * ∏ v, (indicator2 (I j y v) : LaurentPoly)]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, Fintype.prod_prod_type]
  · intro G
    have ht : ∀ j, equalFiberWeights (fun t : Y j × (U → TriState) => branchCounts t.2) (fun t => L j t.1 * ∏ u, g j t.1 u (t.2 u))
        (n j) (w' j) := fun j k => by
      have hk := hG j fun x => indicator2 (x = k)
      rw [weighted_branch_sum_eq_sum_pairs (L j) (g j) fun x => indicator2 (x = k)] at hk
      exact hk
    have hStackSum := (equalFiberWeights.pi_product ht).sum_mul_eq fun f => G (∑ j, f j)
    let e : (∀ j, Y j × (U → TriState)) ≃ (∀ j, Y j) × (J × U → TriState) :=
      { toFun := fun s => (fun j => (s j).1, fun v => (s v.1).2 v.2)
        invFun := fun t j => (t.1 j, fun u => t.2 (j, u))
        left_inv := fun s => rfl
        right_inv := fun t => rfl }
    rw [weighted_branch_sum_eq_sum_pairs]
    refine (Fintype.sum_equiv e _ _ fun s => ?_).symm.trans hStackSum
    show _ = G (branchCounts fun v : J × U => (s v.1).2 v.2) *
      ((∏ j, L j (s j).1) * ∏ v : J × U, g v.1 (s v.1).1 v.2 ((s v.1).2 v.2))
    rw [branch_counts_prod_type, prod_mul_distrib, Fintype.prod_prod_type]

lemma weighted_sum2 {w : B → LaurentPoly} {w' : B → A → LaurentPoly} {n : B → A → Bool → ℕ} (h : ∀ b, hasCountedExpansion D i p U m (w b) (w' b) (n b))
    (M : B → LaurentPoly) (he : ∀ b, VarsInRange 0 i (M b)) (hM : ∑ b, norm2 D (M b) ≤ 2 ^ m') :
    hasCountedExpansion D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ b, Fintype (Y b) := hY
  refine ⟨Σ b, Y b, inferInstance, fun x => M x.1 * L x.1 x.2, fun x => I x.1 x.2, fun x => g x.1 x.2,
    fun x => (he x.1).mul (hL x.1 x.2), ?_, fun x => hT x.1 x.2, ?_, ?_⟩
  · calc ∑ x : (Σ b, Y b), norm2 D (M x.1 * L x.1 x.2) ≤ ∑ x : (Σ b, Y b), norm2 D (M x.1) * norm2 D (L x.1 x.2) :=
          sum_le_sum fun x _ => norm_mul_le2
      _ = ∑ b, norm2 D (M b) * ∑ y, norm2 D (L b y) := by rw [Fintype.sum_sigma]; simp_rw [mul_sum]
      _ ≤ ∑ b, norm2 D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hN b) (normOf_nonneg _ _)
      _ = (∑ b, norm2 D (M b)) * 2 ^ m := (sum_mul ..).symm
      _ ≤ 2 ^ m' * 2 ^ m := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 ^ (m' + m) := (pow_add ..).symm
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun b _ => ?_
    rw [hw b, mul_sum]
    simp only [mul_assoc]
  · intro G
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    calc ∑ y, M b * L b y * ∑ st : U → TriState, G (branchCounts st) * ∏ v, g b y v (st v)
        = M b * ∑ y, L b y * ∑ st : U → TriState, G (branchCounts st) * ∏ v, g b y v (st v) := by
          rw [mul_sum]; simp only [mul_assoc]
      _ = ∑ a, G (n b a) * (M b * w' b a) := by
          rw [hG b G, mul_sum]; exact sum_congr rfl fun a _ => mul_left_comm _ _ _
end hasCountedExpansion

end
end AuxiliaryTheory.SignedSumProduct
