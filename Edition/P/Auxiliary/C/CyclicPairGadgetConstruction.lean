/- Reading edition
Interleaves four inputs cyclically, defines pair vertex and auxiliary factors with an
injective weighted pair selector, recovers the hat polynomial or G by summation, and
builds a gadget for x′ ≤ x.
-/

module
public import P.Auxiliary.S.SelectorMasksAndCutWeights
public import P.Auxiliary.R.ReducedFourVertexDataExtension

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x x' w s : ℕ} {p : GadgetParams} {ι : Type}

def cyclicPairInputs (y : Bool × Bool × BlockCoordinate x' w → F) : Fin 4 → BlockCoordinate x' w → F :=
  ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => y (true, true, q), fun q => y (false, true, q)]

def pairVertexFactor (S : ReducedFourVertexData D i p x' w s) (c : Fin (x' + 1)) (b : Bool) (z : Option (Bool × Fin c) × Fin w → F)
    (y : Bool × BlockCoordinate x' w → F) : LaurentPoly :=
  ∑ t, S.P c (cond b 1 0) (fun k => z (none, k)) (fun q => y (false, q)) (fun q => z (some (false, q.1), q.2)) t *
    S.P c (cond b 2 3) (fun k => z (none, k)) (fun q => y (true, q)) (fun q => z (some (true, q.1), q.2)) t

def pairAuxFactor (S : ReducedFourVertexData D i p x' w s) (h b : Bool) (z : (Bool × Fin x') × Fin w → F) (y : Bool × BlockCoordinate x' w → F) : LaurentPoly :=
  cond b (indicator2 (z = fun q => y (q.1.1, q.1.2, q.2))) (S.G h ![fun q => y (false, q), fun q => z ((false, q.1), q.2),
    fun q => z ((true, q.1), q.2), fun q => y (true, q)])

variable (S : ReducedFourVertexData D i p x' w s)

lemma pair_vertex_factor_bound [Nonempty ι] (hs : w ≤ s) (c : Fin (x' + 1)) (b : Bool)
    {z : (ι → F) → Option (Bool × Fin c) × Fin w → F} {y : (ι → F) → Bool × BlockCoordinate x' w → F} (hz : ∀ k, DependsOnOneCoord (z · k))
    (hy : ∀ k, DependsOnOneCoord (y · k)) : BoundedRepresentation D i ((2 * x' + 3) * s) fun u => pairVertexFactor S c b (z u) (y u) := by
  have hΦ : BoundedRepresentation D i (s + s) fun x : ι ⊕ BlockCoordinate (x' + 1 - c) w → F =>
      S.P c (cond b 1 0) (fun k => z (fun j => x (.inl j)) (none, k)) (fun q => y (fun j => x (.inl j)) (false, q))
        (fun q => z (fun j => x (.inl j)) (some (false, q.1), q.2)) (fun q => x (.inr q)) *
      S.P c (cond b 2 3) (fun k => z (fun j => x (.inl j)) (none, k)) (fun q => y (fun j => x (.inl j)) (true, q))
        (fun q => z (fun j => x (.inl j)) (some (true, q.1), q.2)) (fun q => x (.inr q)) :=
    (S.composeStep c _ (fun k => (hz (none, k)).reindex2 Sum.inl) (fun k => (hy (false, k)).reindex2 Sum.inl)
      (fun k => (hz (some (false, k.1), k.2)).reindex2 Sum.inl) fun k => DependsOnOneCoord.coord3 (Sum.inr k)).mul
      (S.composeStep c _ (fun k => (hz (none, k)).reindex2 Sum.inl) (fun k => (hy (true, k)).reindex2 Sum.inl)
        (fun k => (hz (some (true, k.1), k.2)).reindex2 Sum.inl) fun k => DependsOnOneCoord.coord3 (Sum.inr k))
  refine hΦ.sum2.mono ?_ fun u => rfl
  simp only [BlockCoordinate, Fintype.card_prod, Fintype.card_fin]
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le _ _) hs
  nlinarith

lemma pair_aux_factor_bound (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × BlockCoordinate x' w → F} (hz : ∀ k, DependsOnOneCoord (z · k)) (hy : ∀ k, DependsOnOneCoord (y · k)) :
    BoundedRepresentation D i ((2 * x' + 3) * s) fun u => pairAuxFactor S h b (z u) (y u) := by
  cases b
  · refine (S.aux_branch_bounded h (X := fun u => ![fun q => y u (false, q), fun q => z u ((false, q.1), q.2),
        fun q => z u ((true, q.1), q.2), fun q => y u (true, q)]) fun v k => ?_).mono (by nlinarith) fun u => rfl
    fin_cases v
    · exact hy (false, k)
    · exact hz ((false, k.1), k.2)
    · exact hz ((true, k.1), k.2)
    · exact hy (true, k)
  · refine (BoundedRepresentation.of_indicator (circuit_indicator_eq hz fun k => hy (k.1.1, k.1.2, k.2))).mono ?_ fun u => rfl
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have := Nat.mul_le_mul_left (2 * x') hs
    nlinarith

lemma sum_split_optional_bool_assignments {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → LaurentPoly) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  let e : (Option (Bool × A) × B → F) ≃ (B → F) × (A × B → F) × (A × B → F) :=
    { toFun := fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2), fun q => z (some (true, q.1), q.2))
      invFun := fun t q => match q with
        | (none, k) => t.1 k
        | (some (false, a), k) => t.2.1 (a, k)
        | (some (true, a), k) => t.2.2 (a, k)
      left_inv := fun z => by funext q; rcases q with ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl
      right_inv := fun t => rfl }
  refine (Fintype.sum_equiv e _ (fun t => H t.1 t.2.1 t.2.2) fun z => rfl).trans ?_
  simp only [Fintype.sum_prod_type]

lemma sum_pair_vertex_factors_eq_hat (c : Fin (x' + 1)) (y : Bool × Bool × BlockCoordinate x' w → F) :
    ∑ z, ∏ b, pairVertexFactor S c b z (fun q => y (b, q)) = hat S.P c (cyclicPairInputs y) := by
  refine (sum_split_optional_bool_assignments (fun θ f₀ f₁ => ∏ b, ∑ t, S.P c (cond b 1 0) θ (fun q => y (b, false, q)) f₀ t *
    S.P c (cond b 2 3) θ (fun q => y (b, true, q)) f₁ t)).trans ?_
  simp only [hat, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
  dsimp [cyclicPairInputs]
  ring

lemma sum_pair_aux_factors_eq_G (h : Bool) (y : Bool × Bool × BlockCoordinate x' w → F) :
    ∑ z, ∏ b, pairAuxFactor S h b z (fun q => y (b, q)) = S.G h (cyclicPairInputs y) := by
  simp only [pairAuxFactor, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
  rw [AuxiliaryTheory.SignedSumProduct.sum_indicator_eq_mul_right]
  rfl

lemma sum_swap_pairs {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → LaurentPoly) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  have := Finset.sum_comm (s := (univ : Finset (A × A))) (t := (univ : Finset (B × B)))
    (f := fun p q => H p.1 p.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using this

lemma cut_weight_hat_pair_inputs (P : SplitVertexFamily x' w) (c : Fin (x' + 1)) : CutOutInWeight2 (fun q : Bool × Bool × BlockCoordinate x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (cyclicPairInputs y) := by
  have key : ∀ θ t₀ t₁, CutOutInWeight2 (fun q : Bool × Bool × BlockCoordinate x' w => q.2.1) (0 + 0) fun y =>
      (∑ f₀, P c 0 θ (fun q => y (false, false, q)) f₀ t₀ * P c 1 θ (fun q => y (true, false, q)) f₀ t₁) *
        ∑ f₁, P c 2 θ (fun q => y (true, true, q)) f₁ t₁ * P c 3 θ (fun q => y (false, true, q)) f₁ t₀ :=
    fun θ t₀ t₁ => (cut_weight_two_inputs_one_side (fun q : BlockCoordinate x' w => ((false, false, q) : Bool × Bool × BlockCoordinate x' w)) (fun q => (true, false, q))
      false (fun _ => rfl) (fun _ => rfl) fun a b => ∑ f₀, P c 0 θ a f₀ t₀ * P c 1 θ b f₀ t₁).mul
      (cut_weight_two_inputs_one_side (fun q : BlockCoordinate x' w => ((true, true, q) : Bool × Bool × BlockCoordinate x' w)) (fun q => (false, true, q))
      true (fun _ => rfl) (fun _ => rfl) fun a b => ∑ f₁, P c 2 θ a f₁ t₁ * P c 3 θ b f₁ t₀)
  refine ((cut_weight_sum_assignments fun θ => cut_weight_sum_assignments fun t₀ => cut_weight_sum_assignments fun t₁ => key θ t₀ t₁).congr fun y => ?_).mono
    (le_of_eq ?_)
  · simp only [hat]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [sum_swap_pairs]
    refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_mul_sum]
    simp only [cyclicPairInputs, mul_assoc]
    rfl
  · simp [Fintype.card_prod, BlockCoordinate]
    ring

lemma cut_weight_cyclic_pair_inputs (G : (Fin 4 → BlockCoordinate x' w → F) → LaurentPoly) : CutOutInWeight2 (fun q : Bool × Bool × BlockCoordinate x' w => q.2.1) (2 * (x' * w))
    fun y => G (cyclicPairInputs y) := by
  have h := cut_weight_substitute_one_side (sd := fun q : Bool × Bool × BlockCoordinate x' w => q.2.1)
    (fun a : Bool × BlockCoordinate x' w => ((a.1, true, a.2) : Bool × Bool × BlockCoordinate x' w)) true (fun _ => rfl)
    (T := fun u y => G ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => u (true, q),
      fun q => u (false, q)])
    fun u => cut_weight_two_inputs_one_side (fun q : BlockCoordinate x' w => ((false, false, q) : Bool × Bool × BlockCoordinate x' w)) (fun q => (true, false, q))
      false (fun _ => rfl) (fun _ => rfl) fun a b => G ![a, b, fun q => u (true, q), fun q => u (false, q)]
  refine (h.congr fun y => rfl).mono (le_of_eq ?_)
  simp [Fintype.card_prod, BlockCoordinate]

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def pairSelector : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => selectorMask none (e c)) fun h => selectorMask (some h) e'
lemma weight_pair_selector_vertex (c) : wt (pairSelector e e' (.inl c)) = 2 * c + 1 := by
  simp only [pairSelector, Sum.elim_inl]
  rw [weight_selector_mask _ (e c).injective, selector_weight_none]
  simp [Fintype.card_option, Fintype.card_prod]
lemma pair_selector_injective : (pairSelector e e').Injective := by
  rintro (c | h) (c' | h') H
  · have := congrArg wt H
    rw [weight_pair_selector_vertex, weight_pair_selector_vertex] at this
    exact congrArg _ (Fin.ext (by omega))
  · simp only [pairSelector, Sum.elim_inl, Sum.elim_inr] at H
    exact absurd (selector_state_eq_of_mask_eq H) (by simp)
  · simp only [pairSelector, Sum.elim_inl, Sum.elim_inr] at H
    exact absurd (selector_state_eq_of_mask_eq H) (by simp)
  · simp only [pairSelector, Sum.elim_inr] at H
    simpa using selector_state_eq_of_mask_eq H

def pairFactor (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × BlockCoordinate x' w → F) : LaurentPoly :=
  indicator2 (SupportedOnSelector a θ) * sumMatchingMasks (pairSelector e e') a
    (Sum.elim (fun c => pairVertexFactor S c b (restrictSelectorSlots (e c) θ) y) fun h => pairAuxFactor S h b (restrictSelectorSlots e' θ) y)

lemma sum_pair_factors_eq_branch (m) (y : Bool × Bool × BlockCoordinate x' w → F) :
    ∑ θ, ∏ b, pairFactor S e e' b (pairSelector e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (cyclicPairInputs y)) (S.G · (cyclicPairInputs y)) := by
  rcases m with c | h
  · have key : ∀ θ, ∏ b, pairFactor S e e' b (pairSelector e e' (.inl c)) θ (fun q => y (b, q)) =
        indicator2 (SupportedOnSelector (selectorMask none (e c)) θ) * ∏ b, pairVertexFactor S c b (restrictSelectorSlots (e c) θ) (fun q => y (b, q)) := by
      intro θ
      simp only [pairFactor, representative_or_zero_at_mask (pair_selector_injective e e'), Sum.elim_inl, Fintype.prod_bool]
      simp only [pairSelector, Sum.elim_inl]
      by_cases hj : SupportedOnSelector (selectorMask none (e c)) θ
      · simp only [bool_indicator_of_true hj, one_mul]
      · simp only [bool_indicator_of_false hj, zero_mul]
    rw [Finset.sum_congr rfl fun θ _ => key θ, sum_supported_selector_assignments none (e c).injective (fun z => ∏ b, pairVertexFactor S c b z (fun q => y (b, q))), sum_pair_vertex_factors_eq_hat]
    rfl
  · have key : ∀ θ, ∏ b, pairFactor S e e' b (pairSelector e e' (.inr h)) θ (fun q => y (b, q)) =
        indicator2 (SupportedOnSelector (selectorMask (some h) e') θ) * ∏ b, pairAuxFactor S h b (restrictSelectorSlots e' θ) (fun q => y (b, q)) := by
      intro θ
      simp only [pairFactor, representative_or_zero_at_mask (pair_selector_injective e e'), Sum.elim_inr, Fintype.prod_bool]
      simp only [pairSelector, Sum.elim_inr]
      by_cases hj : SupportedOnSelector (selectorMask (some h) e') θ
      · simp only [bool_indicator_of_true hj, one_mul]
      · simp only [bool_indicator_of_false hj, zero_mul]
    rw [Finset.sum_congr rfl fun θ _ => key θ, sum_supported_selector_assignments (some h) e'.injective (fun z => ∏ b, pairAuxFactor S h b z (fun q => y (b, q))), sum_pair_aux_factors_eq_G]
    rfl

lemma pair_factor_ne_zero_conditions {b a θ y} (h : pairFactor S e e' b a θ y ≠ 0) : SupportedOnSelector a θ ∧ ∃ m, a = pairSelector e e' m := by
  have h1 := left_ne_zero_of_mul h
  refine ⟨by_contra fun hj => h1 (bool_indicator_of_false hj), mem_range_of_representative_ne_zero (right_ne_zero_of_mul h)⟩
lemma mem_selector_range_of_pair_sum_ne {a} {y : Bool × Bool × BlockCoordinate x' w → F}
    (h : ∑ θ, ∏ b, pairFactor S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = pairSelector e e' m := by
  obtain ⟨θ, -, hθ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (pair_factor_ne_zero_conditions S e e' fun h0 => hθ (Finset.prod_eq_zero (mem_univ true) h0)).2
end

include S in
theorem has_pair_gadget_of_vertex_data (hx : x' ≤ x) (hs : w ≤ s) : HasPairGadget D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1) := fun c =>
    (Function.Embedding.nonempty_of_card_le (by have := c.2; simp [Fintype.card_option]; omega)).some
  have e' : Bool × Fin x' ↪ Fin (2 * x + 1) :=
    (Function.Embedding.nonempty_of_card_le (by simp; omega)).some
  have hG : ∀ b, BoundedRepresentation D i (1000 * (x + 2) ^ 2 * (s + 1))
      fun v : ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × BlockCoordinate x' w → F =>
        pairFactor S e e' b (fun j => v (.inl (.inl j))) (fun q => v (.inl (.inr q))) fun q => v (.inr q) := by
    intro b
    refine ((selector_support_indicator_bound (a := fun v : ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × BlockCoordinate x' w → F =>
        fun j => v (.inl (.inl j))) (θ := fun v q => v (.inl (.inr q))) (fun k => DependsOnOneCoord.coord3 _) fun k => DependsOnOneCoord.coord3 _).mul
      (representative_or_zero_bound (combinedMask := pairSelector e e') (s := (2 * x' + 3) * s) (a := fun v j => v (.inl (.inl j)))
        (B := fun v => Sum.elim (fun c => pairVertexFactor S c b (restrictSelectorSlots (e c) fun q => v (.inl (.inr q))) fun q => v (.inr q))
          fun h => pairAuxFactor S h b (restrictSelectorSlots e' fun q => v (.inl (.inr q))) fun q => v (.inr q))
        (fun k => DependsOnOneCoord.coord3 _) fun m => ?_)).mono ?_ fun v => rfl
    · rcases m with c | t
      · exact pair_vertex_factor_bound (ι := ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × BlockCoordinate x' w)
          S hs c b (fun k => DependsOnOneCoord.coord3 (.inl (.inr (.inr (e c k.1), k.2)))) fun k => DependsOnOneCoord.coord3 (.inr k)
      · exact pair_aux_factor_bound (ι := ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × BlockCoordinate x' w)
          S hs t b (fun k => DependsOnOneCoord.coord3 (.inl (.inr (.inr (e' k.1), k.2)))) fun k => DependsOnOneCoord.coord3 (.inr k)
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s + ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by
            gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * x * s), Nat.zero_le (x * s), Nat.zero_le (x * x)]
  refine ⟨fun b v => pairFactor S e e' b (fun j => v (.inl (.inl j))) (fun q => v (.inl (.inr q))) fun q => v (.inr q),
    fun b => (hG b).1, fun b y => (hG b).2 y, ?_, ?_, ?_⟩
  · intro b a θ y h
    obtain ⟨indexWitness, m, hm⟩ := pair_factor_ne_zero_conditions S e e' h
    replace hm : a = pairSelector e e' m := hm
    subst hm
    refine ⟨fun j k hj => indexWitness (j, k) (Or.inl hj), ?_⟩
    rcases m with c | t
    · simp [pairSelector, selector_weight_none]
    · simp [pairSelector, selector_weight_some]
  · intro y
    have hI : (∀ b k, y (b, false, k) = y (!b, true, k)) ↔ (cyclicPairInputs y 0 = cyclicPairInputs y 2 ∧ cyclicPairInputs y 1 = cyclicPairInputs y 3) := by
      constructor
      · intro h
        exact ⟨funext fun k => h false k, funext fun k => h true k⟩
      · rintro ⟨h0, h1⟩ (_ | _) k
        · exact congrFun h0 k
        · exact congrFun h1 k
    convert S.degree_blockSum_ge (cyclicPairInputs y) using 1
    funext t
    refine (sum_eq_sum_over_masks (f := fun a => indicator2 (IsSelectorCode a t) * ∑ θ, ∏ b, pairFactor S e e' b a θ fun q => y (b, q))
      (pair_selector_injective e e') fun a ha => mem_selector_range_of_pair_sum_ne S e e' (right_ne_zero_of_mul ha)).trans ?_
    simp only [sum_pair_factors_eq_branch]
    rw [Fintype.sum_sum_type]
    simp only [pairSelector, Sum.elim_inl, Sum.elim_inr, selector_mask_code_iff]
    exact sum_selector_indicators_eq_elim t _ _
  · intro a
    by_cases ha : ∃ m, a = pairSelector e e' m
    · obtain ⟨m, rfl⟩ := ha
      rcases m with c | t
      · refine ((cut_weight_hat_pair_inputs S.P c).congr fun y => sum_pair_factors_eq_branch S e e' (.inl c) y).mono (le_of_eq ?_)
        rw [weight_pair_selector_vertex]
        simp only [pairSelector, Sum.elim_inl, selector_weight_none]
        push_cast
        ring
      · refine ((cut_weight_cyclic_pair_inputs (S.G t)).congr fun y => sum_pair_factors_eq_branch S e e' (.inr t) y).mono ?_
        simp only [pairSelector, Sum.elim_inr]
        rw [weight_selector_mask _ e'.injective, selector_weight_some]
        have h1 : (x' : ℝ) ≤ x := by exact_mod_cast hx
        have h2 := mul_nonneg (sub_nonneg.2 h1) (Nat.cast_nonneg (α := ℝ) w)
        simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        push_cast
        nlinarith
    · refine CutOutInWeight2.topPath.congr fun y => ?_
      by_contra hNonzero
      exact ha (mem_selector_range_of_pair_sum_ne S e e' hNonzero)

end
end AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
