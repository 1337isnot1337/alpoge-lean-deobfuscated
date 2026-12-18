/- Reading edition
Combines per-orbit cut-weight estimates for restricted orbit factors to bound the cut
weight of the combined tensor summed against a prescribed activity pattern, in terms of
active counts and flag weights.
-/

module

public import P.Auxiliary.L.LocalExpansionForPermutationTensors

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.HeightTransfer2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L]
  {k τ w D i : ℕ} {p : GadgetParams} {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : Bool ⊕ R ↪ Fin w) {A : Bool → (MaskPayloadIndex (Bool ⊕ R) w ⊕ Bool × L → F) → LaurentPoly}
  {c : J → Option (Bool × Fin τ) → F}

def CycleLabelDecomposition.matchesActivity (C : CycleLabelDecomposition π) (α : J × BoxRow (Bool ⊕ R) → F) (r : J × Bool) (μ : MaskPayloadIndex (Bool ⊕ R) w → F) :
    Prop :=
  ∀ o : Option (Bool ⊕ R),
    indicator2 (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def CycleLabelDecomposition.restrictedOrbitFactor (C : CycleLabelDecomposition π) (A : Bool → (MaskPayloadIndex (Bool ⊕ R) w ⊕ Bool × L → F) → LaurentPoly)
    (α : J × BoxRow (Bool ⊕ R) → F) (X : J × Bool → Bool × L → F) (r : J × Bool) : LaurentPoly :=
  ∑ μ, (indicator2 (C.matchesActivity α r μ) * if C.partner2 r = r then 1 else indicator2 (C.matchesActivity α (C.partner2 r) μ)) *
    C.point2 A X r μ
def endpointCutWeight (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × BoxRow (Bool ⊕ R) → F)
    (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) -
      wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma restricted_sum_eq_orbit_product_sum (hk : card J ≤ 2 ^ k) (h2 : RespectsMask A) (h : EncodesPermutation c π) (C : CycleLabelDecomposition π)
    (α : J × BoxRow (Bool ⊕ R) → F) (x) :
    ∑ y, indicator2 (∀ j, y (j, .inl (.inl true)) = α j) * (combinedTensor e₁ e₂ e₃ A c x y * pairConsistencyIndicator y) =
      indicator2 (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.DegreeCompatible, C.restrictedOrbitFactor A α (spliceInputs x v) r := by
  refine (weighted_sum_eq_sum_orbit_products e₁ e₂ e₃ hk h2 h C x fun y => indicator2 (∀ j, y (j, .inl (.inl true)) = α j)).trans ?_
  have hc : ∀ μ : C.DegreeCompatible → MaskPayloadIndex (Bool ⊕ R) w → F,
      (indicator2 (∀ j, C.certificateBoxes e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) : LaurentPoly) =
        indicator2 (∀ j b, c j none = α (j, .inl b)) * indicator2 (∀ p, C.matchesActivity α p (μ (C.rep p))) := fun μ => by
    rw [indicator_mul]
    exact bool_indicator_congr (by
      simp only [CycleLabelDecomposition.matchesActivity, CycleLabelDecomposition.certificateBoxes, Prod.forall, Sum.forall, box_tag_activity, box_path_activity e₁ e₂ e₃ hk C,
        forall_and])
  have e : ∀ μ : C.DegreeCompatible → MaskPayloadIndex (Bool ⊕ R) w → F, (indicator2 (∀ p, C.matchesActivity α p (μ (C.rep p))) : LaurentPoly) =
      ∏ r : C.DegreeCompatible, (indicator2 (C.matchesActivity α r (μ r)) *
        if C.partner2 r = r then 1 else indicator2 (C.matchesActivity α (C.partner2 r) (μ r))) :=
    fun μ => by
      rw [← prod_boolIndicator, prod_pair C.partner_orientation_spec]
      exact prod_congr (by ext; simp) fun r _ => by simp only [C.rep_partner, C.rep_of_representative]
  simp only [hc, e, mul_assoc, ← mul_sum, ← prod_mul_distrib, CycleLabelDecomposition.restrictedOrbitFactor]
  refine congrArg (indicator2 (∀ j b, c j none = α (j, .inl b)) * ·) (sum_congr rfl fun v _ => ?_)
  exact sum_prod_pi fun (r : C.DegreeCompatible) μ => indicator2 (C.matchesActivity α r μ) *
    ((if C.partner2 r = r then 1 else indicator2 (C.matchesActivity α (C.partner2 r) μ)) * C.point2 A (spliceInputs x v) r μ)

lemma moved_endpoints_active (h : EncodesPermutation c π) (C : CycleLabelDecomposition π) {r : J × Bool} (n : C.partner2 r ≠ r) (b : Bool) :
    c (cond b (C.partner2 r) r).1 none = 1 := by
  have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.partner_fixed_iff r).2 n
  by_contra t
  cases b
  · exact n' (C.fix _ _ (h.idle _ t))
  · have e := C.fix r.2 _ (h.idle _ t)
    simp only [cond_true, CycleLabelDecomposition.partner2, C.inv] at e
    exact n' e.symm

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × BoxRow (Bool ⊕ R) → F}
  {r : J × Bool}

lemma orbit_cut_zero_of_same_side (C : CycleLabelDecomposition π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t)
    (h1 : ∀ q, sd (vr (C.partner2 r) q) = t) :
    CutOutInWeight2 sd 0 fun z => C.restrictedOrbitFactor A α (fun p q => z (vr p q)) r := by
  refine CutOutInWeight2.cutOutInWeight_zero_of_depends_on_side t fun z z' H => ?_
  have e0 : ∀ q, z (vr r q) = z' (vr r q) := fun q => H _ (h0 q)
  have e1 : ∀ q, z (vr (C.partner2 r) q) = z' (vr (C.partner2 r) q) := fun q => H _ (h1 q)
  simp only [CycleLabelDecomposition.restrictedOrbitFactor, CycleLabelDecomposition.point2, Fintype.prod_bool, cond_true, cond_false, e0, e1]

lemma fixed_orbit_cut_bound (hGammaNonneg11 : 0 ≤ γ) (C : CycleLabelDecomposition π) (n : C.partner2 r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    CutOutInWeight2 sd (endpointCutWeight c (card L) w γ α r) fun z => C.restrictedOrbitFactor A α (fun p q => z (vr p q)) r := by
  have hs : C.σ r.2 r.1 = r.1 := (C.partner_fixed_iff r).1 n
  by_cases ha : ∀ o, α (r.1, .inr (r.2, o)) = 0
  · have hWitness : ∀ z : Λ → F, C.restrictedOrbitFactor A α (fun p q => z (vr p q)) r =
        indicator2 (∀ i, z (vr r (false, i)) = z (vr r (true, i))) := fun z => by
      simp [CycleLabelDecomposition.restrictedOrbitFactor, CycleLabelDecomposition.point2, CycleLabelDecomposition.matchesActivity, n, hs, ha, ← indicator_mul]
    have hWtZero : wt (fun o => α (r.1, .inr (r.2, o))) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ => by simp only [ha]; decide)
    have hWtZeroInl : wt (fun b => α (r.1, .inr (r.2, some (.inl b)))) = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun o _ => by simp only [ha]; decide)
    refine ((CutOutInWeight2.abelianProd fun i => CutOutInWeight2.coord_eq_indicator (sd := sd) (vr r (false, i)) (vr r (true, i))).mono
      ?_).congr fun z => by rw [hWitness, ← prod_boolIndicator]
    by_cases hc : c r.1 none = 1 <;> simp [endpointCutWeight, hWtZero, hWtZeroInl, h0, hc] <;> positivity
  · push_neg at ha
    obtain ⟨o, ho⟩ := ha
    refine CutOutInWeight2.topPath.congr fun z => sum_eq_zero fun μ _ => ?_
    rw [bool_indicator_of_false (fun hA => ho (by simpa [hs] using (hA o).symm)), zero_mul, zero_mul]

lemma moved_orbit_cut_bound (h : LocalExpansionData D i p γ A) (hc : EncodesPermutation c π) (C : CycleLabelDecomposition π) (n : C.partner2 r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.partner2 r) r) q) = q.1) :
    CutOutInWeight2 sd (endpointCutWeight c (card L) w γ α r + endpointCutWeight c (card L) w γ α (C.partner2 r))
      fun z => C.restrictedOrbitFactor A α (fun p q => z (vr p q)) r := by
  obtain ⟨a, ha⟩ : ∃ a : Bool ⊕ R → F, a = fun j => α (r.1, .inr (r.2, some j)) := ⟨_, rfl⟩
  have n' : C.σ r.2 r.1 ≠ r.1 := mt (C.partner_fixed_iff r).2 n
  have n'' : C.σ r.2 (C.σ r.2 r.1) ≠ C.σ r.2 r.1 := by rw [C.inv]; exact n'.symm
  by_cases hQ : (∀ o, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
      ∀ o, α (C.σ r.2 r.1, .inr (r.2, o)) = o.elim 1 a
  · obtain ⟨q0, hq0⟩ := hQ
    have hIff : ∀ μ : MaskPayloadIndex (Bool ⊕ R) w → F,
        (C.matchesActivity α r μ ∧ C.matchesActivity α (C.partner2 r) μ) ↔ (fun j => μ (.inl j)) = a := fun μ => by
      simp only [CycleLabelDecomposition.matchesActivity, CycleLabelDecomposition.partner2, n', n'', ne_eq, not_false_eq_true, boolIndicator_true, one_mul, q0, hq0,
        and_self]
      exact ⟨fun H => funext fun j => H (some j), fun e o => by rw [e]⟩
    have hEvalEq : ∀ X : J × Bool → Bool × L → F, C.restrictedOrbitFactor A α X r =
        ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) (X (cond b (C.partner2 r) r))) := fun X => by
      simp only [CycleLabelDecomposition.restrictedOrbitFactor, CycleLabelDecomposition.point2, n, ↓reduceIte, indicator_mul, hIff]
      rw [sum_sum_type_fun]
      simp only [Sum.elim_inl, ← mul_sum]
      exact sum_indicator_eq_mul_right _ _
    have c0 : c r.1 none = 1 := moved_endpoints_active hc C n false
    have c1 : c (C.σ r.2 r.1) none = 1 := moved_endpoints_active hc C n true
    have wo : wt (fun o : Option (Bool ⊕ R) => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]
      exact congrArg (· + _) (if_pos rfl)
    refine (((h.cut a).reindex2 (propEquiv := sd) (fun q => vr (cond q.1 (C.partner2 r) r) q.2)
      fun q => h0 _ _).mono (le_of_eq ?_)).congr fun z => hEvalEq fun p q => z (vr p q)
    simp [endpointCutWeight, CycleLabelDecomposition.partner2, c0, c1, q0, hq0, wo, hWitness]
    ring
  · refine CutOutInWeight2.topPath.congr fun z => ?_
    simp only [CycleLabelDecomposition.restrictedOrbitFactor, n, ↓reduceIte]
    refine sum_eq_zero fun μ _ => ?_
    rw [indicator_mul, bool_indicator_of_false, zero_mul]
    rintro ⟨h1, h2⟩
    have hAlphaEq : ∀ o, α (r.1, .inr (r.2, o)) = o.elim 1 fun j => μ (.inl j) := fun o => by
      simpa [n'] using (h1 o).symm
    have g1 : ∀ o, α (C.σ r.2 r.1, .inr (r.2, o)) = o.elim 1 fun j => μ (.inl j) := fun o => by
      simpa [n'', CycleLabelDecomposition.partner2] using (h2 o).symm
    have hAEq : a = fun j => μ (.inl j) := by rw [ha]; exact funext fun j => hAlphaEq (some j)
    exact hQ ⟨fun o => (hAlphaEq o).trans (by rw [hAEq]), fun o => (g1 o).trans (by rw [hAEq])⟩
end

lemma orbit_product_sum_cut_bound (hk : card J ≤ 2 ^ k) (hGammaNonneg11 : 0 ≤ γ) (h : LocalExpansionData D i p γ A) (hc : EncodesPermutation c π)
    (C : CycleLabelDecomposition π) (α : J × BoxRow (Bool ⊕ R) → F) (s : Bool) :
    CutOutInWeight2 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (∑ j, endpointCutWeight c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.DegreeCompatible, C.restrictedOrbitFactor A α (spliceInputs x v) r := by
  obtain ⟨vr, hVr⟩ : ∃ vr : J × Bool → Bool × L → (J × Bool × L) ⊕ (J × L),
      ∀ p q, vr p q = if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) := ⟨_, fun _ _ => rfl⟩
  have hElim : ∀ p q, Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (fun q : J × L => decide (c q.1 none = 1) && !s) (vr p q) =
        (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, t⟩ ⟨b, l⟩
    rw [hVr]
    cases b <;> cases t <;> cases s <;> simp
  have hV : ∀ x v, spliceInputs x v = fun p q => Sum.elim x v (vr p q) := by
    intro x v; funext p q; simp only [spliceInputs, hVr]; split_ifs <;> rfl
  have hb : ∀ r : C.DegreeCompatible, CutOutInWeight2 (Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (fun q : J × L => decide (c q.1 none = 1) && !s))
      (if r.1.2 = s then endpointCutWeight c (card L) w γ α r +
        (if C.partner2 r = r then 0 else endpointCutWeight c (card L) w γ α (C.partner2 r)) else 0)
      fun z => C.restrictedOrbitFactor A α (fun p q => z (vr p q)) r := by
    intro r
    by_cases n : C.partner2 r = r
    · by_cases ht : r.1.2 = s
      · rw [if_pos ht, if_pos n, add_zero]
        exact fixed_orbit_cut_bound hGammaNonneg11 C n fun q => by rw [hElim, if_pos ht]
      · rw [if_neg ht]
        exact orbit_cut_zero_of_same_side C (t := decide (c r.1.1 none = 1) && r.1.2)
          (fun q => by rw [hElim, if_neg ht]) fun q => by rw [n, hElim, if_neg ht]
    · have a0 : c r.1.1 none = 1 := moved_endpoints_active hc C n false
      have a1 : c (C.σ r.1.2 r.1.1) none = 1 := moved_endpoints_active hc C n true
      by_cases ht : r.1.2 = s
      · rw [if_pos ht, if_neg n]
        refine moved_orbit_cut_bound h hc C n fun b q => ?_
        subst ht
        cases b <;> simp [hElim, CycleLabelDecomposition.partner2, a0, a1]
      · rw [if_neg ht]
        exact orbit_cut_zero_of_same_side C (t := r.1.2) (fun q => by simp [hElim, ht, a0])
          fun q => by simp [hElim, CycleLabelDecomposition.partner2, ht, a1]
  refine ((CutOutInWeight2.sum2 (fun q : J × L => decide (c q.1 none = 1) && !s) (CutOutInWeight2.abelianProd hb)).mono
    (le_of_eq ?_)).congr fun x => by simp only [hV]
  have hsum : ∑ j, endpointCutWeight c (card L) w γ α (j, s) =
      ∑ p : J × Bool, if p.2 = s then endpointCutWeight c (card L) w γ α p else 0 := by
    rw [Fintype.sum_prod_type]; simp
  rw [hsum, sum_pair C.partner_orientation_spec]
  refine sum_congr (by ext; simp) fun r _ => ?_
  have hm : (C.partner2 r).2 = r.1.2 := rfl
  by_cases ht : r.1.2 = s <;> by_cases n : C.partner2 r = r <;> simp [ht, n, hm]

theorem restricted_tensor_cut_bound (hk : card J ≤ 2 ^ k) (hGammaNonneg11 : 0 ≤ γ) (h : LocalExpansionData D i p γ A) (hc : EncodesPermutation c π)
    (α : J × BoxRow (Bool ⊕ R) → F) :
    CutOutInWeight2 (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, indicator2 (∀ j, y (j, .inl (.inl true)) = α j) * (combinedTensor e₁ e₂ e₃ A c x y * pairConsistencyIndicator y) := by
  obtain ⟨C⟩ := exists_permutation_certificate π
  refine CutOutInWeight2.congr ?_ fun x => restricted_sum_eq_orbit_product_sum e₁ e₂ e₃ hk h.mask hc C α x
  by_cases hl : ∀ j b, c j none = α (j, .inl b)
  · simp only [bool_indicator_of_true hl, one_mul]
    have hWtSum : ∀ {X : Type} [Fintype X] (f : X → F),
        (wt f : ℝ) = ∑ x, if f x = 1 then (1 : ℝ) else 0 := by
      intro X _ f
      rw [wt, card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hWtEq : (wt α : ℝ) = ∑ j, (2 * (if c j none = 1 then 1 else 0 : ℝ) +
        wt (fun o => α (j, .inr (false, o))) + wt (fun o => α (j, .inr (true, o)))) := by
      simp only [hWtSum, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool, ← hl]
      exact sum_congr rfl fun j _ => by ring
    have hWtPair : (wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) : ℝ) =
        ∑ j, ((wt fun b => α (j, .inr (false, some (.inl b))) : ℝ) +
          wt fun b => α (j, .inr (true, some (.inl b)))) := by
      simp only [hWtSum, Fintype.sum_prod_type, Fintype.sum_bool]
      exact sum_congr rfl fun j _ => by ring
    have hS : ∑ j, endpointCutWeight c (card L) w γ α (j, false) + ∑ j, endpointCutWeight c (card L) w γ α (j, true) =
        2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
          γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
      rw [hWtSum (c · none), hWtEq, hWtPair, ← sum_add_distrib, sum_mul, sum_mul, sum_div, ← sum_sub_distrib,
        mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by simp only [endpointCutWeight]; ring
    have := mul_nonneg hGammaNonneg11 (Nat.cast_nonneg (α := ℝ)
      (wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2)))))
    by_cases hs : ∑ j, endpointCutWeight c (card L) w γ α (j, false) ≤ ∑ j, endpointCutWeight c (card L) w γ α (j, true)
    · exact (orbit_product_sum_cut_bound hk hGammaNonneg11 h hc C α false).mono (by linarith)
    · exact (orbit_product_sum_cut_bound hk hGammaNonneg11 h hc C α true).mono (by linarith)
  · simp only [bool_indicator_of_false hl, zero_mul]
    exact CutOutInWeight2.topPath
end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
