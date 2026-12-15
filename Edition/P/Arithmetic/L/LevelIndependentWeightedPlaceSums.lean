/- Reading edition
Defines weighted finite sums over places of a level for factored, finitely supported
functions, proves linearity, and shows the sum is unchanged when passing to a larger
finite level.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField Module

namespace WeightedPlaceSums

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem comparable_symm2 {N : FiniteIntermediateField L t} {b b' : NormalizedPlace L t} (h : NormalizedPlace.MutuallyComparable N b b') : NormalizedPlace.MutuallyComparable N b' b :=
  fun a ha => (h a ha).symm

theorem comparable_trans {N : FiniteIntermediateField L t} {b b' b'' : NormalizedPlace L t} (h : NormalizedPlace.MutuallyComparable N b b')
    (h' : NormalizedPlace.MutuallyComparable N b' b'') : NormalizedPlace.MutuallyComparable N b b'' :=
  fun a ha => (h a ha).trans (h' a ha)

theorem mutually_comparable_of_le {N N' : FiniteIntermediateField L t} (hle : N.1 ≤ N'.1) {b b' : NormalizedPlace L t}
    (h : NormalizedPlace.MutuallyComparable N' b b') : NormalizedPlace.MutuallyComparable N b b' :=
  fun a ha => h a (hle ha)

theorem scale_parameter_eq_of_mutually_comparable3 {N : FiniteIntermediateField L t} {b b' : NormalizedPlace L t} (h : NormalizedPlace.MutuallyComparable N b b') :
    b.positiveOrderInf N = b'.positiveOrderInf N := by
  unfold NormalizedPlace.positiveOrderInf
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

def ConstantOnComparablePoints (N : FiniteIntermediateField L t) (φ : NormalizedPlace L t → ℝ) : Prop :=
  ∀ b b', NormalizedPlace.MutuallyComparable N b b' → φ b = φ b'

def finitelySupported (N : FiniteIntermediateField L t) (φ : NormalizedPlace L t → ℝ) : Prop :=
  ∃ s : Finset (NormalizedPlace L t), ∀ b, φ b = 0 ∨ ∃ b' ∈ s, NormalizedPlace.MutuallyComparable N b b'

def normalizedSectionSum (N : FiniteIntermediateField L t) (σ : Place5 L N.1 → NormalizedPlace L t) (φ : NormalizedPlace L t → ℝ) : ℝ :=
  ∑ᶠ P, φ (σ P) / ((σ P).positiveOrderInf N * finrank L⟮t⟯ N.1)

theorem ConstantOnComparablePoints.mono {N N' : FiniteIntermediateField L t} (hle : N.1 ≤ N'.1) {φ : NormalizedPlace L t → ℝ}
    (h : ConstantOnComparablePoints N φ) : ConstantOnComparablePoints N' φ :=
  fun b b' hs => h b b' (mutually_comparable_of_le hle hs)

theorem finitelySupported.add {N : FiniteIntermediateField L t} {φ ψ : NormalizedPlace L t → ℝ} (hφ : finitelySupported N φ)
    (hψ : finitelySupported N ψ) : finitelySupported N (φ + ψ) := by
  classical
  obtain ⟨s₁, h₁⟩ := hφ
  obtain ⟨s₂, h₂⟩ := hψ
  refine ⟨s₁ ∪ s₂, fun b => ?_⟩
  rcases h₁ b with h₁ | ⟨b', hb', hs⟩
  · rcases h₂ b with h₂ | ⟨b', hb', hs⟩
    · left; simp [h₁, h₂]
    · exact Or.inr ⟨b', Finset.mem_union_right _ hb', hs⟩
  · exact Or.inr ⟨b', Finset.mem_union_left _ hb', hs⟩

theorem finitelySupported.smul {N : FiniteIntermediateField L t} {φ : NormalizedPlace L t → ℝ} (c : ℝ) (hφ : finitelySupported N φ) :
    finitelySupported N (c • φ) := by
  obtain ⟨s, h⟩ := hφ
  refine ⟨s, fun b => ?_⟩
  rcases h b with h | h
  · left; simp [h]
  · exact Or.inr h

section ArithmeticBounds2

variable {N : FiniteIntermediateField L t} {π : NormalizedPlace L t → Place5 L N.1} {σ : Place5 L N.1 → NormalizedPlace L t}

theorem exists_finset_vanishes_outside_section (hπ : IsPlaceProjection N π) (hσ : ∀ P, π (σ P) = P) {φ : NormalizedPlace L t → ℝ}
    (hφ : finitelySupported N φ) : ∃ T : Finset (Place5 L N.1), ∀ P ∉ T, φ (σ P) = 0 := by
  classical
  obtain ⟨s, hs⟩ := hφ
  refine ⟨s.image π, fun P hP => ?_⟩
  rcases hs (σ P) with h | ⟨b', hb', hLiftRel3⟩
  · exact h
  · exfalso
    apply hP
    rw [Finset.mem_image]
    exact ⟨b', hb', by rw [(hπ.2.1 b' (σ P)).mpr (comparable_symm2 hLiftRel3), hσ]⟩

theorem weightedSum_eq_finset_sum {φ : NormalizedPlace L t → ℝ} (T : Finset (Place5 L N.1))
    (hT : ∀ P ∉ T, φ (σ P) = 0) :
    normalizedSectionSum N σ φ = ∑ P ∈ T, φ (σ P) / ((σ P).positiveOrderInf N * finrank L⟮t⟯ N.1) := by
  unfold normalizedSectionSum
  apply finsum_eq_sum_of_support_subset
  intro P hP
  by_contra h
  exact hP (by simp only [hT P h, zero_div])

theorem weightedSum_add2 (hπ : IsPlaceProjection N π) (hσ : ∀ P, π (σ P) = P) {φ ψ : NormalizedPlace L t → ℝ}
    (hφ : finitelySupported N φ) (hψ : finitelySupported N ψ) :
    normalizedSectionSum N σ (φ + ψ) = normalizedSectionSum N σ φ + normalizedSectionSum N σ ψ := by
  classical
  obtain ⟨T₁, h₁⟩ := exists_finset_vanishes_outside_section hπ hσ hφ
  obtain ⟨T₂, h₂⟩ := exists_finset_vanishes_outside_section hπ hσ hψ
  have h₁' : ∀ P ∉ T₁ ∪ T₂, φ (σ P) = 0 := fun P hP =>
    h₁ P fun h => hP (Finset.mem_union_left _ h)
  have h₂' : ∀ P ∉ T₁ ∪ T₂, ψ (σ P) = 0 := fun P hP =>
    h₂ P fun h => hP (Finset.mem_union_right _ h)
  rw [weightedSum_eq_finset_sum _ h₁', weightedSum_eq_finset_sum _ h₂',
    weightedSum_eq_finset_sum (φ := φ + ψ) _ fun P hP => by simp [h₁' P hP, h₂' P hP],
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.add_apply, add_div]

theorem weightedSum_smul (hπ : IsPlaceProjection N π) (hσ : ∀ P, π (σ P) = P) {φ : NormalizedPlace L t → ℝ} (c : ℝ)
    (hφ : finitelySupported N φ) : normalizedSectionSum N σ (c • φ) = c * normalizedSectionSum N σ φ := by
  obtain ⟨T, hT⟩ := exists_finset_vanishes_outside_section hπ hσ hφ
  rw [weightedSum_eq_finset_sum _ hT, weightedSum_eq_finset_sum (φ := c • φ) T fun P hP => by simp [hT P hP],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc]

theorem mem_projected_ring_iff_le_one (hM : memRingIffUpperTail) (hc : IsCurveFunctionField L N.1) (hπ : IsPlaceProjection N π) (b : NormalizedPlace L t)
    (hu : 0 < b.positiveOrderInf N) (a : N.1) : a ∈ (π b).R ↔ b.1 a ≤ 1 := by
  have := hc
  rw [hM L N.1 (π b) a]
  by_cases ha : a = 0
  · subst ha
    simp [Place5.OrderAtLeast3]
  rw [Place5.upperTail_iff_of_ne_zero _ ha]
  have h := hπ.2.2 b a
  have ha' : (a : Ω) ≠ 0 := fun h0 => ha (Subtype.ext h0)
  have hbPos : (0 : ℝ) < b.1 a := by
    have : b.1 (a : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha'
    exact_mod_cast pos_iff_ne_zero.mpr this
  constructor
  · intro h0
    by_contra h1
    rw [not_le] at h1
    have hl : size2 (b.1 a) < 0 := by
      unfold size2
      exact neg_neg_of_pos (Real.log_pos (by exact_mod_cast h1))
    rw [h] at hl
    have : (0 : ℝ) ≤ ((π b).order3 a : ℝ) := by exact_mod_cast h0
    nlinarith
  · intro h1
    have hl : 0 ≤ size2 (b.1 a) := by
      unfold size2
      exact neg_nonneg.mpr (Real.log_nonpos hbPos.le (by exact_mod_cast h1))
    rw [h] at hl
    exact_mod_cast nonneg_of_mul_nonneg_left hl hu

end ArithmeticBounds2

theorem eq_of_valuation_subring_eq2 {k F : Type} [Field k] [Field F] [Algebra k F] {P Q : Place5 k F}
    (h : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

section PlaceRestriction2

variable {N N' : FiniteIntermediateField L t} [Algebra N.1 N'.1] [IsScalarTower L N.1 N'.1]
  [FiniteDimensional N.1 N'.1] {π : NormalizedPlace L t → Place5 L N.1} {π' : NormalizedPlace L t → Place5 L N'.1}

theorem restrictPlace_tower_eq (hM : memRingIffUpperTail) (hc : IsCurveFunctionField L N.1) (hc' : IsCurveFunctionField L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a) (hπ : IsPlaceProjection N π)
    (hπ' : IsPlaceProjection N' π') (b : NormalizedPlace L t) (hu : 0 < b.positiveOrderInf N) (hu' : 0 < b.positiveOrderInf N') :
    (π' b).le_ack_five_factorial_add N.1 = π b := by
  apply eq_of_valuation_subring_eq2
  ext a
  simp only [Place5.le_ack_five_factorial_add, ValuationSubring.mem_comap]
  rw [mem_projected_ring_iff_le_one hM hc' hπ' b hu', mem_projected_ring_iff_le_one hM hc hπ b hu, hcoe]

theorem ramification_index_eq_scale_ratio (hC : FunctionFieldInputs) (hc : IsCurveFunctionField L N.1) (hc' : IsCurveFunctionField L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a) (hπ : IsPlaceProjection N π)
    (hπ' : IsPlaceProjection N' π') (b : NormalizedPlace L t) (hu : 0 < b.positiveOrderInf N) (hu' : 0 < b.positiveOrderInf N') :
    (((π' b).ramificationIndex N.1 : ℕ) : ℝ) = b.positiveOrderInf N / b.positiveOrderInf N' := by
  have := hc
  have hRestrictEq15 := restrictPlace_tower_eq hC.hMemIff hc hc' hcoe hπ hπ' b hu hu'
  have h1 := hπ'.2.2 b (algebraMap N.1 N'.1 (π b).uniformizer5)
  have h2 := hπ.2.2 b (π b).uniformizer5
  rw [hcoe] at h1
  rw [h1, Place5.order_uniformizer _ hC.valNeZero] at h2
  unfold Place5.ramificationIndex
  rw [hRestrictEq15]
  set z := (π' b).order3 (algebraMap N.1 N'.1 (π b).uniformizer5)
  have hz : (z : ℝ) = b.positiveOrderInf N / b.positiveOrderInf N' := by
    rw [eq_div_iff hu'.ne', h2]
    simp
  have hzNonneg : (0 : ℤ) ≤ z := by
    have : (0 : ℝ) ≤ z := by rw [hz]; positivity
    exact_mod_cast this
  rw [← hz, ← Int.cast_natCast, Int.toNat_of_nonneg hzNonneg]

end PlaceRestriction2

theorem weightedSum_tower_eq (hC : FunctionFieldInputs) (hu : ∀ (M : FiniteIntermediateField L t) (b : NormalizedPlace L t), 0 < b.positiveOrderInf M)
    {N N' : FiniteIntermediateField L t} [Algebra N.1 N'.1] [IsScalarTower L N.1 N'.1] [FiniteDimensional N.1 N'.1]
    (hc : IsCurveFunctionField L N.1) (hc' : IsCurveFunctionField L N'.1)
    (hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a)
    (hFinrankMul5 : (finrank L⟮t⟯ N'.1 : ℝ) = finrank L⟮t⟯ N.1 * finrank N.1 N'.1)
    {π : NormalizedPlace L t → Place5 L N.1} {π' : NormalizedPlace L t → Place5 L N'.1} (hπ : IsPlaceProjection N π)
    (hπ' : IsPlaceProjection N' π') {σ : Place5 L N.1 → NormalizedPlace L t} {σ' : Place5 L N'.1 → NormalizedPlace L t}
    (hσ : ∀ P, π (σ P) = P) (hσ' : ∀ Q, π' (σ' Q) = Q) {φ : NormalizedPlace L t → ℝ} (hfac : ConstantOnComparablePoints N φ)
    (hfin : finitelySupported N φ) : normalizedSectionSum N' σ' φ = normalizedSectionSum N σ φ := by
  classical
  have := hc
  have := hc'
  have := N.2
  obtain ⟨T, hT⟩ := exists_finset_vanishes_outside_section hπ hσ hfin
  choose S hS hsum using fun P : Place5 L N.1 => hC.regularExt L N.1 N'.1 P
  have hRestrictEq15 : ∀ b, (π' b).le_ack_five_factorial_add N.1 = π b := fun b =>
    restrictPlace_tower_eq hC.hMemIff hc hc' hcoe hπ hπ' b (hu N b) (hu N' b)
  have hLiftRel3 : ∀ Q, NormalizedPlace.MutuallyComparable N (σ' Q) (σ (Q.le_ack_five_factorial_add N.1)) := fun Q => by
    apply (hπ.2.1 _ _).mp
    rw [← hRestrictEq15, hσ', hσ]
  have hRatioEq : ∀ Q, φ (σ' Q) / ((σ' Q).positiveOrderInf N' * finrank L⟮t⟯ N'.1) =
      φ (σ (Q.le_ack_five_factorial_add N.1)) / ((σ (Q.le_ack_five_factorial_add N.1)).positiveOrderInf N * finrank L⟮t⟯ N'.1) * Q.ramificationIndex N.1 := by
    intro Q
    have hr := ramification_index_eq_scale_ratio hC hc hc' hcoe hπ hπ' (σ' Q) (hu N _) (hu N' _)
    rw [hσ'] at hr
    rw [hr, hfac _ _ (hLiftRel3 Q), scale_parameter_eq_of_mutually_comparable3 (hLiftRel3 Q)]
    have h1 := (hu N (σ (Q.le_ack_five_factorial_add N.1))).ne'
    have h2 := (hu N' (σ' Q)).ne'
    have h3 : (finrank L⟮t⟯ N'.1 : ℝ) ≠ 0 := by
      rw [hFinrankMul5]
      have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
      have : 0 < finrank N.1 N'.1 := finrank_pos
      positivity
    field_simp
  have hdisj : (T : Set (Place5 L N.1)).PairwiseDisjoint S := by
    intro P _ P' _ hDisjoint
    rw [Function.onFun, Finset.disjoint_left]
    intro Q hQ hQ'
    exact hDisjoint (((hS P Q).mpr hQ).symm.trans ((hS P' Q).mpr hQ'))
  have hsupp : ∀ Q ∉ T.biUnion S, φ (σ' Q) = 0 := by
    intro Q hQ
    rw [hfac _ _ (hLiftRel3 Q)]
    apply hT
    intro hP
    exact hQ (Finset.mem_biUnion.mpr ⟨_, hP, (hS _ Q).mp rfl⟩)
  rw [weightedSum_eq_finset_sum _ hsupp, weightedSum_eq_finset_sum _ hT, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hQ : ∀ Q ∈ S P, Q.le_ack_five_factorial_add N.1 = P := fun Q hQ => (hS P Q).mpr hQ
  rw [Finset.sum_congr rfl fun Q hQ' => by rw [hRatioEq Q, hQ Q hQ'], ← Finset.mul_sum]
  have hs : (∑ Q ∈ S P, (Q.ramificationIndex N.1 : ℝ)) = finrank N.1 N'.1 := by exact_mod_cast hsum P
  rw [hs, hFinrankMul5]
  have h1 := (hu N (σ P)).ne'
  have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
  have : 0 < finrank N.1 N'.1 := finrank_pos
  field_simp

theorem weightedSum_eq_of_le (hC : FunctionFieldInputs) (hu : ∀ (M : FiniteIntermediateField L t) (b : NormalizedPlace L t), 0 < b.positiveOrderInf M)
    {N N' : FiniteIntermediateField L t} (hle : N.1 ≤ N'.1) (hc : IsCurveFunctionField L N.1) (hc' : IsCurveFunctionField L N'.1)
    {π : NormalizedPlace L t → Place5 L N.1} {π' : NormalizedPlace L t → Place5 L N'.1} (hπ : IsPlaceProjection N π)
    (hπ' : IsPlaceProjection N' π') {σ : Place5 L N.1 → NormalizedPlace L t} {σ' : Place5 L N'.1 → NormalizedPlace L t}
    (hσ : ∀ P, π (σ P) = P) (hσ' : ∀ Q, π' (σ' Q) = Q) {φ : NormalizedPlace L t → ℝ} (hfac : ConstantOnComparablePoints N φ)
    (hfin : finitelySupported N φ) : normalizedSectionSum N' σ' φ = normalizedSectionSum N σ φ := by
  have := N.2
  have := N'.2
  let _ : Algebra N.1 N'.1 := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower L⟮t⟯ N.1 N'.1 :=
    IsScalarTower.of_algebraMap_eq fun x => ((IntermediateField.inclusion hle).commutes x).symm
  have : IsScalarTower L N.1 N'.1 := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : FiniteDimensional N.1 N'.1 := FiniteDimensional.right L⟮t⟯ N.1 N'.1
  have hcoe : ∀ a : N.1, ((algebraMap N.1 N'.1 a : N'.1) : Ω) = a := fun a => rfl
  have : Module.Free L⟮t⟯ N.1 := Module.Free.of_divisionRing _ _
  have : Module.Free N.1 N'.1 := Module.Free.of_divisionRing _ _
  have hFinrankMul5 : (finrank L⟮t⟯ N'.1 : ℝ) = finrank L⟮t⟯ N.1 * finrank N.1 N'.1 := by
    rw [← finrank_mul_finrank L⟮t⟯ N.1 N'.1, Nat.cast_mul]
  exact weightedSum_tower_eq hC hu hc hc' hcoe hFinrankMul5 hπ hπ' hσ hσ' hfac hfin

end WeightedPlaceSums

open WeightedPlaceSums in
theorem weighted_sum_level_invariance : IntegralFunctionalStep := by
  intro hC _ hR hU hF hO L Ω _ _ _ t hb
  classical
  have hu : ∀ (N : FiniteIntermediateField L t) (b : NormalizedPlace L t), 0 < b.positiveOrderInf N := fun N b => (hU L Ω t hb N b).1
  choose hCompat75 π hπ using hR L Ω t hb
  let σ : ∀ N : FiniteIntermediateField L t, Place5 L N.1 → NormalizedPlace L t := fun N => Function.surjInv (hπ N).1
  have hσ : ∀ N P, π N (σ N P) = P := fun N => Function.surjInv_eq (hπ N).1
  have hFactor : ∀ φ, IsAdmissiblePlaceFunction φ → ∀ N, finitelySupported N φ := fun φ hφ N =>
    hF L Ω t hb N (fun b => φ b = 0) hφ.2
  have hcmp : ∀ (N₁ N₂ : FiniteIntermediateField L t) (φ : NormalizedPlace L t → ℝ), ConstantOnComparablePoints N₁ φ → ConstantOnComparablePoints N₂ φ →
      finitelySupported N₁ φ → finitelySupported N₂ φ → normalizedSectionSum N₁ (σ N₁) φ = normalizedSectionSum N₂ (σ N₂) φ := by
    intro N₁ N₂ φ h₁ h₂ f₁ f₂
    have := N₁.2
    have := N₂.2
    let N₃ : FiniteIntermediateField L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
    rw [← weightedSum_eq_of_le hC hu (N := N₁) (N' := N₃) le_sup_left (hCompat75 N₁) (hCompat75 N₃) (hπ N₁) (hπ N₃)
        (hσ N₁) (hσ N₃) h₁ f₁,
      weightedSum_eq_of_le hC hu (N := N₂) (N' := N₃) le_sup_right (hCompat75 N₂) (hCompat75 N₃) (hπ N₂) (hπ N₃)
        (hσ N₂) (hσ N₃) h₂ f₂]
  let I : (NormalizedPlace L t → ℝ) → ℝ := fun φ =>
    if h : ∃ N, ConstantOnComparablePoints N φ then normalizedSectionSum h.choose (σ h.choose) φ else 0
  have hI : ∀ N φ, ConstantOnComparablePoints N φ → (∀ N', finitelySupported N' φ) → I φ = normalizedSectionSum N (σ N) φ := by
    intro N φ hN hfin
    have h : ∃ N, ConstantOnComparablePoints N φ := ⟨N, hN⟩
    simp only [I, dite_eq_left h]
    exact hcmp _ _ _ h.choose_spec hN (hfin _) (hfin _)
  have hIdeal : IsPlaceAverage I := by
    refine ⟨fun φ ψ hφ hψ => ?_, fun c φ hφ => ?_, fun φ hφ h0 => ?_, fun N b => ?_⟩
    · obtain ⟨N₁, h₁⟩ := hφ.1
      obtain ⟨N₂, h₂⟩ := hψ.1
      have := N₁.2
      have := N₂.2
      let N₃ : FiniteIntermediateField L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
      have h₁' : ConstantOnComparablePoints N₃ φ := ConstantOnComparablePoints.mono (N := N₁) le_sup_left h₁
      have h₂' : ConstantOnComparablePoints N₃ ψ := ConstantOnComparablePoints.mono (N := N₂) le_sup_right h₂
      rw [hI N₃ (φ + ψ) (fun b b' hs => by simp only [Pi.add_apply, h₁' b b' hs, h₂' b b' hs])
          fun M => (hFactor φ hφ M).add (hFactor ψ hψ M),
        hI N₃ φ h₁' (hFactor φ hφ), hI N₃ ψ h₂' (hFactor ψ hψ),
        weightedSum_add2 (hπ N₃) (hσ N₃) (hFactor φ hφ N₃) (hFactor ψ hψ N₃)]
    · obtain ⟨N, hN⟩ := hφ.1
      rw [hI N (c • φ) (fun b b' hs => by simp only [Pi.smul_apply, hN b b' hs])
          fun M => (hFactor φ hφ M).smul c,
        hI N φ hN (hFactor φ hφ), weightedSum_smul (hπ N) (hσ N) c (hFactor φ hφ N)]
    · obtain ⟨N, hN⟩ := hφ.1
      rw [hI N φ hN (hFactor φ hφ)]
      exact finsum_nonneg fun P => div_nonneg (h0 _) (mul_nonneg (hu N _).le (Nat.cast_nonneg _))
    · let χ : NormalizedPlace L t → ℝ := fun b' => if NormalizedPlace.MutuallyComparable N b b' then b.positiveOrderInf N else 0
      show I χ = _
      have hfac : ConstantOnComparablePoints N χ := by
        intro b' b'' hs
        by_cases h : NormalizedPlace.MutuallyComparable N b b'
        · simp only [χ, ite_eq_left h, ite_eq_left (comparable_trans h hs)]
        · have h' : ¬NormalizedPlace.MutuallyComparable N b b'' := fun h' => h (comparable_trans h' (comparable_symm2 hs))
          simp only [χ, ite_eq_right h, ite_eq_right h']
      have hChi : IsAdmissiblePlaceFunction χ := by
        refine ⟨⟨N, hfac⟩, ?_⟩
        obtain ⟨a, ha, h⟩ := hO L Ω t hb N b
        exact ⟨a, ha, fun b' hb' => ite_eq_right (h b' hb')⟩
      have hT : ∀ P ∉ ({π N b} : Finset (Place5 L N.1)), χ (σ N P) = 0 := by
        intro P hP
        have hs : ¬NormalizedPlace.MutuallyComparable N b (σ N P) := fun hs =>
          hP (Finset.mem_singleton.mpr ((hσ N P).symm.trans (((hπ N).2.1 _ _).mpr hs).symm))
        simp only [χ, ite_eq_right hs]
      have hs : NormalizedPlace.MutuallyComparable N b (σ N (π N b)) := ((hπ N).2.1 _ _).mp (hσ N _).symm
      rw [hI N χ hfac (hFactor χ hChi), weightedSum_eq_finset_sum _ hT, Finset.sum_singleton]
      simp only [χ, ite_eq_left hs]
      rw [← scale_parameter_eq_of_mutually_comparable3 hs]
      have := N.2
      have h1 := (hu N b).ne'
      have h2 : (finrank L⟮t⟯ N.1 : ℝ) ≠ 0 := by
        have : 0 < finrank L⟮t⟯ N.1 := finrank_pos
        positivity
      field_simp
  unfold mean2
  exact Classical.epsilon_spec ⟨I, hIdeal⟩

end ArithmeticCore.ValuedFunctionFields
