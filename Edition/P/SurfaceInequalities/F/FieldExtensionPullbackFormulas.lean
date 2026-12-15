/- Reading edition
Computes how orders, residues, divisors, gauges, affine heights and pairing values
transform under finite field extensions, scaling by ramification indices or the degree,
then proves the tensor extension step.
-/

import P.SurfaceInequalities.M.MultiplicativeLogFunctions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

section PolynomialBounds8

variable {L Ω F F' ι : Type} [Field L] [Field Ω] [Field F] [Field F'] [Algebra L Ω] [Algebra Ω F] [Algebra Ω F']
  [Algebra F F'] [IsScalarTower Ω F F'] [FiniteDimensional F F'] [IsCurveFunctionField Ω F] [IsCurveFunctionField Ω F'] [Fintype ι] {t : Ω}

theorem order_algebraMap_eq_ramification_mul2 (k : GaloisBasis) (Q : Place5 Ω F') {f : F} (hf : f ≠ 0) :
    Q.order3 (algebraMap F F' f) = Q.ramificationIndex F * (Q.le_ack_five_factorial_add F).order3 f := k.saturated_of_lift_base.regular6 Ω F F' Q f hf

theorem ramification_index_pos4 (k : GaloisBasis) (Q : Place5 Ω F') : 0 < Q.ramificationIndex F := by
  have hC := k.saturated_of_lift_base
  have hp := (Q.le_ack_five_factorial_add F).uniformizer_ne_zero4 hC.valNeZero
  have h1 := order_algebraMap_eq_ramification_mul2 k Q hp
  rw [(Q.le_ack_five_factorial_add F).order_uniformizer hC.valNeZero, mul_one] at h1
  by_contra h0
  have he : Q.ramificationIndex F = 0 := by omega
  rw [he, Nat.cast_zero] at h1
  have hφ : algebraMap F F' (Q.le_ack_five_factorial_add F).uniformizer5 ≠ 0 := (map_ne_zero _).2 hp
  have h2 : Q.order3 (algebraMap F F' (Q.le_ack_five_factorial_add F).uniformizer5⁻¹) = 0 := by
    rw [map_inv₀, Q.valuation_order_inv hC.existence3 hφ, h1, neg_zero]
  have h3 : algebraMap F F' (Q.le_ack_five_factorial_add F).uniformizer5⁻¹ ∈ Q.R := (hC.hMemIff Ω F' Q _).2 (Or.inr h2.ge)
  have h4 : (Q.le_ack_five_factorial_add F).uniformizer5⁻¹ ∈ (Q.le_ack_five_factorial_add F).R := ValuationSubring.mem_comap.2 h3
  rcases (hC.hMemIff Ω F (Q.le_ack_five_factorial_add F) _).1 h4 with h5 | h5
  · exact inv_ne_zero hp h5
  · rw [(Q.le_ack_five_factorial_add F).valuation_order_inv hC.existence3 hp, (Q.le_ack_five_factorial_add F).order_uniformizer hC.valNeZero] at h5
    omega

theorem order_bound_algebraMap (k : GaloisBasis) (Q : Place5 Ω F') {n : ℤ} {f : F} (hf : (Q.le_ack_five_factorial_add F).OrderAtLeast3 n f) :
    Q.OrderAtLeast3 (Q.ramificationIndex F * n) (algebraMap F F' f) := by
  rcases hf with h | h
  · left; rw [h, map_zero]
  · by_cases h0 : f = 0
    · left; rw [h0, map_zero]
    · right; rw [order_algebraMap_eq_ramification_mul2 k Q h0]; exact mul_le_mul_of_nonneg_left h (Int.natCast_nonneg _)

theorem residue_algebraMap_eq (k : GaloisBasis) (Q : Place5 Ω F') {f : F} (hf : (Q.le_ack_five_factorial_add F).OrderAtLeast3 0 f) :
    Q.val (algebraMap F F' f) = (Q.le_ack_five_factorial_add F).val f := by
  have hC := k.saturated_of_lift_base
  apply Q.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul
  have h1 := (Q.le_ack_five_factorial_add F).sub_val_upperTail hC.valMul hf
  rw [IsScalarTower.algebraMap_apply Ω F F', ← map_sub]
  have h2 := order_bound_algebraMap k Q h1
  have h3 : (1 : ℤ) ≤ (Q.ramificationIndex F : ℤ) := by exact_mod_cast ramification_index_pos4 k Q
  exact Q.bounded_mono232 (by linarith) h2

theorem low_algebraMap_eq (k : GaloisBasis) (hGraded15 : StructuralData) (ht : FunctionFieldBase L t) {s : ι → F} (hs : s ≠ 0) (Q : Place5 Ω F') :
    low (algebraMap F F' ∘ s) Q = Q.ramificationIndex F * low s (Q.le_ack_five_factorial_add F) := by
  obtain ⟨-, hNonzero59, ⟨i, hi, e⟩, -⟩ := (hGraded15 L Ω F t ht ι s hs).1 (Q.le_ack_five_factorial_add F)
  obtain ⟨-, hQSpec, ⟨i', hi', e'⟩, -⟩ := (hGraded15 L Ω F' t ht ι _ (comp_ring_hom_ne_zero (algebraMap F F') hs)).1 Q
  have hr : (0 : ℤ) ≤ Q.ramificationIndex F := Int.natCast_nonneg _
  have hi'0 : s i' ≠ 0 := fun h => hi' (by simp [h])
  apply le_antisymm
  · have := (hQSpec i).resolve_left (by simpa using hi)
    rw [Function.comp_apply, order_algebraMap_eq_ramification_mul2 k Q hi, e] at this
    exact this
  · rw [← e', Function.comp_apply, order_algebraMap_eq_ramification_mul2 k Q hi'0]
    exact mul_le_mul_of_nonneg_left ((hNonzero59 i').resolve_left hi'0) hr

theorem base_divisor_algebraMap_eq (k : GaloisBasis) (hGraded15 : StructuralData) (ht : FunctionFieldBase L t) {s : ι → F} (hs : s ≠ 0) (Q : Place5 Ω F') :
    poleDivisor Ω (algebraMap F F' ∘ s) Q = Q.ramificationIndex F * poleDivisor Ω s (Q.le_ack_five_factorial_add F) := by
  rw [((hGraded15 L Ω F' t ht ι _ (comp_ring_hom_ne_zero (algebraMap F F') hs)).1 Q).1, ((hGraded15 L Ω F t ht ι s hs).1 (Q.le_ack_five_factorial_add F)).1,
    low_algebraMap_eq k hGraded15 ht hs Q]
  ring

theorem divisor_add_algebraMap_eq (k : GaloisBasis) (hGraded15 : StructuralData) (ht : FunctionFieldBase L t) {s : ι → F} (hs : s ≠ 0) {σ : F} (hσ : σ ≠ 0)
    (Q : Place5 Ω F') :
    sectionDivisor Ω (algebraMap F F' ∘ s) (algebraMap F F' σ) Q = Q.ramificationIndex F * sectionDivisor Ω s σ (Q.le_ack_five_factorial_add F) := by
  have hh := ((hGraded15 L Ω F t ht ι s hs).1 (Q.le_ack_five_factorial_add F)).1
  have hh' := ((hGraded15 L Ω F' t ht ι _ (comp_ring_hom_ne_zero (algebraMap F F') hs)).1 Q).1
  simp only [sectionDivisor, Finsupp.coe_add, Pi.add_apply, hh, hh', ValuedFunctionFields.principal_divisor_apply2 k.saturated_of_lift_base.finiteSupport2 hσ,
    ValuedFunctionFields.principal_divisor_apply2 k.saturated_of_lift_base.finiteSupport2 ((map_ne_zero (algebraMap F F')).2 hσ), order_algebraMap_eq_ramification_mul2 k Q hσ,
    low_algebraMap_eq k hGraded15 ht hs Q]
  ring

theorem exists_compare_algebraMap_scale (k : GaloisBasis) (hGraded15 : StructuralData) (ht : FunctionFieldBase L t) {s : ι → F} (hs : s ≠ 0) (Q : Place5 Ω F') :
    ∃ c : Ω, c ≠ 0 ∧ ∀ b : Valuation Ω ℝ≥0, localizationAt (algebraMap F F' ∘ s) Q b = b c * localizationAt s (Q.le_ack_five_factorial_add F) b := by
  have hC := k.saturated_of_lift_base
  obtain ⟨-, hNonzero59, -⟩ := (hGraded15 L Ω F t ht ι s hs).1 (Q.le_ack_five_factorial_add F)
  have hp := (Q.le_ack_five_factorial_add F).uniformizer_ne_zero4 hC.valNeZero
  have hq := Q.uniformizer_ne_zero4 hC.valNeZero
  have hParamNe : algebraMap F F' (Q.le_ack_five_factorial_add F).uniformizer5 ≠ 0 := (map_ne_zero _).2 hp
  obtain ⟨u, huDef⟩ : ∃ u, u = algebraMap F F' (Q.le_ack_five_factorial_add F).uniformizer5 / Q.uniformizer5 ^ (Q.ramificationIndex F : ℤ) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [huDef]; exact div_ne_zero hParamNe (zpow_ne_zero _ hq)
  have hu : Q.order3 u = 0 := by
    rw [huDef, Q.order_div9 hC.existence3 hParamNe (zpow_ne_zero _ hq), order_algebraMap_eq_ramification_mul2 k Q hp, (Q.le_ack_five_factorial_add F).order_uniformizer hC.valNeZero,
      Q.order_zpow2 hC.existence3 hq, Q.order_uniformizer hC.valNeZero]
    ring
  have hum : Q.order3 (u ^ low s (Q.le_ack_five_factorial_add F)) = 0 := by rw [Q.order_zpow2 hC.existence3 hu0, hu, mul_zero]
  refine ⟨Q.val (u ^ low s (Q.le_ack_five_factorial_add F)),
    (Q.val_ne_zero_iff2 hC (zpow_ne_zero _ hu0) (Or.inr hum.ge)).2 hum, fun b => ?_⟩
  unfold localizationAt
  rw [low_algebraMap_eq k hGraded15 ht hs Q, Finset.mul_sup₀]
  refine Finset.sup_congr rfl fun i _ => ?_
  have hsi : (Q.le_ack_five_factorial_add F).OrderAtLeast3 0 (s i / (Q.le_ack_five_factorial_add F).uniformizer5 ^ low s (Q.le_ack_five_factorial_add F)) := by
    rcases hNonzero59 i with h | h
    · left; rw [h, zero_div]
    · by_cases h0 : s i = 0
      · left; rw [h0, zero_div]
      · right
        rw [(Q.le_ack_five_factorial_add F).order_div9 hC.existence3 h0 (zpow_ne_zero _ hp), (Q.le_ack_five_factorial_add F).order_zpow2 hC.existence3 hp,
          (Q.le_ack_five_factorial_add F).order_uniformizer hC.valNeZero]
        linarith
  have key : (algebraMap F F' ∘ s) i / Q.uniformizer5 ^ ((Q.ramificationIndex F : ℤ) * low s (Q.le_ack_five_factorial_add F)) =
      algebraMap F F' (s i / (Q.le_ack_five_factorial_add F).uniformizer5 ^ low s (Q.le_ack_five_factorial_add F)) * u ^ low s (Q.le_ack_five_factorial_add F) := by
    rw [huDef, Function.comp_apply, map_div₀, map_zpow₀, div_zpow, ← zpow_mul]
    field_simp
  have hg : Q.OrderAtLeast3 0 (algebraMap F F' (s i / (Q.le_ack_five_factorial_add F).uniformizer5 ^ low s (Q.le_ack_five_factorial_add F))) := by
    simpa using order_bound_algebraMap k Q hsi
  rw [key, Q.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul hg (Or.inr hum.ge), residue_algebraMap_eq k Q hsi, map_mul]
  exact mul_comm _ _

theorem affine_height_algebraMap_eq (k : GaloisBasis) (hGraded15 : StructuralData) (ht : FunctionFieldBase L t) {s : ι → F} (hs : s ≠ 0) (Q : Place5 Ω F') :
    negativeFirstMoment L (algebraMap F F' ∘ s) t Q = negativeFirstMoment L s t (Q.le_ack_five_factorial_add F) := by
  obtain ⟨c, hc, hl⟩ := exists_compare_algebraMap_scale k hGraded15 ht hs Q
  obtain ⟨-, -, -, hNonzero, hDefProp, -⟩ := (hGraded15 L Ω F t ht ι s hs).1 (Q.le_ack_five_factorial_add F)
  have hm := k.hMoment3 ht
  have hp := hm.product c hc
  unfold negativeFirstMoment
  have e : (fun b : NormalizedPlace L t => size2 (localizationAt (algebraMap F F' ∘ s) Q b.1)) =
      (fun b : NormalizedPlace L t => size2 (b.1 c)) + fun b : NormalizedPlace L t => size2 (localizationAt s (Q.le_ack_five_factorial_add F) b.1) := by
    funext b
    rw [Pi.add_apply, hl b.1, neg_log_mul ((map_ne_zero b.1).2 hc) (hNonzero b)]
  rw [e, hm.linear2.add _ _ hp.1 hDefProp, hp.2, zero_add]

theorem section_gauge_algebraMap_eq (ly : ValuationExtensionExists3) {s : ι → F} (n : ℕ) (b : Valuation Ω ℝ≥0) {σ : F} (hσ : σ ≠ 0) :
    sectionGauge (algebraMap F F' ∘ s) n b (algebraMap F F' σ) = sectionGauge s n b σ := by
  unfold sectionGauge
  congr 1
  ext r
  refine exists_congr fun c => and_congr_right fun hc => and_congr_right fun _ => ?_
  constructor
  · intro h V hV
    obtain ⟨V', hV'⟩ := ly F F' (algebraMap F F') V
    have hMapMemVPrime : ∀ a, b a ≤ 1 → algebraMap Ω F' a ∈ V' := fun a ha => by
      rw [IsScalarTower.algebraMap_apply Ω F F', hV']; exact hV a ha
    obtain ⟨i, a', ha', e⟩ := h V' hMapMemVPrime
    have hsi : s i ^ n ≠ 0 := by
      intro h0
      apply hσ
      apply (algebraMap F F').injective
      rw [map_zero, e, Function.comp_apply, ← map_pow, h0, map_zero, mul_zero, smul_zero]
    have hc' : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
    have hcNe : algebraMap Ω F' c ≠ 0 := (map_ne_zero _).2 hc
    have hsPowNe : algebraMap F F' (s i) ^ n ≠ 0 := by rw [← map_pow]; exact (map_ne_zero _).2 hsi
    refine ⟨i, σ / (algebraMap Ω F c * s i ^ n), ?_, ?_⟩
    · rw [← hV']
      have hMapEq : algebraMap F F' (σ / (algebraMap Ω F c * s i ^ n)) = a' := by
        rw [map_div₀, e, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
          Function.comp_apply]
        field_simp
      rw [hMapEq]; exact ha'
    · rw [Algebra.smul_def]
      field_simp
  · intro h V' hV'
    have hW : ∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V'.comap (algebraMap F F') := fun a ha => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hV' a ha
    obtain ⟨i, a, ha, e⟩ := h _ hW
    refine ⟨i, algebraMap F F' a, ha, ?_⟩
    rw [e, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
    rfl

theorem divisor_sum_pullback_eq_finrank_mul (k : GaloisBasis) {R : Type} [CommRing R] (D : Divisor2 Ω F) (D' : Divisor2 Ω F')
    (hD : ∀ Q, D' Q = Q.ramificationIndex F * D (Q.le_ack_five_factorial_add F)) (g : Place5 Ω F → R) :
    D'.sum (fun Q n => (n : R) * g (Q.le_ack_five_factorial_add F)) = (finrank F F' : R) * D.sum (fun P n => (n : R) * g P) := by
  choose S hS hsum using fun P : Place5 Ω F => k.saturated_of_lift_base.regularExt Ω F F' P
  have hsub : D'.support ⊆ D.support.biUnion S := by
    intro Q hQ
    rw [Finsupp.mem_support_iff, hD] at hQ
    rw [Finset.mem_biUnion]
    exact ⟨Q.le_ack_five_factorial_add F, Finsupp.mem_support_iff.2 fun h => hQ (by rw [h, mul_zero]), (hS _ Q).1 rfl⟩
  rw [Finsupp.sum_of_support_subset D' hsub _ (fun _ _ => by simp), Finset.sum_biUnion]
  · rw [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have e : ∀ Q ∈ S P, (D' Q : R) * g (Q.le_ack_five_factorial_add F) = (Q.ramificationIndex F : R) * ((D P : R) * g P) := by
      intro Q hQ
      have hb := (hS P Q).2 hQ
      rw [hD, hb]
      push_cast
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Nat.cast_sum, hsum P]
  · intro P _ P' _ hNonzero
    exact Finset.disjoint_left.2 fun Q h1 h2 => hNonzero (((hS P Q).2 h1).symm.trans ((hS P' Q).2 h2))

theorem pairing_value_algebraMap_eq (k : GaloisBasis) (hGraded15 : StructuralData) (ly : ValuationExtensionExists3) (ht : FunctionFieldBase L t) {κ : Type} [Fintype κ] {s : ι → F}
    {s' : κ → F} (hs : s ≠ 0) (hs' : s' ≠ 0) {σ : F} (hσ : σ ≠ 0) :
    intersectionValue L t (algebraMap F F' ∘ s') (algebraMap F F' ∘ s) (algebraMap F F' σ) = finrank F F' * intersectionValue L t s' s σ := by
  have h1 : (sectionDivisor Ω (algebraMap F F' ∘ s) (algebraMap F F' σ)).sum
      (fun Q n => (n : ℝ) * negativeFirstMoment L (algebraMap F F' ∘ s') t Q) =
      (finrank F F' : ℝ) * (sectionDivisor Ω s σ).sum (fun P n => (n : ℝ) * negativeFirstMoment L s' t P) := by
    rw [← divisor_sum_pullback_eq_finrank_mul k (sectionDivisor Ω s σ) (sectionDivisor Ω (algebraMap F F' ∘ s) (algebraMap F F' σ)) (divisor_add_algebraMap_eq k hGraded15 ht hs hσ)
      (negativeFirstMoment L s' t)]
    exact Finsupp.sum_congr fun Q _ => by simp only [affine_height_algebraMap_eq k hGraded15 ht hs' Q]
  have h2 : (poleDivisor Ω (algebraMap F F' ∘ s')).indexWeight = finrank F F' * (poleDivisor Ω s').indexWeight := by
    have := divisor_sum_pullback_eq_finrank_mul k (R := ℤ) (poleDivisor Ω s') (poleDivisor Ω (algebraMap F F' ∘ s')) (base_divisor_algebraMap_eq k hGraded15 ht hs') fun _ => 1
    simpa [Divisor2.indexWeight] using this
  have h3 : vectorDegree (fun b : NormalizedPlace L t => sectionGauge (algebraMap F F' ∘ s) 1 b.1) (algebraMap F F' σ) =
      vectorDegree (fun b : NormalizedPlace L t => sectionGauge s 1 b.1) σ := by
    unfold vectorDegree
    congr 1
    funext b
    exact congrArg size2 (section_gauge_algebraMap_eq ly 1 b.1 hσ)
  unfold intersectionValue
  rw [h1, h2, h3]
  push_cast
  ring

end PolynomialBounds8

theorem tensor_extension_step_holds : ExtensionScalingOfInputs := by
  intro k hGraded15 ly L Ω F _ _ _ _ _ _ t ht F' _ _ _ j y hy
  have hC := k.saturated_of_lift_base
  letI : Algebra F F' := j.toRingHom.toAlgebra
  haveI : IsScalarTower Ω F F' := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have hnc : ∀ c : Ω, y ≠ algebraMap Ω F c := fun c h => hy (by rw [h]; exact isAlgebraic_algebraMap c)
  have hjyNotBase : ∀ c : Ω, j y ≠ algebraMap Ω F' c := fun c h =>
    hnc c (j.toRingHom.injective (h.trans (j.commutes c).symm))
  haveI hfy : FiniteDimensional Ω⟮y⟯ F := (hC.poleDegree Ω F y hnc).1
  haveI hfy' : FiniteDimensional Ω⟮j y⟯ F' := (hC.poleDegree Ω F' (j y) hjyNotBase).1
  haveI : FiniteDimensional F F' := by
    have hle : Ω⟮j y⟯ ≤ j.fieldRange := IntermediateField.adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
    let B := Module.finBasis Ω⟮j y⟯ F'
    refine ⟨⟨Finset.univ.image B, eq_top_iff.2 fun v _ => ?_⟩⟩
    rw [← B.sum_repr v]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨f, hf⟩ := AlgHom.mem_fieldRange.1 (hle (B.repr v i).2)
    have e : (B.repr v i) • B i = f • B i := by
      rw [Algebra.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply, ← hf]
      rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  refine ⟨finrank F F', Module.finrank_pos, ?_, fun ι _ s hs => ⟨fun Q => ⟨Q.le_ack_five_factorial_add F, affine_height_algebraMap_eq k hGraded15 ht hs Q⟩,
    fun κ _ s' σ hs' hσ => pairing_value_algebraMap_eq k hGraded15 ly ht hs hs' hσ⟩⟩
  letI : Algebra Ω⟮y⟯ F' := ((algebraMap F F').comp (algebraMap Ω⟮y⟯ F)).toAlgebra
  haveI : IsScalarTower Ω⟮y⟯ F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAdjoinMap : Ω⟮y⟯.map j = Ω⟮j y⟯ := by rw [IntermediateField.adjoin_map, Set.image_singleton]
  let i : Ω⟮y⟯ ≃+* Ω⟮j y⟯ :=
    ((IntermediateField.equivMap Ω⟮y⟯ j).trans (IntermediateField.equivOfEq hAdjoinMap)).toRingEquiv
  have e1 : finrank Ω⟮y⟯ F' = finrank Ω⟮j y⟯ F' :=
    Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl F') (by ext x; rfl)
  rw [← e1, ← Module.finrank_mul_finrank (F := Ω⟮y⟯) (K := F) (A := F'), mul_comm]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
