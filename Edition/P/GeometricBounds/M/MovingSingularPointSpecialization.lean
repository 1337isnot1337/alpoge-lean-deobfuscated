/- Reading edition
Constructs a coefficient specialization moving a singular point of the universal plane
form and computes its effect on the discriminant, evaluations and partial derivatives.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.A.AlgebraicTaylorExpansionsOfTernaryForms
import P.GeometricBounds.H.HomogeneousChartLinearization
import P.GeometricBounds.P.PlaneDiscriminantAtChartSingularities
import P.GeometricBounds.U.UniversalSingularChartSetup

noncomputable section

open MvPolynomial

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights
open WeightBounds2 ChartLinearization ChartSingularDiscriminant UniversalSingularChart

namespace MovingSingularPoint

abbrev ExtendedUniversalRing : Type := MvPolynomial (Option UniversalVar) ℤ

def centeredUniversalForm (i : Fin 3) (δ : ℕ) : CoordDual ExtendedUniversalRing :=
  map (rename (some : UniversalVar → Option UniversalVar)).toRingHom (universalForm δ - homogenizedLinearApproximation i δ (universalForm δ) (chartPoint2 i))

def shiftedChartPoint (i : Fin 3) (u : Fin 3 → ℤ) : Fin 3 → ExtendedUniversalRing :=
  fun j => rename some (chartPoint2 i j) + X none * (u j : ExtendedUniversalRing)

def universalShiftExt (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) : UniversalCoeffRing →+* ExtendedUniversalRing :=
  eval₂Hom (Int.castRingHom ExtendedUniversalRing) (Sum.elim (fun j => X (some (Sum.inl j)))
    fun m => rename some (universalShift i δ (X (Sum.inr m))) - (homogenizedLinearApproximation i δ (centeredUniversalForm i δ) (shiftedChartPoint i u)).coeff m)

private lemma map_eval_eq_eval_map2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : MvPolynomial (Fin 3) R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]

private lemma coeff_universal_form (δ : ℕ) (m : Fin 3 →₀ ℕ) :
    (universalForm δ).coeff m = if m ∈ Finset.finsuppAntidiag Finset.univ δ then X (Sum.inr m) else 0 := by
  simp [universalForm, coeff_monomial]

private lemma coeff_eq_zero_of_not_mem_antidiag {A : Type} [CommRing A] {δ : ℕ} {p : MvPolynomial (Fin 3) A}
    (hp : p.IsHomogeneous δ) {m : Fin 3 →₀ ℕ} (hm : m ∉ Finset.finsuppAntidiag Finset.univ δ) :
    p.coeff m = 0 := by
  apply hp.coeff_eq_zero
  intro h
  apply hm
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, by simp⟩
  rw [← h, Finsupp.degree_eq_sum]

private lemma specialization_chart_coordinates (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) :
    (universalShiftExt i δ u : UniversalCoeffRing → ExtendedUniversalRing) ∘ chartPoint2 i = fun j => rename some (chartPoint2 i j) := by
  funext j
  by_cases h : j = i <;> simp [chartPoint2, h, universalShiftExt]

private lemma shiftedChartPoint_eq_one {i : Fin 3} {u : Fin 3 → ℤ} (hu : u i = 0) : shiftedChartPoint i u i = 1 := by
  simp [shiftedChartPoint, chartPoint2, hu]

private lemma shiftedChartPoint_eq_add_smul (i : Fin 3) (u : Fin 3 → ℤ) :
    shiftedChartPoint i u = (fun j => rename some (chartPoint2 i j)) + (X none : ExtendedUniversalRing) • fun j => (u j : ExtendedUniversalRing) := by
  funext j
  simp [shiftedChartPoint]

private lemma centered_form_eval_eq_zero (i : Fin 3) (δ : ℕ) :
    eval (fun j => rename some (chartPoint2 i j)) (centeredUniversalForm i δ) = 0 := by
  have h := map_eval_eq_eval_map2 (rename (some : UniversalVar → Option UniversalVar)).toRingHom (chartPoint2 i)
    (universalForm δ - homogenizedLinearApproximation i δ (universalForm δ) (chartPoint2 i))
  rw [eval_sub_initialPart_eq_zero δ (universalForm δ) (by simp [chartPoint2]), map_zero] at h
  exact h.symm

private lemma centered_form_partial_eval_eq_zero {i k : Fin 3} (δ : ℕ) (hk : k ≠ i) :
    eval (fun j => rename some (chartPoint2 i j)) (pderiv k (centeredUniversalForm i δ)) = 0 := by
  have h := map_eval_eq_eval_map2 (rename (some : UniversalVar → Option UniversalVar)).toRingHom (chartPoint2 i)
    (pderiv k (universalForm δ - homogenizedLinearApproximation i δ (universalForm δ) (chartPoint2 i)))
  rw [eval_pderiv_sub_initialPart_eq_zero δ (universalForm δ) (by simp [chartPoint2]) hk, map_zero, ← pderiv_map] at h
  exact h.symm

private lemma centered_form_homogeneous (i : Fin 3) {δ : ℕ} (hδ : 1 ≤ δ) : (centeredUniversalForm i δ).IsHomogeneous δ :=
  ((universalForm_isHomogeneous δ).sub (initialPart_isHomogeneous i _ _ hδ)).map _

theorem map_universal_form_eq_centered_sub {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (u : Fin 3 → ℤ) :
    map (universalShiftExt i δ u) (universalForm δ) =
      centeredUniversalForm i δ - homogenizedLinearApproximation i δ (centeredUniversalForm i δ) (shiftedChartPoint i u) := by
  ext m
  have hB : (centeredUniversalForm i δ).coeff m = rename some ((universalForm δ).coeff m -
      (homogenizedLinearApproximation i δ (universalForm δ) (chartPoint2 i)).coeff m) := by
    simp [centeredUniversalForm, coeff_map]
  rw [coeff_map, coeff_sub, hB, coeff_universal_form]
  split_ifs with hm
  · simp [universalShiftExt, universalShift]
  · rw [coeff_eq_zero_of_not_mem_antidiag (initialPart_isHomogeneous _ _ _ hδ) hm,
      coeff_eq_zero_of_not_mem_antidiag (initialPart_isHomogeneous _ _ _ hδ) hm]
    simp

theorem specialization_discriminant_eq_zero {i : Fin 3} {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ)
    (hΔ : IsPlaneDiscriminant δ Δ) {u : Fin 3 → ℤ} (hu : u i = 0) : universalShiftExt i δ u (coeffInvariant Δ (universalForm δ)) = 0 := by
  rw [← value_map3, map_universal_form_eq_centered_sub hδ]
  exact discriminant_zero_of_chart_singular hΔ _ (shiftedChartPoint i u) i
    ((centered_form_homogeneous i hδ).sub (initialPart_isHomogeneous i _ _ hδ)) (shiftedChartPoint_eq_one hu)
    (eval_sub_initialPart_eq_zero δ _ (shiftedChartPoint_eq_one hu)) fun k hk => eval_pderiv_sub_initialPart_eq_zero δ _ (shiftedChartPoint_eq_one hu) hk

private lemma shifted_eval_mem_parameter_ideal {i : Fin 3} (u : Fin 3 → ℤ) (p : CoordDual ExtendedUniversalRing)
    (hp : eval (fun j => rename some (chartPoint2 i j)) p = 0) :
    eval (shiftedChartPoint i u) p ∈ Ideal.span {(X none : ExtendedUniversalRing)} := by
  have h := eval_add_smul_sub_mem_span p (fun j => rename some (chartPoint2 i j)) (fun j => (u j : ExtendedUniversalRing)) (X none)
  rwa [← shiftedChartPoint_eq_add_smul, hp, sub_zero] at h

theorem specialization_sub_mem_parameter_ideal (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) (p : UniversalCoeffRing) :
    universalShiftExt i δ u p - rename some (universalShift i δ p) ∈ Ideal.span {(X none : ExtendedUniversalRing)} := by
  set J : Ideal ExtendedUniversalRing := Ideal.span {(X none : ExtendedUniversalRing)}
  have hcoeff : ∀ m, (homogenizedLinearApproximation i δ (centeredUniversalForm i δ) (shiftedChartPoint i u)).coeff m ∈ J := by
    intro m
    rw [homogenizedLinearApproximation, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simp only [MvPolynomial.coeff_C_mul]
    refine J.add_mem (J.mul_mem_right _ (shifted_eval_mem_parameter_ideal u _ (centered_form_eval_eq_zero i δ)))
      (J.sum_mem fun j hj => J.mul_mem_right _ (shifted_eval_mem_parameter_ideal u _ ?_))
    exact centered_form_partial_eval_eq_zero δ (by simpa using hj)
  have key : (Ideal.Quotient.mk J).comp (universalShiftExt i δ u) =
      (Ideal.Quotient.mk J).comp (((rename (some : UniversalVar → Option UniversalVar)).toRingHom).comp (universalShift i δ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (j | m)
      · simp [universalShiftExt, universalShift]
      · simp only [RingHom.comp_apply]
        rw [Ideal.Quotient.eq]
        simpa [universalShiftExt, universalShift] using J.neg_mem (hcoeff m)
  have := congrArg (fun f => f p) key
  simp only [RingHom.comp_apply] at this
  rw [← Ideal.Quotient.eq]
  simpa using this

theorem specialization_eval_universal_form {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) {u : Fin 3 → ℤ} (hu : u i = 0) :
    universalShiftExt i δ u (eval (chartPoint2 i) (universalForm δ)) = - eval (shiftedChartPoint i u) (centeredUniversalForm i δ) +
      X none * ∑ j, (u j : ExtendedUniversalRing) * eval (shiftedChartPoint i u) (pderiv j (centeredUniversalForm i δ)) := by
  rw [map_eval_eq_eval_map2, specialization_chart_coordinates, map_universal_form_eq_centered_sub hδ, map_sub, centered_form_eval_eq_zero, eval_initialPart,
    ← Finset.sum_compl_add_sum {i}]
  simp only [Finset.sum_singleton, hu, Int.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  have h1 : rename some (chartPoint2 i i) = (1 : ExtendedUniversalRing) := by simp [chartPoint2]
  rw [h1, one_pow, mul_one]
  have h2 : ∀ j, rename some (chartPoint2 i j) - shiftedChartPoint i u j * 1 = -(X none * (u j : ExtendedUniversalRing)) := by
    intro j; simp [shiftedChartPoint]
  simp only [one_pow, one_mul, h2]
  rw [zero_sub, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem specialization_eval_partial {i k : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (u : Fin 3 → ℤ) (hk : k ≠ i) :
    universalShiftExt i δ u (eval (chartPoint2 i) (pderiv k (universalForm δ))) =
      - eval (shiftedChartPoint i u) (pderiv k (centeredUniversalForm i δ)) := by
  rw [map_eval_eq_eval_map2, specialization_chart_coordinates, ← pderiv_map, map_universal_form_eq_centered_sub hδ, map_sub, map_sub,
    centered_form_partial_eval_eq_zero δ hk, eval_pderiv_initialPart δ _ _ _ hk]
  simp [chartPoint2]

end MovingSingularPoint

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
