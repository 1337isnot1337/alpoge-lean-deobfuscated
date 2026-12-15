/- Reading edition
Shows that the first coordinate generators of a standard curve separate points and that,
for distinct points, an explicit linear polynomial in the shift coefficients is nonzero,
giving generic point separation.
-/

import P.GeometricBounds.P.PresentationStepStatements
import P.GeometricBounds.F.FiniteCodimensionFiltrationDecomposition
import P.GeometricBounds.N.NormalizationConductorSupport

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
open Genus2 (SaturatedFiltration)
open LaurentBasics (IsNormalization shift conductorSupport)

private def generatorElem {g : ℕ} (C : SaturatedFiltration ℂ g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

private theorem rank_quotient_equalizer_eq_one {A : Type} [CommRing A] [Algebra ℂ A] {x x' : A →ₐ[ℂ] ℂ}
    (h : x ≠ x') : Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (AlgHom.equalizer x x')) = (1 : ℕ) := by
  have hEqualizerSpan : Subalgebra.toSubmodule (AlgHom.equalizer x x') =
      LinearMap.ker (x.toLinearMap - x'.toLinearMap) := by
    ext y
    simp [sub_eq_zero]
  have hNonzero : x.toLinearMap - x'.toLinearMap ≠ 0 := fun e =>
    h (AlgHom.toLinearMap_injective (sub_eq_zero.1 e))
  rw [hEqualizerSpan, (LinearMap.quotKerEquivOfSurjective _ (LinearMap.surjective hNonzero)).rank_eq]
  simp

private theorem alg_hom_eq_of_eq_on_coordinates (cl : LaurentBasics.StandardFiltrationSpan) (hGap9 : LaurentBasics.GenusGapProperties) {g k : ℕ} {C : SaturatedFiltration ℂ g}
    (hC : C.IsStandard) (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ}
    (h : ∀ j : Fin k, x (generatorElem C j) = x' (generatorElem C j)) : x = x' := by
  by_contra hNonzero
  refine hNonzero (AlgHom.ext fun y => ?_)
  obtain ⟨y', hy', a, e⟩ := LaurentBasics.exists_mem_add_sum_basis cl hGap9 hC _ (rank_quotient_equalizer_eq_one hNonzero) (k := k)
    (by omega) (by omega) y
  have e' : y = y' + ∑ j, a j • generatorElem C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, LaurentBasics.coe_smul4, generatorElem] using e)
  simp only [e', map_add, map_sum, map_smul, h, (AlgHom.mem_equalizer _ _ _).1 hy']

private def separationPolynomial {g : ℕ} (C : SaturatedFiltration ℂ g) (k : ℕ) (x x' : C.ring →ₐ[ℂ] ℂ) : MvPolynomial (Fin k) ℂ :=
  MvPolynomial.C (x (generatorElem C k) - x' (generatorElem C k)) +
    ∑ j : Fin k, MvPolynomial.C (x (generatorElem C j) - x' (generatorElem C j)) * MvPolynomial.X j

private theorem eval_separationPolynomial {g k : ℕ} {C : SaturatedFiltration ℂ g} (x x' : C.ring →ₐ[ℂ] ℂ) (a : Fin k → ℂ) :
    MvPolynomial.eval a (separationPolynomial C k x x') = x (generatorElem C k) - x' (generatorElem C k) +
      ∑ j : Fin k, (x (generatorElem C j) - x' (generatorElem C j)) * a j := by
  simp only [separationPolynomial, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem separationPolynomial_ne_zero (cl : LaurentBasics.StandardFiltrationSpan) (hGap9 : LaurentBasics.GenusGapProperties) {g k : ℕ} {C : SaturatedFiltration ℂ g}
    (hC : C.IsStandard) (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ} (h : x ≠ x') :
    separationPolynomial C k x x' ≠ 0 := fun e =>
  h (alg_hom_eq_of_eq_on_coordinates cl hGap9 hC hk fun j => by
    have h0 := eval_separationPolynomial x x' (0 : Fin k → ℂ)
    have h1 := eval_separationPolynomial x x' (Pi.single j 1 : Fin k → ℂ)
    rw [e, map_zero] at h0 h1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
    exact sub_eq_zero.1 (Eq.symm (by simpa [← h0, Pi.single_apply] using h1)))

theorem separating_parameters_of_field_inputs : StepBoundImplication := by
  classical
  intro e g k C hC hk
  refine ⟨fun x x' h => alg_hom_eq_of_eq_on_coordinates e.coordinateData3 e.coordinates3 hC hk fun j => h j _ rfl, fun B Z hB hZ => ?_⟩
  have hfin : (conductorSupport C.ring B ∪ Z).Finite :=
    (LaurentBasics.conductorSupport_finite e.coordinates3 e.equationData e.equations2 (e.coordinates3.1 g C hC) hB).union hZ
  refine ⟨∏ p ∈ hfin.toFinset.offDiag, separationPolynomial C k p.1 p.2, Finset.prod_ne_zero_iff.2 fun p hp =>
    separationPolynomial_ne_zero e.coordinateData3 e.coordinates3 hC hk (Finset.mem_offDiag.1 hp).2.2,
    fun a φ hQ hφ x hx x' hx' hxx => ?_⟩
  by_contra hNonzero
  rw [map_prod] at hQ
  refine Finset.prod_ne_zero_iff.1 hQ (x, x')
    (Finset.mem_offDiag.2 ⟨hfin.mem_toFinset.2 hx, hfin.mem_toFinset.2 hx', hNonzero⟩) ?_
  have e' : φ = generatorElem C k + ∑ j, a j • generatorElem C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, LaurentBasics.coe_smul4, generatorElem, shift]
      using hφ)
  simp only [e', map_add, map_sum, map_smul, smul_eq_mul] at hxx
  simp only [eval_separationPolynomial, mul_comm _ (a _), mul_sub, Finset.sum_sub_distrib]
  linear_combination hxx

end ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
