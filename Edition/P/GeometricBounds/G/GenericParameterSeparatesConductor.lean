/- Reading edition
Proves that for a generic choice of shift coefficients, outside a nonzero polynomial's
zero set, the resulting parameter separates characters supported on the conductor, using
that the first basis elements determine characters.
-/

import P.GeometricBounds.F.FiniteCodimensionFiltrationDecomposition
import P.GeometricBounds.N.NormalizationConductorSupport

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

private def fElem {g : ℕ} (C : SaturatedFiltration ℂ g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

private theorem rank_quotient_equalizer_eq_one {A : Type} [CommRing A] [Algebra ℂ A] {x x' : A →ₐ[ℂ] ℂ} (h : x ≠ x') :
    Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (AlgHom.equalizer x x')) = (1 : ℕ) := by
  have hEqualizerKer : Subalgebra.toSubmodule (AlgHom.equalizer x x') = LinearMap.ker (x.toLinearMap - x'.toLinearMap) := by
    ext y
    simp [sub_eq_zero]
  have hNonzero : x.toLinearMap - x'.toLinearMap ≠ 0 := fun e => h (AlgHom.toLinearMap_injective (sub_eq_zero.1 e))
  rw [hEqualizerKer, (LinearMap.quotKerEquivOfSurjective _ (LinearMap.surjective hNonzero)).rank_eq]
  simp

private theorem eq_of_eq_on_basis (cl : StandardFiltrationSpan) (hGap9 : GenusGapProperties) {g k : ℕ} {C : SaturatedFiltration ℂ g} (hC : C.IsStandard)
    (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ} (h : ∀ j : Fin k, x (fElem C j) = x' (fElem C j)) :
    x = x' := by
  by_contra hNonzero
  refine hNonzero (AlgHom.ext fun y => ?_)
  obtain ⟨y', hy', a, e⟩ := exists_mem_add_sum_basis cl hGap9 hC _ (rank_quotient_equalizer_eq_one hNonzero) (k := k) (by omega)
    (by omega) y
  have e' : y = y' + ∑ j, a j • fElem C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, coe_smul4, fElem] using e)
  simp only [e', map_add, map_sum, map_smul, h, (AlgHom.mem_equalizer _ _ _).1 hy']

private def separatingPolynomial2 {g : ℕ} (C : SaturatedFiltration ℂ g) (k : ℕ) (x x' : C.ring →ₐ[ℂ] ℂ) : MvPolynomial (Fin k) ℂ :=
  MvPolynomial.C (x (fElem C k) - x' (fElem C k)) +
    ∑ j : Fin k, MvPolynomial.C (x (fElem C j) - x' (fElem C j)) * MvPolynomial.X j

private theorem eval_separatingPolynomial {g k : ℕ} {C : SaturatedFiltration ℂ g} (x x' : C.ring →ₐ[ℂ] ℂ) (a : Fin k → ℂ) :
    MvPolynomial.eval a (separatingPolynomial2 C k x x') = x (fElem C k) - x' (fElem C k) +
      ∑ j : Fin k, (x (fElem C j) - x' (fElem C j)) * a j := by
  simp only [separatingPolynomial2, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem separatingPolynomial_ne_zero (cl : StandardFiltrationSpan) (hGap9 : GenusGapProperties) {g k : ℕ} {C : SaturatedFiltration ℂ g} (hC : C.IsStandard)
    (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ} (h : x ≠ x') : separatingPolynomial2 C k x x' ≠ 0 := fun e =>
  h (eq_of_eq_on_basis cl hGap9 hC hk fun j => by
    have h0 := eval_separatingPolynomial x x' (0 : Fin k → ℂ)
    have h1 := eval_separatingPolynomial x x' (Pi.single j 1 : Fin k → ℂ)
    rw [e, map_zero] at h0 h1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
    exact sub_eq_zero.1 (Eq.symm (by simpa [← h0, Pi.single_apply] using h1)))

theorem stepBoundImplication_holds : StepBoundImplication := by
  classical
  intro cl hGap9 fl dl g k C B hC hB hk
  have hfin := conductorSupport_finite hGap9 fl dl (hGap9.1 g C hC) hB
  refine ⟨∏ p ∈ hfin.toFinset.offDiag, separatingPolynomial2 C k p.1 p.2, Finset.prod_ne_zero_iff.2 fun p hp =>
    separatingPolynomial_ne_zero cl hGap9 hC hk (Finset.mem_offDiag.1 hp).2.2, fun a φ hQ hφ x hx x' hx' e => ?_⟩
  by_contra hNonzero
  rw [map_prod] at hQ
  refine Finset.prod_ne_zero_iff.1 hQ (x, x')
    (Finset.mem_offDiag.2 ⟨hfin.mem_toFinset.2 hx, hfin.mem_toFinset.2 hx', hNonzero⟩) ?_
  have e' : φ = fElem C k + ∑ j, a j • fElem C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, coe_smul4, fElem, shift] using hφ)
  simp only [e', map_add, map_sum, map_smul, smul_eq_mul] at e
  simp only [eval_separatingPolynomial, mul_comm _ (a _), mul_sub, Finset.sum_sub_distrib]
  linear_combination e

end ArithmeticCore.MilnorWood2.LaurentBasics
