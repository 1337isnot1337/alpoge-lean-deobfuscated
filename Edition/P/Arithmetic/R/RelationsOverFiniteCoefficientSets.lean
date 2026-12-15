/- Reading edition
Defines coefficientwise maps on multivariate polynomials, proves additivity and a right
multiplication rule, and uses Noetherianity of the relation ideal to show relations
descend over finitely generated coefficient fields.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace relations_defined_over_finite

open MvPolynomial

variable {L : Type} [Field L] {N : ℕ}

def mapAdditiveCoeffs2 (ψ : L →+ L) (P : MvPolynomial (Fin N) L) : MvPolynomial (Fin N) L :=
  ∑ d ∈ P.support, monomial d (ψ (P.coeff d))

theorem coeff_map_additive_coeffs2 (ψ : L →+ L) (P : MvPolynomial (Fin N) L) (d : Fin N →₀ ℕ) :
    (mapAdditiveCoeffs2 ψ P).coeff d = ψ (P.coeff d) := by
  classical
  simp only [mapAdditiveCoeffs2, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  by_cases h : P.coeff d = 0 <;> simp [h]

theorem map_coefficients_sum (ψ : L →+ L) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) L) :
    mapAdditiveCoeffs2 ψ (∑ i ∈ s, f i) = ∑ i ∈ s, mapAdditiveCoeffs2 ψ (f i) := by
  ext d
  simp only [coeff_map_additive_coeffs2, coeff_sum, map_sum]

theorem map_coefficients_mul_right (ψ : L →+ L) (S : Set L) (hψ : ∀ c a, a ∈ S → ψ (c * a) = ψ c * a)
    (P g : MvPolynomial (Fin N) L) (hg : ∀ d, g.coeff d ∈ S) :
    mapAdditiveCoeffs2 ψ (P * g) = mapAdditiveCoeffs2 ψ P * g := by
  ext d
  rw [coeff_map_additive_coeffs2, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [coeff_map_additive_coeffs2, hψ _ _ (hg _)]

end relations_defined_over_finite

theorem relations_defined_over_finite : RelationsDefinedOverFinite := by
  intro L K _ _ _ N x
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian
    (RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin N) L →ₐ[L] K))
  refine ⟨s.biUnion fun g => g.support.image g.coeff, ?_⟩
  intro F _ _ hA φ G G' hG' hG
  let ψ : L →+ L := (algebraMap F L).toAddMonoidHom.comp φ.toAddMonoidHom
  have hψ : ∀ c a, a ∈ Set.range (algebraMap F L) → ψ (c * a) = ψ c * a := by
    rintro c _ ⟨a, rfl⟩
    have h1 : c * algebraMap F L a = a • c := by rw [Algebra.smul_def, mul_comm]
    simp only [ψ, AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe, h1, map_smul, smul_eq_mul, map_mul]
    ring
  have hMapEq : MvPolynomial.map (algebraMap F L) G' = relations_defined_over_finite.mapAdditiveCoeffs2 ψ G := by
    ext d
    rw [MvPolynomial.coeff_map, relations_defined_over_finite.coeff_map_additive_coeffs2, hG']
    rfl
  have hmem : G ∈ Submodule.span (MvPolynomial (Fin N) L) (s : Set _) := by
    rw [hs]; exact (RingHom.mem_ker).2 hG
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hmem
  rw [hMapEq, ← hc, relations_defined_over_finite.map_coefficients_sum, map_sum]
  refine Finset.sum_eq_zero fun g hg => ?_
  have hCoeffRange : ∀ d, g.coeff d ∈ Set.range (algebraMap F L) := by
    intro d
    by_cases h0 : g.coeff d = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    · exact hA _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image.2
        ⟨d, (MvPolynomial.mem_support_iff).2 h0, rfl⟩⟩)
  have hg0 : MvPolynomial.aeval x g = 0 := by
    have h : g ∈ Submodule.span (MvPolynomial (Fin N) L) (s : Set _) := Submodule.subset_span hg
    rw [hs] at h
    exact (RingHom.mem_ker).1 h
  rw [smul_eq_mul, relations_defined_over_finite.map_coefficients_mul_right ψ _ hψ _ _ hCoeffRange, map_mul, hg0, mul_zero]

end ArithmeticCore.PluriformRegularity
