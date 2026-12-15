/- Reading edition
Proves that evaluating all degree-D monomials at x has height at most D·h(x), using unit
monomial coefficients and a homogeneous evaluation bound.
-/

import P.Arithmetic.H.HomogeneousHeightLowerBoundSetup
import P.Vojta.H.HeightsUnderPolynomialMaps

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.MapsToProj

open NumberField Height MvPolynomial Module

namespace HomogeneousMonomialHeightBound

theorem degree_of_mem_degreeExponents {q D : ℕ} {μ : Fin q →₀ ℕ} (h : μ ∈ degreeExponents3 q D) : μ.degree = D := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
  rw [Finsupp.degree_eq_sum]
  simpa using Finset.Nat.mem_antidiagonalTuple.mp ht

theorem monomial_coeff_abs_sum_le_one {σ : Type*} (μ : σ →₀ ℕ) :
    ∑ s ∈ (monomial μ (1 : ℤ)).support, |((monomial μ (1 : ℤ)).coeff s : ℝ)| ≤ 1 := by
  classical
  simp [support_monomial]

theorem monomial_family_height_bound_eq_one (F : Type) [Field F] [NumberField F] (q D : ℕ) :
    max (mulHeightBound fun μ : degreeExponents3 q D => monomial μ.1 (1 : F)) 1 = 1 := by
  refine le_antisymm ?_ (le_max_right _ _)
  have h := ArithmeticCore.V.Bounded2.max_mul_height_bound_le_pow_finrank (F := F)
    (fun μ : degreeExponents3 q D => monomial μ.1 (1 : ℤ)) le_rfl fun μ => monomial_coeff_abs_sum_le_one μ.1
  simpa [map_monomial] using h

end HomogeneousMonomialHeightBound

theorem monomial_eval_height_le : HomogeneousMonomialHeightBound := by
  intro F _ _ q D x
  have hhom : ∀ μ : degreeExponents3 q D, (monomial μ.1 (1 : F)).IsHomogeneous D :=
    fun μ => isHomogeneous_monomial _ (HomogeneousMonomialHeightBound.degree_of_mem_degreeExponents μ.2)
  have key := logHeight_eval_le hhom x
  rw [HomogeneousMonomialHeightBound.monomial_family_height_bound_eq_one, Real.log_one, zero_add] at key
  exact key

end ArithmeticCore.WeightedCopyFamily.MapsToProj
