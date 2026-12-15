/- Reading edition
Constructs, for every level N ≥ 1, a rational polynomial in two variables of degree at
most 2N⁴ whose complex zeros are exactly the pairs of j-values related by a level-N
isogeny.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly
import P.AdditionalResults.M.ModularPolynomialHeightBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations

theorem modular_polynomial_exists : ExistsFrobFrameOperator := by
  obtain ⟨κ, -, h⟩ := ModularZilberPink.Bounds23.exists_modular_polynomial
  intro N hN
  obtain ⟨a, d, D, -, -, -, -, h5⟩ := h N hN
  refine ⟨∑ p ∈ Finset.range (N ^ 4 + 1) ×ˢ Finset.range (N ^ 4 + 1),
    MvPolynomial.monomial (Finsupp.single 0 p.2 + Finsupp.single 1 p.1) (a p : ℚ), ?_, fun x y => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun p hp =>
      (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have hSumLe : p.2 + p.1 ≤ 2 * N ^ 4 := by omega
    simpa [Fin.sum_univ_two] using hSumLe
  · rw [← h5, map_sum]
    refine Eq.congr_left (Finset.sum_congr rfl fun p _ => ?_)
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp [Fin.prod_univ_two, mul_assoc]

end EffectiveModularRelations
