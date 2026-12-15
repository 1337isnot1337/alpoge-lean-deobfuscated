/- Reading edition
Shows that a number field element is p-adically integral for all sufficiently large primes
p, and that a nonzero element is a p-adic unit for all large primes.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.F.FiniteGaloisRestrictionAndPowers
import P.AdditionalResults.I.IntegralPadicNormExponentCondition
import P.AdditionalResults.N.NormOneProductLemma
import P.AdditionalResults.A.AlgebraicNumberInertiaPredicates

namespace AbelianVarietyArithmetic.FiniteGaloisRestriction

open NormOneLemmas
variable {p : ℕ} [Fact p.Prime]

theorem norm_nat_cast_eq_padic (n : ℕ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends]; simp

theorem exists_bound_norm_le_one {M : Type} [Field M] [NumberField M] (z : M) :
    ∃ m, ∀ (q : ℕ) [Fact q.Prime], m < q → ∀ ι : M →+* PadicAlgCl q, ‖ι z‖ ≤ 1 := by
  obtain ⟨d, hd, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).2
    (Algebra.IsAlgebraic.isAlgebraic z)).exists_integral_multiple
  refine ⟨d.natAbs, fun q _ hq ι => ?_⟩
  have h1 : IsIntegral (Valued.v : Valuation (PadicAlgCl q) NNReal).integer (ι (d • z)) :=
    (map_isIntegral_int ι h).tower_top
  have h2 : ‖ι (d • z)‖₊ ≤ 1 := (Valuation.integer.integers _).mem_of_integral h1
  have h3 : ‖(d : PadicAlgCl q)‖ = 1 := by
    have : ‖(d.natAbs : PadicAlgCl q)‖ = 1 := by
      rw [norm_nat_cast_eq_padic, Padic.norm_natCast_eq_one_iff]
      exact Nat.coprime_of_lt_prime (by simpa using hd) hq Fact.out
    rcases Int.natAbs_eq d with e | e <;> rw [e] <;> simpa using this
  have h4 : ‖ι (d • z)‖ ≤ 1 := h2
  rwa [zsmul_eq_mul, map_mul, map_intCast, norm_mul, h3, one_mul] at h4

theorem exists_bound_isPadicUnit {M : Type} [Field M] [NumberField M] {z : M} (hz : z ≠ 0) :
    ∃ m, ∀ (q : ℕ) [Fact q.Prime], m < q → IsPadicUnit q z := by
  obtain ⟨a, ha⟩ := exists_bound_norm_le_one z
  obtain ⟨b, hb⟩ := exists_bound_norm_le_one z⁻¹
  refine ⟨a + b, fun q _ hq ι => norm_eq_one_of_mul_eq_one_left (ha q (by omega) ι) (hb q (by omega) ι) ?_⟩
  rw [← map_mul, mul_inv_cancel₀ hz, map_one, norm_one]

end AbelianVarietyArithmetic.FiniteGaloisRestriction
