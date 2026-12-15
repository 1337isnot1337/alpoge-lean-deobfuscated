/- Reading edition
Defines the period pair with periods μ and μτ for nonzero complex μ, proving linear
independence by reducing to the standard pair 1 and τ.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

noncomputable def scaledPeriodPair4 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair where
  ω₁ := μ
  ω₂ := μ * τ
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h' : s • (1 : ℂ) + t • (τ : ℂ) = 0 := by
      have hm : μ * (s • (1 : ℂ) + t • (τ : ℂ)) = 0 := by
        rw [← h]
        simp only [Complex.real_smul]
        ring
      exact (mul_eq_zero.1 hm).resolve_left hμ
    exact LinearIndependent.pair_iff.1 (periodPairOf τ).indep s t h'

end ArithmeticResults
