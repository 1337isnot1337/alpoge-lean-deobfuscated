/- Reading edition
Uses share kernel bounds to continue a logarithmically weighted Frobenius share series to
Re w > 1/2 after subtracting its prescribed pole at one.
-/

module

public import P.ZeroEstimates.G.GaloisShareKernelHypothesis
public import P.ZeroEstimates.S.SharePrimeSeriesHolomorphicExtension
public import P.ZeroEstimates.S.SplitPrimesLogDensityAndDyadicBound
public import P.ZeroEstimates.F.FrobeniusSharesAndSplittingCounts
public import P.ZeroEstimates.H.HolomorphicHalfPlaneGluing

@[expose] public section

namespace ZeroEstimates.FieldBounds

open NumberField

theorem frobenius_share_sum_sub_pole_extension (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → shareKernelBound (frobeniusShare L) (splitPrimes L) δ)
    (c : L ≃ₐ[ℚ] L) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (frobeniusShare L c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1) := by
  refine exists_extension_re_gt_half fun δ hδ hDeltaLt => ?_
  exact exists_holomorphic_share_prime_series (frobeniusShare_isShare L) (isLogDenseModuli_splitPrimes L) hδ hDeltaLt.le
    (h δ hδ hDeltaLt) c

end ZeroEstimates.FieldBounds
