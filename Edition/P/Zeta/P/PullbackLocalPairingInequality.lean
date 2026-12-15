/- Reading edition
Shows that the local pairing at a point after pulling back along a coprime pair dominates
the vanishing order times the original local pairing at the image point, with the vector
scaled by that order.
-/

module
public import P.Zeta.G.GradedPullbackByPolynomialPair
public import P.Zeta.O.OriginReductionForLocalPairing
public import P.Zeta.O.OriginPairingAverage

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ZetaTheory.WeightedSupport2
open AuxiliaryTheory AuxiliaryTheory.LocalModels AuxiliaryTheory.PrimeCoordinates MetricCone

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {F G : K[X]} {𝔟 : SaturatedFamily M}

theorem localPairing_pullbackSaturated_ge (hFG : IsCoprime F G) (hδ : 1 ≤ pairDegree F G) (hFamily14 : 𝔟.HasFiniteDegree) (s : OnePoint K) (z : M.F) :
    (projectiveVanishingOrder s (pairDegree F G) (targetPolynomial (projectivePairEval F G s) F G) : ℝ) * 𝔟.localPairing (chartMatrix (projectivePairEval F G s)) z ≤
      (pullbackSaturated F G (pairDegree F G) 𝔟).localPairing (chartMatrix s)
        ((projectiveVanishingOrder s (pairDegree F G) (targetPolynomial (projectivePairEval F G s) F G) : ℝ≥0) • z) := by
  exact OriginReduction.localPairing_bound_of_origin
    (fun _ _ _ hFG hδ hFamily14 hψ z => OriginPairingAverage.localPairing_bound_at_origin hFG hδ hFamily14 hψ z) hFG hδ hFamily14 s z

end ZetaTheory.WeightedSupport2
