/- Reading edition
Bounds the squared distance from a support fiber limit to a target point using a
projective filtration score lower bound, norm excess, boundary perturbation, and
generic-fiber approximation error.
-/

module
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace LocalModels

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem dist_supportFiberLimit_sq_le (N : Finset (OnePoint K)) (z z' : OnePoint K → TriBits M) {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2)
    (s : OnePoint K) (x : TriBits M) {D δ ε ε' : ℝ} (hD : D ≤ ProjectiveFiltration.filtrationScore N z' ξ) (hn : norm2 ξ ^ 2 ≤ D + ε)
    (hz : ∀ v ∈ N, dist (z v) (z' v) ≤ δ) (hx : dist (ξ.eval2 s) x ≤ ε') :
    dist (supportFiberLimit p N z s) x ^ 2 ≤
      2 * (norm2 (projectiveLimit p N z) ^ 2 - D) + 2 * ε + 4 * N.card * δ * norm2 ξ + 2 * ε' ^ 2 := by
  have hs := (projective_limit_condition p N z).twice_score_sub_norm_sq_le hξ
  have hNormXiNonneg : 0 ≤ norm2 ξ := normOf_nonneg ξ
  have hScoreSubErrorLe : ProjectiveFiltration.filtrationScore N z' ξ - N.card * δ * norm2 ξ ≤ ProjectiveFiltration.filtrationScore N z ξ := by
    unfold ProjectiveFiltration.filtrationScore
    have hsum : ∑ v ∈ N, ProjectiveFiltration.localPairing v (z' v) ξ - ∑ v ∈ N, ProjectiveFiltration.localPairing v (z v) ξ ≤ ∑ _v ∈ N, δ * norm2 ξ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v hVMem => ?_
      have h1 := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (ξ := ξ) (s := v) (z := z' v) (z' := z v)
      have h2 : dist (z' v) (z v) ≤ δ := by rw [dist_comm]; exact hz v hVMem
      nlinarith [dist_nonneg (x := z' v) (y := z v)]
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    nlinarith
  have hLimitDistLe : dist (supportFiberLimit p N z s) x ≤ dist (projectiveLimit p N z) ξ + ε' := by
    rw [← generic_fiber_projective_limit p N z s]
    calc dist ((projectiveLimit p N z).eval2 s) x ≤ dist ((projectiveLimit p N z).eval2 s) (ξ.eval2 s) + dist (ξ.eval2 s) x := dist_triangle _ _ _
      _ ≤ dist (projectiveLimit p N z) ξ + ε' := add_le_add (ProjectiveFiltration.dist_genericFiber_le _ _ _) hx
  have hLimitDistNonneg : 0 ≤ dist (supportFiberLimit p N z s) x := dist_nonneg
  have hsq : dist (supportFiberLimit p N z s) x ^ 2 ≤ (dist (projectiveLimit p N z) ξ + ε') ^ 2 := pow_le_pow_left₀ hLimitDistNonneg hLimitDistLe 2
  have hcomm : dist ξ (projectiveLimit p N z) = dist (projectiveLimit p N z) ξ := dist_comm _ _
  rw [hcomm] at hs
  nlinarith [sq_nonneg (dist (projectiveLimit p N z) ξ - ε')]

end ZeroEstimates
