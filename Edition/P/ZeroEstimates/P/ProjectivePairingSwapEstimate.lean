/- Reading edition
Bounds a scaled projective Gram pairing by a generic fiber approximation pairing and
explicit errors from local pairing increments, degree bounds, and norm estimates.
-/

module
public import P.ZeroEstimates.L.LocalPairingVersusGenericFiber

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem swap (s w : OnePoint K) (ε : ℝ≥0) {g o₁ o₂ β β' : ℝ} {z₀ n' y y' : M.F} {ζ ω : FrobeniusProjectiveFiltration p M}
    (hOpposite : Filtration2.IsOpposite z₀ n') (hk : Filtration2.CancelsOnSteps z₀ n' y)
    (hPairingLower3 : ε * norm2 y ^ 2 - g ≤ ProjectiveFiltration.localPairing s (z₀ ⊞₂ ε • y) ζ - ProjectiveFiltration.localPairing s z₀ ζ)
    (hζ : norm2 ζ ^ 2 ≤ norm2 y ^ 2 + o₁) (hω : ω.HasFiniteDegree2) (hβ : β ≤ ProjectiveFiltration.localPairing s z₀ ω - ω.degree4)
    (hDistLe32 : dist (ω.eval2 w) y' ≤ o₂) (hβ' : -β' ≤ pairing2 y' n') :
    ε * pairing2 ζ ω ≤ ε * pairing2 y' y + β' - β + o₂ * (norm2 z₀ + ε * norm2 y) +
      norm2 ω * √(ε ^ 2 * o₁ + 2 * ε * g) := by
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : M.F, z₁ = z₀ ⊞₂ ε • y := ⟨_, rfl⟩
  rw [← hz₁] at hPairingLower3
  have hε : (0 : ℝ) ≤ ε := ε.2
  have hdist : dist z₀ z₁ = ε * norm2 y := by rw [hz₁, dist_self_box, normOf_smul]
  have hDistComparison := ProjectiveFiltration.local_pairing_diff_lower_bound2 (ξ := ε • ζ) (η := ω) (s := s) (z := z₀) (z' := z₁)
  rw [ProjectiveFiltration.local_pairing_smul_right, ProjectiveFiltration.local_pairing_smul_right, normOf_smul, inner_smul_left2, hdist] at hDistComparison
  have hsq : (ε * norm2 y) ^ 2 + (ε * norm2 ζ) ^ 2 - 2 * (ε * ProjectiveFiltration.localPairing s z₁ ζ - ε * ProjectiveFiltration.localPairing s z₀ ζ) ≤
      ε ^ 2 * o₁ + 2 * ε * g := by
    have h1 := mul_le_mul_of_nonneg_left hζ (sq_nonneg (ε : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hPairingLower3 hε
    nlinarith
  have hSqrtMulLe := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (normOf_nonneg ω)
  have hDistLeOTwo := localPairing_sub_degree_le_fiber_gram p s w z₁ hω
  have ho₂ : 0 ≤ o₂ := dist_nonneg.trans hDistLe32
  have hfy : pairing2 (ω.eval2 w) z₁ - pairing2 y' z₁ ≤ norm2 z₁ * o₂ := by
    have h := inner_sub_le_norm_mul_dist z₁ (ω.eval2 w) y'
    rw [inner_comm z₁, inner_comm z₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left hDistLe32 (normOf_nonneg _))
  have hnz : norm2 z₁ ≤ norm2 z₀ + ε * norm2 y := by
    have hs := normOf_box_sq z₀ (ε • y)
    have hcs := (abs_le.mp (abs_inner_le_norm_mul_norm z₀ (ε • y))).2
    rw [← hz₁] at hs
    rw [normOf_smul] at hs hcs
    nlinarith [normOf_nonneg z₀, normOf_nonneg y, normOf_nonneg z₁, mul_nonneg hε (normOf_nonneg y)]
  have hfo : norm2 z₁ * o₂ ≤ o₂ * (norm2 z₀ + ε * norm2 y) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hnz ho₂
  have hBoxEqSmulY : z₁ ⊞₂ n' = ε • y := by
    rw [hz₁, box_comm z₀, Filtration2.IsOpposite.box_opposite_cancel hOpposite (Filtration2.IsOpposite.compatible_smul hOpposite hk ε)]
  have hBoxComparison := inner_box_left_of_compatible y' z₁ n'
  rw [hBoxEqSmulY, inner_smul_right2] at hBoxComparison
  have hc : √(ε ^ 2 * o₁ + 2 * ε * g) * norm2 ω = norm2 ω * √(ε ^ 2 * o₁ + 2 * ε * g) := mul_comm _ _
  linarith

end ZeroEstimates.Field.LowerBound
