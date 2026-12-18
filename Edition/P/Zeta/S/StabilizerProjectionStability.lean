/- Reading edition
`fixed_point_sq_dist_le` bounds `dist ρ t ^ 2` by `20 * ε * (m + norm2 t + 1)`. It assumes
`Invariant2 Z ρ`. It assumes `dist (stabilizerProj Z x) t ≤ ε`. It assumes `dist x ρ ≤ m + 4 * ε`.
It assumes `norm2 t ^ 2 + m ^ 2 - 2 * ε * m ≤ norm2 x ^ 2`. It also assumes `0 ≤ ε`, `ε ≤ 1 / 2`,
and `0 ≤ m`.
-/

module

public import P.Zeta.S.StackedFamilyDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.StabilizerProjectionStability

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.GradedFlag.StackedFamilyDefinitions

variable {w : ZeroEstimates.Setup2}

theorem fixed_point_sq_dist_le {P : Nat.Primes} {Γ : Type} {Z : SampleDomain → Γ} {x t ρ : (w.A.res P).M.F} (hρ : Invariant2 Z ρ)
    {ε m : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hm : 0 ≤ m) (hp : dist (stabilizerProj Z x) t ≤ ε)
    (hx : dist x ρ ≤ m + 4 * ε) (hxn : norm2 t ^ 2 + m ^ 2 - 2 * ε * m ≤ norm2 x ^ 2) :
    dist ρ t ^ 2 ≤ 20 * ε * (m + norm2 t + 1) := by
  have hc := stabilizer_fixed_closed_subcone (X := (w.A.res P).M.F) Z
  obtain ⟨-, -, -, -, h5⟩ := subcone_projection_estimates hc.1 hc.2 x
  have key := h5 ρ hρ
  have hProjEq : stabilizerProj Z x = CompleteCATZeroSpace.proj {y | Invariant2 Z y} x := rfl
  rw [← hProjEq, show pairing2 x ρ = (norm2 x ^ 2 + norm2 ρ ^ 2 - dist x ρ ^ 2) / 2 from rfl] at key
  set p := stabilizerProj Z x with hPEq9
  have hpn : norm2 p ≤ norm2 t + ε := by
    have := dist_triangle p t 0
    simp only [norm2] at *
    linarith
  have hpn0 : 0 ≤ norm2 p := dist_nonneg
  have hNormNonneg : 0 ≤ norm2 t := dist_nonneg
  have hDistNonneg : 0 ≤ dist x ρ := dist_nonneg
  have hDistSqLe : dist x ρ ^ 2 ≤ (m + 4 * ε) ^ 2 := pow_le_pow_left₀ hDistNonneg hx 2
  have hp2 : norm2 p ^ 2 ≤ (norm2 t + ε) ^ 2 := pow_le_pow_left₀ hpn0 hpn 2
  have ha : dist ρ p ^ 2 ≤ 2 * ε * norm2 t + 10 * ε * m + 17 * ε ^ 2 := by nlinarith
  have hTriangle := dist_triangle ρ p t
  have hDistPTNonneg : 0 ≤ dist p t := dist_nonneg
  have ha0 : 0 ≤ dist ρ p := dist_nonneg
  have hsq : dist ρ t ^ 2 ≤ 2 * dist ρ p ^ 2 + 2 * ε ^ 2 := by
    have h1 : dist ρ t ^ 2 ≤ (dist ρ p + dist p t) ^ 2 := pow_le_pow_left₀ dist_nonneg hTriangle 2
    nlinarith [sq_nonneg (dist ρ p - dist p t)]
  nlinarith

end ZetaTheory.GradedFlag.StabilizerProjectionStability
