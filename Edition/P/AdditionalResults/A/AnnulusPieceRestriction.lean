/- Reading edition
Proves that points in a dyadic annulus around a nearest zero, inside the small ball of a
dominated family, can be covered by about 100 σ⁻² r⁻² pieces of controlled approximation.
-/

import Mathlib
import P.AdditionalResults.T.TaylorDominanceStatements
import P.AdditionalResults.R.RestrictionCoverCombinators
import P.AdditionalResults.Z.ZeroFreeDoublingEstimate
import P.AdditionalResults.G.GridCellDiameterBounds
import P.AdditionalResults.D.DominantTaylorTermApproximation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.DiskCovering

open Metric

theorem restricts_on_annulus_piece {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)]
    (c : ∀ a, ℂ → J a → ℂ) (P : ∀ a, J a → Prop) (μ : ℕ) (κ ρ r η h : ℝ) (zeta7 ζ : ℂ)
    (UniformDedekindZetaZeroFreeRegion : Finset ℂ) (nearestPoint : ℂ → ℂ) (U : Set ℂ) (hρ : 0 < ρ) (hθ : 0 < doubleLowerThreshold μ κ)
    (hTheta8 : doubleLowerThreshold μ κ ≤ 1 / 16) (hr : 0 < r) (hRLe19 : r ≤ 1 / 4) (hη : 0 < η) (hh : 0 < h)
    (hLocalEstimate5 : ∀ a α, P a α → ∀ z ∈ ball zeta7 (doubleLowerThreshold μ κ * ρ), IsTaylorDominated μ κ ρ (fun z => c a z α) z)
    (hVanish38 : ∀ a α, ¬ P a α → ∀ z ∈ ball zeta7 (3 * ρ), c a z α = 0)
    (hExists11 : ∀ a, ∃ α, P a α)
    (hZeroSet : ∀ a α z, P a α → z ∈ ball zeta7 (doubleLowerThreshold μ κ * ρ) → c a z α = 0 → z ∈ UniformDedekindZetaZeroFreeRegion)
    (hLocalBound13 : ∀ u, ∀ z ∈ UniformDedekindZetaZeroFreeRegion, ‖u - nearestPoint u‖ ≤ ‖u - z‖)
    (hU : ∀ u ∈ U, u ∈ ball zeta7 (doubleLowerThreshold μ κ * ρ / 2) ∧ nearestPoint u = ζ ∧ h ≤ ‖u - ζ‖ ∧
      ‖u - ζ‖ < 2 * h ∧ ‖u - ζ‖ < doubleLowerThreshold μ κ * ρ / 2) :
    RestrictsWithDiagonal c r η U (100 / sig μ ^ 2 * r⁻¹ ^ 2) := by
  have hSigAux := sig_pos μ
  have hσ2 := sig_le_half μ
  set θ := doubleLowerThreshold μ κ with hThetaDef
  have hMainEst := derivation_descent ι J c c U ζ h (sig μ) r η hh hSigAux hr hη.le ?_ ?_ ?_
  · refine restricts_mono c r η hMainEst le_rfl ?_
    have hRSigLeOne : r * sig μ ≤ 1 := by nlinarith
    have hrSigmaPos : 0 < r * sig μ := mul_pos hr hSigAux
    have h1 : 8 / (r * sig μ) + 2 ≤ 10 / (r * sig μ) := by
      have : 2 ≤ 2 / (r * sig μ) := by
        rw [le_div_iff₀ hrSigmaPos]
        linarith
      have e : 10 / (r * sig μ) = 8 / (r * sig μ) + 2 / (r * sig μ) := by ring
      linarith
    calc (8 / (r * sig μ) + 2) ^ 2 ≤ (10 / (r * sig μ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = 100 / sig μ ^ 2 * r⁻¹ ^ 2 := by
          field_simp
          ring
  · intro u hu
    obtain ⟨-, hPos52, -, h2, -⟩ := hU u hu
    rw [mem_ball, dist_eq_norm]
    exact h2
  · intro u0 hu0 a
    obtain ⟨hB, hPos52, hU0Prop, -, hd⟩ := hU u0 hu0
    have hSigHLe : sig μ * h ≤ h := by nlinarith
    have hBallSubset3 : ball u0 h ⊆ ball zeta7 (θ * ρ) := by
      intro z hz
      rw [mem_ball] at hz hB ⊢
      have := dist_triangle z u0 zeta7
      linarith
    have hBallSubset : ball zeta7 (θ * ρ) ⊆ ball zeta7 (3 * ρ) := ball_subset_ball (by nlinarith)
    have huMemBall : u0 ∈ ball zeta7 (θ * ρ) := ball_subset_ball (by nlinarith) hB
    have hCoeffNeZero : ∀ α, P a α → ∀ z ∈ ball u0 h, c a z α ≠ 0 := by
      intro α hP z hz h0
      have hZInBall := hZeroSet a α z hP (hBallSubset3 hz) h0
      have h1 := hLocalBound13 u0 z hZInBall
      rw [hPos52] at h1
      rw [mem_ball, dist_comm, dist_eq_norm] at hz
      linarith
    refine ⟨?_, ?_, ?_⟩
    · refine differentiableOn_pi.2 fun α => ?_
      by_cases hP : P a α
      · exact (hLocalEstimate5 a α hP u0 huMemBall).2.1.mono (ball_subset_ball (by nlinarith))
      · refine (differentiableOn_const (0 : ℂ)).congr fun z hz => ?_
        exact hVanish38 a α hP z (hBallSubset (hBallSubset3 (ball_subset_ball hSigHLe hz)))
    · obtain ⟨α, hP⟩ := hExists11 a
      exact fun h0 => hCoeffNeZero α hP u0 (mem_ball_self hh) (congrFun h0 α)
    · intro z hz
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      by_cases hP : P a α
      · refine (transcendence_derivations μ κ ρ (fun z => c a z α) u0 h hρ (hLocalEstimate5 a α hP u0 huMemBall) hh
          (by nlinarith) (hCoeffNeZero α hP) z hz).trans ?_
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (c a u0) α) (by norm_num)
      · rw [hVanish38 a α hP z (hBallSubset (hBallSubset3 (ball_subset_ball hSigHLe hz))), norm_zero]
        positivity
  · intro u _ u0 _ a
    exact ⟨1, by simpa using mul_nonneg hη.le (norm_nonneg (c a u0))⟩

end ModularUnlikelyIntersections.A.DiskCovering
