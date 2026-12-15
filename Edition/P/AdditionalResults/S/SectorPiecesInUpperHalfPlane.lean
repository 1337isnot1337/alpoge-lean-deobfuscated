/- Reading edition
Shows e^{2πiu} lies in the unit disc for u in the upper half plane, sector pieces stay in
the upper half plane, and j is invariant under coordinatewise SL2(ℤ) action.
-/

import Mathlib
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.P.SectorCovers

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem norm_expTwoPiI_lt_one {u : ℂ} (hu : u ∈ upperHalf) : ‖expTwoPiI u‖ < 1 := by
  rw [norm_expTwoPiI2, ← Real.exp_zero]
  have h : 0 < u.im := hu
  exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])

theorem exp_two_pi_i_mem_unit_ball2 {u : ℂ} (hu : u ∈ upperHalf) : expTwoPiI u ∈ ball (0 : ℂ) 1 := by
  simpa [mem_ball, dist_zero_right] using norm_expTwoPiI_lt_one hu

theorem lower_bound_le_beta_im {n : ℕ} (P : UpperHalfPlaneParametrization n) {u : ℂ} (hu : u ∈ upperHalf) (k : Fin n) :
    P.hyPos ≤ (P.β u k).im := by
  have h1 := P.hBoundSpec k (expTwoPiI u) (exp_two_pi_i_mem_unit_ball2 hu)
  have h2 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hu)
  simp only [UpperHalfPlaneParametrization.β, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, add_zero]
  linarith

theorem sector_mem_upper {n : ℕ} (P : UpperHalfPlaneParametrization n) {u : ℂ} (hu : u ∈ upperHalf) (k : Fin n) : P.β u k ∈ upperHalf :=
  lt_of_lt_of_le P.hBoundPos (lower_bound_le_beta_im P hu k)

theorem changeCoordinates_eq_smul (γ : SL(2, ℤ)) (τ : ℍ) : mobius_action γ (τ : ℂ) = ((γ • τ : ℍ) : ℂ) := by
  rw [coe_specialLinearGroup_apply]
  simp [mobius_action]

theorem jComplex_mobius_invariant (hJ1 : JInvariantProperties) (γ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ upperHalf) : jComplex (mobius_action γ w) = jComplex w := by
  let τ : ℍ := ⟨w, hw⟩
  have hτ : (τ : ℂ) = w := rfl
  have h := changeCoordinates_eq_smul γ τ
  rw [hτ] at h
  rw [h, jComplex_coe, (hJ1.2.1 γ τ).1, ← jComplex_coe, hτ]

theorem jMap_arithmeticAction (hJ1 : JInvariantProperties) {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : ∀ k, z k ∈ upperHalf) :
    jMap (act2 γ z) = jMap z := by
  funext k
  exact jComplex_mobius_invariant hJ1 (γ k) (hz k)

end ModularUnlikelyIntersections.P.SectorCovers
