/- Reading edition
P.M11891 · A vector of functions close to a single Taylor term

Let g(u) be a finite vector of functions, with the maximum norm. The predicate P marks the
components that are Taylor-dominated at ζ with data (μ, κ, ρ). The unmarked ones are assumed to
vanish at u. Let Tₗ be the vector of l-th Taylor coefficients at ζ, with 0 in the unmarked
places (`maskedTaylorCoeff`, source lines 15–24), and let d = |u − ζ|.

Assume ρ, η > 0, κ, L ≥ 1, 0 < d ≤ ρ/2, μ ≤ Lη/2 and 4κd ≤ ηρ. Suppose that for some
k ≤ μ, the size ‖T_k‖dᵏ is at least L times ‖Tₗ‖dˡ for every other l ≤ μ. Then
‖g(u) − (u − ζ)ᵏT_k‖ ≤ η‖T_k‖dᵏ (lines 47–126). The error has two parts, each at most half of
this bound. The other μ terms contribute at most μ/L of the main term, and μ ≤ Lη/2 is a
hypothesis (lines 60–63 and 105–116). By P.M54433 the remainder of each marked component is at
most 2κ(d/ρ) times one of the kept terms, and 4κd ≤ ηρ makes this factor at most η/2
(lines 71–104).

When T_k ≠ 0, dividing by (u − ζ)ᵏ and by ‖T_k‖ gives a constant vector up to an error η.
P.M98662 uses this near the points of a finite set of zeros, with L = 2(μ + 1)/η.
-/

import Mathlib
import P.AdditionalResults.T.TaylorDominanceStatements
import P.AdditionalResults.C.CauchyTaylorFoundations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.DiskCovering

open Metric

noncomputable section

open Classical in
def maskedTaylorCoeff {K : Type} (g : ℂ → K → ℂ) (P : K → Prop) (l : ℕ) (ζ : ℂ) : K → ℂ :=
  fun α => if P α then taylorCoeff l (fun z => g z α) ζ else 0

theorem maskedTaylorCoeff_of_pos {K : Type} (g : ℂ → K → ℂ) (P : K → Prop) (l : ℕ) (ζ : ℂ) (α : K) (h : P α) :
    maskedTaylorCoeff g P l ζ α = taylorCoeff l (fun z => g z α) ζ := by
  simp [maskedTaylorCoeff, h]

theorem maskedTaylorCoeff_of_neg {K : Type} (g : ℂ → K → ℂ) (P : K → Prop) (l : ℕ) (ζ : ℂ) (α : K)
    (h : ¬ P α) : maskedTaylorCoeff g P l ζ α = 0 := by
  simp [maskedTaylorCoeff, h]

theorem exp_nat_mul_log (n : ℕ) {d : ℝ} (hd : 0 < d) :
    Real.exp (((n : ℤ) : ℝ) * Real.log d) = d ^ n := by
  rw [Int.cast_natCast, Real.exp_nat_mul, Real.exp_log hd]

theorem double_lower_threshold_le (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : doubleLowerThreshold μ κ ≤ 1 / (16 * κ) := by
  unfold doubleLowerThreshold
  have hOneLeEightPow : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

theorem sig_pos (μ : ℕ) : 0 < sig μ := by
  unfold sig
  positivity

theorem sig_le_half (μ : ℕ) : sig μ ≤ 1 / 2 := by
  unfold sig
  have h1 : (1 : ℝ) ≤ (4 * ((μ : ℝ) + 1)) ^ (3 * (μ + 1) ^ 2) :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) μ; linarith)
  have h2 := inv_le_one_of_one_le₀ h1
  linarith

theorem dominant_term_approx {K : Type} [Fintype K] (g : ℂ → K → ℂ) (P : K → Prop) (μ : ℕ) (κ ρ L η : ℝ)
    (ζ u : ℂ) (k : Fin (μ + 1)) (hρ : 0 < ρ) (hη : 0 < η) (hL : 1 ≤ L)
    (hLμ : (μ : ℝ) ≤ L * (η / 2)) (hDistPos2 : 0 < ‖u - ζ‖) (hRho5 : ‖u - ζ‖ ≤ ρ / 2)
    (hDistSmall : 4 * κ * ‖u - ζ‖ ≤ η * ρ) (hκ : 1 ≤ κ)
    (hAnalytic26 : ∀ α, P α → IsTaylorDominated μ κ ρ (fun z => g z α) ζ) (hz : ∀ α, ¬ P α → g u α = 0)
    (hdom : ∀ l : Fin (μ + 1), l ≠ k →
      L * ‖maskedTaylorCoeff g P l ζ‖ * ‖u - ζ‖ ^ (l : ℕ) ≤ ‖maskedTaylorCoeff g P k ζ‖ * ‖u - ζ‖ ^ (k : ℕ)) :
    ‖g u - (u - ζ) ^ (k : ℕ) • maskedTaylorCoeff g P k ζ‖ ≤ η * (‖maskedTaylorCoeff g P k ζ‖ * ‖u - ζ‖ ^ (k : ℕ)) := by
  set d := ‖u - ζ‖ with hd
  set T : ℕ → K → ℂ := fun l => maskedTaylorCoeff g P l ζ with hT
  set B := ‖T k‖ * d ^ (k : ℕ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hLPos : 0 < L := by linarith
  have hle : ∀ l : Fin (μ + 1), l ≠ k → ‖T l‖ * d ^ (l : ℕ) ≤ B / L := by
    intro l hl
    rw [le_div_iff₀ hLPos]
    linarith [hdom l hl]
  have hmax : ∀ l : Fin (μ + 1), ‖T l‖ * d ^ (l : ℕ) ≤ B := by
    intro l
    by_cases hl : l = k
    · rw [hl]
    · have := hdom l hl
      have h0 : 0 ≤ ‖T l‖ * d ^ (l : ℕ) := by positivity
      nlinarith
  have hfac : 2 * κ * (d / ρ) ≤ η / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hρ]
    linarith
  have hPointwiseRemainder : ∀ α, ‖g u α - ∑ j : Fin (μ + 1), (u - ζ) ^ (j : ℕ) * T j α‖ ≤ η / 2 * B := by
    intro α
    by_cases hP : P α
    · obtain ⟨l, hl, hRemainderBound⟩ := dominated_remainder_estimate μ κ ρ (fun z => g z α) ζ hρ (hAnalytic26 α hP) u hRho5
      have hsum : ∑ j : Fin (μ + 1), (u - ζ) ^ (j : ℕ) * T j α =
          ∑ j ∈ Finset.range (μ + 1), taylorCoeff j (fun z => g z α) ζ * (u - ζ) ^ j := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => taylorCoeff j (fun z => g z α) ζ * (u - ζ) ^ j)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hT]
        simp only
        rw [maskedTaylorCoeff_of_pos g P j ζ α hP, mul_comm]
      rw [hsum]
      have hCoeffNormLe : ‖taylorCoeff l (fun z => g z α) ζ‖ ≤ ‖T l‖ := by
        rw [hT]
        simp only
        rw [← maskedTaylorCoeff_of_pos g P l ζ α hP]
        exact norm_le_pi_norm (maskedTaylorCoeff g P l ζ) α
      have hm := hmax ⟨l, Nat.lt_succ_of_le hl⟩
      simp only at hm
      have hFactorNonneg : 0 ≤ 2 * κ * (d / ρ) := by positivity
      calc _ ≤ 2 * κ * (d / ρ) * (‖taylorCoeff l (fun z => g z α) ζ‖ * d ^ l) := hRemainderBound
        _ ≤ 2 * κ * (d / ρ) * B := by
            apply mul_le_mul_of_nonneg_left _ hFactorNonneg
            exact (mul_le_mul_of_nonneg_right hCoeffNormLe (by positivity)).trans hm
        _ ≤ η / 2 * B := mul_le_mul_of_nonneg_right hfac hB0
    · have h0 : ∀ j : Fin (μ + 1), T j α = 0 := fun j => maskedTaylorCoeff_of_neg g P j ζ α hP
      simp only [h0, mul_zero, Finset.sum_const_zero, sub_zero, hz α hP, norm_zero]
      positivity
  have hRemainderNorm : ‖g u - ∑ j : Fin (μ + 1), (u - ζ) ^ (j : ℕ) • T j‖ ≤ η / 2 * B := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hPointwiseRemainder α
  have hOtherTermsBound : ‖∑ j ∈ Finset.univ.erase k, (u - ζ) ^ (j : ℕ) • T j‖ ≤ η / 2 * B := by
    calc _ ≤ ∑ j ∈ Finset.univ.erase k, ‖(u - ζ) ^ (j : ℕ) • T j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, B / L := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_smul, norm_pow, mul_comm]
          exact hle j (Finset.ne_of_mem_erase hj)
      _ = (μ : ℝ) * (B / L) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          simp
      _ ≤ (L * (η / 2)) * (B / L) := mul_le_mul_of_nonneg_right hLμ (by positivity)
      _ = η / 2 * B := by field_simp
  have hsplit : g u - (u - ζ) ^ (k : ℕ) • T k =
      (g u - ∑ j : Fin (μ + 1), (u - ζ) ^ (j : ℕ) • T j) +
        ∑ j ∈ Finset.univ.erase k, (u - ζ) ^ (j : ℕ) • T j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j : Fin (μ + 1) => (u - ζ) ^ (j : ℕ) • T j)
      (Finset.mem_univ k)]
    abel
  calc ‖g u - (u - ζ) ^ (k : ℕ) • T k‖ ≤ η / 2 * B + η / 2 * B := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add hRemainderNorm hOtherTermsBound)
    _ = η * B := by ring

end

end ModularUnlikelyIntersections.A.DiskCovering
