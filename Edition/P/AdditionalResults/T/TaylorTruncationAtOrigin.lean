/- Reading edition
Shows linear combinations of holomorphic functions on the unit disk are determined by
finitely many Taylor coefficients with a uniform remainder bound, yielding the q-expansion
truncation estimate.
-/

import Mathlib
import P.AdditionalResults.Q.QExpansionTruncationSetup
import P.AdditionalResults.C.CauchyTaylorFoundations
import P.AdditionalResults.U.UniformTaylorDominanceByCompactness
import P.AdditionalResults.E.ExponentialPolynomialVanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.StripDominance

open Complex Metric

theorem exists_taylor_truncation {N : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ (K : ℕ) (K0 : ℝ), 1 ≤ K0 ∧ ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, ModularUnlikelyIntersections.taylorCoeff l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖ModularUnlikelyIntersections.taylorCoeff l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), ModularUnlikelyIntersections.taylorCoeff k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1) := by
  obtain ⟨auxWitness, boundConst, hA⟩ := ModularUnlikelyIntersections.A.uniform_bound_on_compact N g (ball 0 1) {0} (1 / 2) isOpen_ball
    (isConnected_ball one_pos) hg isCompact_singleton (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact ball_subset_ball (by norm_num))
  refine ⟨auxWitness, max boundConst 1, le_max_right _ _, fun c => ⟨?_, ?_⟩⟩
  · intro h0 q hq
    by_contra hNonzero
    obtain ⟨-, -, l, hl, hlBound, -⟩ := hA c ⟨q, hq, hNonzero⟩ 0 rfl
    exact hlBound (h0 l hl)
  · intro M hM hBound q hq
    set φ : ℂ → ℂ := fun q => ∑ j, c j * g j q with hφ
    have hdiff : DifferentiableOn ℂ φ (ball 0 1) := ModularUnlikelyIntersections.A.UniformDominance.differentiableOn_lin_comb g _ hg c
    have hK1 : 0 ≤ max boundConst 1 := le_trans zero_le_one (le_max_right _ _)
    have hPhiBound : ∀ t ∈ closedBall (0 : ℂ) (1 / 2), ‖φ t‖ ≤ max boundConst 1 * M := by
      intro t ht
      have hTMemBall : t ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) ht
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, φ u ≠ 0
      · obtain ⟨-, -, l, hl, -, hsup⟩ := hA c hz 0 rfl
        have h1 : (1 / 2 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : 0 ≤ (1 / 2 : ℝ) ^ l := by positivity
        calc ‖φ t‖ ≤ boundConst * ‖ModularUnlikelyIntersections.taylorCoeff l φ 0‖ * (1 / 2) ^ l := hsup t ht
          _ ≤ max boundConst 1 * M * 1 :=
            mul_le_mul (mul_le_mul (le_max_left _ _) (hBound l hl) (norm_nonneg _) hK1) h1 h2
              (mul_nonneg hK1 hM)
          _ = max boundConst 1 * M := mul_one _
      · push_neg at hz
        rw [hz t hTMemBall, norm_zero]
        exact mul_nonneg hK1 hM
    have hdc : DiffContOnCl ℂ φ (ball 0 (1 / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num)]
      exact hdiff.mono (closedBall_subset_ball (by norm_num))
    have h := ModularUnlikelyIntersections.A.taylor_remainder_estimate φ 0 (1 / 2) (max boundConst 1 * M) (by norm_num) hdc hPhiBound (auxWitness + 1) q
      (by rw [sub_zero]; linarith)
    have e : ‖q - 0‖ / (1 / 2 : ℝ) = 2 * ‖q‖ := by rw [sub_zero]; ring
    simp only [sub_zero] at h
    rw [← e, sub_zero]
    exact h

end ModularUnlikelyIntersections.A.StripDominance

namespace ModularUnlikelyIntersections.A

open Complex Metric ModularUnlikelyIntersections.A.StripDominance

theorem q_expansion_truncation : ModularUnlikelyIntersections.A.QExpansionTruncation := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := exists_taylor_truncation g hg
  refine ⟨K, (δ + 1) * (2 * K0 * 2 ^ (K + 1)), by positivity, fun w => ⟨?_, ?_⟩⟩
  · intro u hu
    set M := ‖taylorCoeffMatrix K g w‖ with hM
    have hhead : truncatedExponentialPolynomial K g w u = ∑ i : Fin (δ + 1),
        u ^ (i : ℕ) * ∑ k ∈ Finset.range (K + 1), taylorCoeff k (coeffCombination g w i) 0 * expTwoPiI u ^ k := by
      simp only [truncatedExponentialPolynomial, truncatedQExpansion, taylorCoeffMatrix, expTwoPiI_nat_mul2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => taylorCoeff k (coeffCombination g w i) 0 * expTwoPiI u ^ k), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have hDiffSum : polyQCombination g w u - truncatedExponentialPolynomial K g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) *
        (coeffCombination g w i (expTwoPiI u) - ∑ k ∈ Finset.range (K + 1), taylorCoeff k (coeffCombination g w i) 0 * expTwoPiI u ^ k) := by
      rw [polyQCombination_eq_sum, hhead, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hi : ∀ i : Fin (δ + 1), ‖u ^ (i : ℕ) *
        (coeffCombination g w i (expTwoPiI u) - ∑ k ∈ Finset.range (K + 1), taylorCoeff k (coeffCombination g w i) 0 * expTwoPiI u ^ k)‖ ≤
        2 * K0 * 2 ^ (K + 1) * M * ‖expTwoPiI u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
      intro i
      have hc : ∀ l ≤ K, ‖taylorCoeff l (fun q => ∑ j, w i j * g j q) 0‖ ≤ M := by
        intro l hl
        have h1 : ‖taylorCoeffMatrix K g w ⟨l, by omega⟩ i‖ ≤ ‖taylorCoeffMatrix K g w ⟨l, by omega⟩‖ := norm_le_pi_norm _ i
        have h2 : ‖taylorCoeffMatrix K g w ⟨l, by omega⟩‖ ≤ M := norm_le_pi_norm _ _
        exact le_trans h1 h2
      have hr := (hS (w i)).2 M (norm_nonneg _) hc (expTwoPiI u) hu
      have hu1 : ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ δ := by
        calc ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ (i : ℕ) := by gcongr; linarith
          _ ≤ (1 + ‖u‖) ^ δ := pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by omega)
      rw [norm_mul, norm_pow]
      calc ‖u‖ ^ (i : ℕ) * ‖coeffCombination g w i (expTwoPiI u) -
            ∑ k ∈ Finset.range (K + 1), taylorCoeff k (coeffCombination g w i) 0 * expTwoPiI u ^ k‖
          ≤ (1 + ‖u‖) ^ δ * (2 * (K0 * M) * (2 * ‖expTwoPiI u‖) ^ (K + 1)) :=
            mul_le_mul hu1 hr (norm_nonneg _) (by positivity)
        _ = 2 * K0 * 2 ^ (K + 1) * M * ‖expTwoPiI u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by ring
    rw [hDiffSum]
    calc ‖∑ i : Fin (δ + 1), u ^ (i : ℕ) *
          (coeffCombination g w i (expTwoPiI u) - ∑ k ∈ Finset.range (K + 1), taylorCoeff k (coeffCombination g w i) 0 * expTwoPiI u ^ k)‖
        ≤ ∑ i : Fin (δ + 1), 2 * K0 * 2 ^ (K + 1) * M * ‖expTwoPiI u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => hi i))
      _ = (δ + 1) * (2 * K0 * 2 ^ (K + 1)) * M * ‖expTwoPiI u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  · rintro ⟨u, hu, hfu⟩ he
    apply hfu
    rw [polyQCombination_eq_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have h0 : ∀ l ≤ K, taylorCoeff l (fun q => ∑ j, w i j * g j q) 0 = 0 := by
      intro l hl
      exact congrFun (congrFun he ⟨l, by omega⟩) i
    have := (hS (w i)).1 h0 (expTwoPiI u) (expTwoPiI_mem_ball hu)
    simp only [coeffCombination]
    rw [this, mul_zero]

end ModularUnlikelyIntersections.A
