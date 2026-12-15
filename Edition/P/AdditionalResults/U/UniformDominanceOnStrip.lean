/- Reading edition
Combines q-expansion truncation with compactness-based dominance to show q-polynomial
combinations are uniformly Taylor-dominated at radius 1/4 on the vertical
half-strip −1 ≤ Re u ≤ 2, Im u ≥ 3/4.
-/

import Mathlib
import P.AdditionalResults.S.StripDominanceToolkit

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.StripDominance

open Complex Metric

theorem derivative_bound_of_small_exp {N δ : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (K : ℕ) (K0 : ℝ) (hK0 : 1 ≤ K0)
    (hS : ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, taylorCoeff l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖taylorCoeff l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), taylorCoeff k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1))
    (μ1 : ℕ) (coeffBound9 : ℝ)
    (hB : ∀ v : Fin ((δ + 1) * (K + 1)) → ℂ, ∀ ζ ∈ ({0} : Set ℂ),
      (v ≠ 0 → IsTaylorDominated μ1 coeffBound9 (1 / 4) (fun u => ∑ j, v j * exponentialMonomial δ K j u) ζ) ∧
        ∃ l ≤ μ1, ‖v‖ ≤ coeffBound9 * ‖taylorCoeff l (fun u => ∑ j, v j * exponentialMonomial δ K j u) ζ‖)
    (w : Fin (δ + 1) → Fin N → ℂ) (hw : ∃ u ∈ upperHalf, polyQCombination g w u ≠ 0)
    (ζ : ℂ) (hζ : 3 / 4 ≤ ζ.im)
    (hExpSmall : Real.exp 2 * ‖expTwoPiI ζ‖ ≤ 1 / 4)
    (hErrorSmall2 : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖expTwoPiI ζ‖ * |coeffBound9| * 4 ^ μ1 ≤ 1 / 2) :
    IsTaylorDominated μ1 (2 * coeffBound9 + 1) (1 / 4) (polyQCombination g w) ζ := by
  obtain ⟨w', hw'⟩ := exists_translated_weights g w ζ
  set q0 := expTwoPiI ζ with hqPos2
  set Q := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with hOneLe2
  have hqZeroNe : q0 ≠ 0 := Complex.exp_ne_zero _
  have hq0NormPos : 0 < ‖q0‖ := norm_pos_iff.2 hqZeroNe
  have hQGeOne : 1 ≤ Q := Real.one_le_exp (by norm_num)
  have hqZeroNormLe : ‖q0‖ ≤ 1 := by nlinarith
  have hKCast2 : 0 ≤ K0 := by linarith
  have hCOneBound2 : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two hKCast2)
    (by positivity))
  set x' : Fin ((δ + 1) * (K + 1)) → ℂ := fun i =>
    taylorCoeff ((finProdFinEquiv.symm i).2 : ℕ) (coeffCombination g w' (finProdFinEquiv.symm i).1) 0 with hx'
  set x : Fin ((δ + 1) * (K + 1)) → ℂ := fun i => x' i * q0 ^ ((finProdFinEquiv.symm i).2 : ℕ)
    with hx
  set H : ℂ → ℂ := fun v => polyQCombination g w (ζ + v) with hH
  set E : ℂ → ℂ := fun v => ∑ i, x i * exponentialMonomial δ K i v with hE
  set M := ‖x'‖ with hM
  have hxLower : M * ‖q0‖ ^ K ≤ ‖x‖ := by
    have hp : 0 < ‖q0‖ ^ K := pow_pos hq0NormPos K
    have h : M ≤ ‖x‖ / ‖q0‖ ^ K := by
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hp.le)).2 (fun i => ?_)
      rw [le_div_iff₀ hp]
      calc ‖x' i‖ * ‖q0‖ ^ K ≤ ‖x' i‖ * ‖q0‖ ^ ((finProdFinEquiv.symm i).2 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hqZeroNormLe
              (Fin.is_le _)) (norm_nonneg _)
        _ = ‖x i‖ := by simp only [x, norm_mul, norm_pow]
        _ ≤ ‖x‖ := norm_le_pi_norm x i
    rwa [le_div_iff₀ hp] at h
  have hDerivBound : ∀ j : Fin (δ + 1), ∀ l ≤ K, ‖taylorCoeff l (fun q => ∑ k, w' j k * g k q) 0‖ ≤ M := by
    intro j l hl
    have h := norm_le_pi_norm x' (finProdFinEquiv (j, ⟨l, by omega⟩))
    simp only [x', Equiv.symm_apply_apply] at h
    exact h
  have hxNe : x ≠ 0 := by
    intro hx0
    obtain ⟨u, hu, hfu⟩ := hw
    apply hfu
    have hSumZero : ∀ j, ∀ q ∈ ball (0 : ℂ) 1, ∑ k, w' j k * g k q = 0 := by
      intro j
      refine (hS (w' j)).1 (fun l hl => ?_)
      have h := congrFun hx0 (finProdFinEquiv (j, ⟨l, by omega⟩))
      simp only [x, x', Pi.zero_apply, Equiv.symm_apply_apply] at h
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ hqZeroNe)
    have hu2 : ζ + (u - ζ) = u := by ring
    have h := hw' (u - ζ)
    rw [hu2] at h
    rw [h]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hmem : q0 * expTwoPiI (u - ζ) ∈ ball (0 : ℂ) 1 := by
      rw [hqPos2, ← exp_two_pi_i_add, hu2]
      exact expTwoPiI_mem_ball hu
    simp only [coeffCombination]
    rw [hSumZero j _ hmem, mul_zero]
  obtain ⟨hxBase, orderLow, hOrderLe, hxb⟩ := hB x 0 rfl
  obtain ⟨hKappaLe, -, l1, hLamBound, -, hLogDyadicUpper⟩ := hxBase hxNe
  have hHDiff : DifferentiableOn ℂ H (ball 0 (1 / 2)) :=
    (differentiableOn_polyQCombination g hg w).comp (s := ball 0 (1 / 2)) (f := fun v => ζ + v) (by fun_prop)
      (fun v hv => add_mem_upper_of_im hζ hv)
  have hEDiff : Differentiable ℂ E := by
    simp only [E, exponentialMonomial, expTwoPiI]
    fun_prop
  have hT : ∀ t ∈ closedBall (0 : ℂ) (1 / 4), ‖H t - E t‖ ≤ C1 * ‖q0‖ * ‖x‖ := by
    intro t ht
    have ht' : ‖t‖ ≤ 1 / 4 := by simpa using ht
    have hee : ‖expTwoPiI t‖ ≤ Q := by
      rw [ModularUnlikelyIntersections.norm_expTwoPiI2]
      apply Real.exp_le_exp.2
      have h1 := abs_le.1 (Complex.abs_im_le_norm t)
      have hpi := Real.pi_pos
      have hPiLeFour := Real.pi_le_four
      nlinarith
    have hq : ‖q0 * expTwoPiI t‖ ≤ Q * ‖q0‖ := by
      rw [norm_mul]
      nlinarith [norm_nonneg q0, norm_nonneg (expTwoPiI t)]
    have hq4 : ‖q0 * expTwoPiI t‖ ≤ 1 / 4 := by linarith
    have hEExpand : E t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
        taylorCoeff k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * expTwoPiI t) ^ k := by
      simp only [E, sum_monoExpBasis]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => taylorCoeff k (fun q => ∑ k', w' j k' * g k' q) 0 *
        (q0 * expTwoPiI t) ^ k) (K + 1)]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [x, x', Equiv.symm_apply_apply, mul_pow]
      rw [show coeffCombination g w' j = fun q => ∑ k', w' j k' * g k' q from rfl]
      ring
    have hHExpand : H t = ∑ j : Fin (δ + 1), t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * expTwoPiI t) := by
      simp only [H]
      rw [hw' t]
      rfl
    rw [hHExpand, hEExpand, ← Finset.sum_sub_distrib]
    have hj : ∀ j : Fin (δ + 1), ‖t ^ (j : ℕ) * ∑ k', w' j k' * g k' (q0 * expTwoPiI t) -
        t ^ (j : ℕ) * ∑ k ∈ Finset.range (K + 1),
          taylorCoeff k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * expTwoPiI t) ^ k‖ ≤
        2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
      intro j
      rw [← mul_sub, norm_mul, norm_pow]
      have h1 : ‖t‖ ^ (j : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      have hr := (hS (w' j)).2 M (norm_nonneg _) (hDerivBound j) (q0 * expTwoPiI t) hq4
      have hKM : 0 ≤ 2 * (K0 * M) := mul_nonneg zero_le_two (mul_nonneg hKCast2 (norm_nonneg _))
      calc ‖t‖ ^ (j : ℕ) * ‖∑ k', w' j k' * g k' (q0 * expTwoPiI t) - ∑ k ∈ Finset.range (K + 1),
            taylorCoeff k (fun q => ∑ k', w' j k' * g k' q) 0 * (q0 * expTwoPiI t) ^ k‖
          ≤ 1 * (2 * (K0 * M) * (2 * ‖q0 * expTwoPiI t‖) ^ (K + 1)) :=
            mul_le_mul h1 hr (norm_nonneg _) zero_le_one
        _ ≤ 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith) _) hKM
    calc _ ≤ ∑ j : Fin (δ + 1), 2 * (K0 * M) * (2 * (Q * ‖q0‖)) ^ (K + 1) :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j _ => hj j))
      _ = C1 * ‖q0‖ * (M * ‖q0‖ ^ K) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hOneLe2]
          push_cast
          ring
      _ ≤ C1 * ‖q0‖ * ‖x‖ := mul_le_mul_of_nonneg_left hxLower (mul_nonneg hCOneBound2 (norm_nonneg _))
  have hDiffSub : DifferentiableOn ℂ (fun v => H v - E v) (ball 0 (1 / 2)) :=
    hHDiff.sub hEDiff.differentiableOn
  have hsplit : ∀ l, taylorCoeff l H 0 = taylorCoeff l E 0 + taylorCoeff l (fun v => H v - E v) 0 := by
    intro l
    calc taylorCoeff l H 0 = taylorCoeff l (fun v => E v + (H v - E v)) 0 := by
          congr 1
          funext v
          ring
      _ = _ := taylorCoeff_add2 isOpen_ball (mem_ball_self (by norm_num)) hEDiff.differentiableOn hDiffSub l
  set τ := C1 * ‖q0‖ * ‖x‖ with hτ
  have hDiffCoeffLe : ∀ l, ‖taylorCoeff l (fun v => H v - E v) 0‖ * (1 / 4) ^ l ≤ τ := by
    intro l
    refine ModularUnlikelyIntersections.A.cauchy_coeff_estimate _ 0 (1 / 4) _ (by norm_num) ?_ hT l
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num)]
    exact hDiffSub.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨maxIndex, hls, hmax⟩ := Finset.exists_max_image (Finset.range (μ1 + 1))
    (fun l => ‖taylorCoeff l H 0‖ * (1 / 4 : ℝ) ^ l) ⟨0, by simp⟩
  set m := ‖taylorCoeff maxIndex H 0‖ * (1 / 4 : ℝ) ^ maxIndex with hm
  have hECoeffLe : ∀ l ≤ μ1, ‖taylorCoeff l E 0‖ * (1 / 4 : ℝ) ^ l ≤ m + τ := by
    intro l hl
    have h1 : taylorCoeff l E 0 = taylorCoeff l H 0 - taylorCoeff l (fun v => H v - E v) 0 := by
      rw [hsplit l]
      ring
    rw [h1]
    have hp : 0 ≤ (1 / 4 : ℝ) ^ l := by positivity
    calc ‖taylorCoeff l H 0 - taylorCoeff l (fun v => H v - E v) 0‖ * (1 / 4) ^ l
        ≤ (‖taylorCoeff l H 0‖ + ‖taylorCoeff l (fun v => H v - E v) 0‖) * (1 / 4) ^ l :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) hp
      _ = ‖taylorCoeff l H 0‖ * (1 / 4) ^ l + ‖taylorCoeff l (fun v => H v - E v) 0‖ * (1 / 4) ^ l := by ring
      _ ≤ m + τ := add_le_add (hmax l (Finset.mem_range.2 (by omega))) (hDiffCoeffLe l)
  have hmt : 0 ≤ m + τ := le_trans (by positivity) (hECoeffLe 0 (Nat.zero_le _))
  have hx2 : ‖x‖ ≤ coeffBound9 * 4 ^ μ1 * (m + τ) := by
    have h4 : ‖taylorCoeff orderLow E 0‖ ≤ (m + τ) * 4 ^ μ1 := by
      have ha := hECoeffLe orderLow hOrderLe
      have hPowLe : (4 : ℝ) ^ orderLow ≤ 4 ^ μ1 := pow_le_pow_right₀ (by norm_num) hOrderLe
      calc ‖taylorCoeff orderLow E 0‖ = ‖taylorCoeff orderLow E 0‖ * (1 / 4 : ℝ) ^ orderLow * 4 ^ orderLow := by
            rw [mul_assoc, ← mul_pow]
            norm_num
        _ ≤ (m + τ) * 4 ^ orderLow := mul_le_mul_of_nonneg_right ha (by positivity)
        _ ≤ (m + τ) * 4 ^ μ1 := mul_le_mul_of_nonneg_left hPowLe hmt
    calc ‖x‖ ≤ coeffBound9 * ‖taylorCoeff orderLow E 0‖ := hxb
      _ ≤ coeffBound9 * ((m + τ) * 4 ^ μ1) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = coeffBound9 * 4 ^ μ1 * (m + τ) := by ring
  have hTauLe : τ ≤ m := by
    have h1 : τ ≤ C1 * ‖q0‖ * (coeffBound9 * 4 ^ μ1 * (m + τ)) :=
      mul_le_mul_of_nonneg_left hx2 (mul_nonneg hCOneBound2 (norm_nonneg _))
    rw [abs_of_pos (by linarith : (0 : ℝ) < coeffBound9)] at hErrorSmall2
    have h3 : (C1 * ‖q0‖ * coeffBound9 * 4 ^ μ1) * (m + τ) ≤ 1 / 2 * (m + τ) :=
      mul_le_mul_of_nonneg_right hErrorSmall2 hmt
    have h2 : C1 * ‖q0‖ * (coeffBound9 * 4 ^ μ1 * (m + τ)) = (C1 * ‖q0‖ * coeffBound9 * 4 ^ μ1) * (m + τ) := by ring
    linarith
  have hmPos : 0 < m := by
    by_contra hle
    have hle' : m ≤ 0 := not_lt.1 hle
    have hx0 : ‖x‖ ≤ 0 := le_trans hx2 (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith) (by positivity)) (by linarith))
    exact hxNe (norm_le_zero_iff.1 hx0)
  have hCoeffNe : taylorCoeff maxIndex H 0 ≠ 0 := by
    intro h0
    rw [hm, h0, norm_zero, zero_mul] at hmPos
    exact lt_irrefl _ hmPos
  have hHProp : IsTaylorDominated μ1 (2 * coeffBound9 + 1) (1 / 4) H 0 := by
    refine ⟨by linarith, ?_, maxIndex, by simpa [Nat.lt_succ_iff] using hls, hCoeffNe, fun t ht => ?_⟩
    · rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
      exact hHDiff
    · have hEExpand : ‖E t‖ ≤ coeffBound9 * (m + τ) := by
        calc ‖E t‖ ≤ coeffBound9 * ‖taylorCoeff l1 E 0‖ * (1 / 4) ^ l1 := hLogDyadicUpper t ht
          _ = coeffBound9 * (‖taylorCoeff l1 E 0‖ * (1 / 4) ^ l1) := by ring
          _ ≤ coeffBound9 * (m + τ) := mul_le_mul_of_nonneg_left (hECoeffLe l1 hLamBound) (by linarith)
      have hsum : ‖H t‖ ≤ ‖E t‖ + ‖H t - E t‖ := by
        calc ‖H t‖ = ‖E t + (H t - E t)‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have h3 : coeffBound9 * (m + τ) ≤ coeffBound9 * (2 * m) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h4 := hT t ht
      calc ‖H t‖ ≤ (2 * coeffBound9 + 1) * m := by nlinarith
        _ = (2 * coeffBound9 + 1) * ‖taylorCoeff maxIndex H 0‖ * (1 / 4) ^ maxIndex := by rw [hm]; ring
  exact taylorDominated_of_translate hHProp

end ModularUnlikelyIntersections.A.StripDominance

namespace ModularUnlikelyIntersections.A

open Complex Metric ModularUnlikelyIntersections.A.StripDominance

theorem uniform_dominance_on_strip : ModularUnlikelyIntersections.A.UniformTaylorDomOnStrip := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := exists_taylor_truncation g hg
  obtain ⟨μ1, coeffBound9, hB⟩ := ModularUnlikelyIntersections.A.uniform_bound_of_linear_independence ((δ + 1) * (K + 1)) (exponentialMonomial δ K) {v : ℂ | -1 < v.im} {0}
    (1 / 4) isOpen_im_gt_neg_one isConnected_im_gt_neg_one (fun i => (differentiable_monoExpBasis δ K i).differentiableOn) isCompact_singleton
    (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact ball_quarter_subset) (linearIndependent_monoExpBasis δ K)
  set Q : ℝ := Real.exp 2 with hQ
  set C1 : ℝ := (δ + 1) * (2 * K0 * (2 * Q) ^ (K + 1)) with hOneLe2
  set D : ℝ := 4 * Q + 2 * C1 * |coeffBound9| * 4 ^ μ1 + 1 with hD
  have hKCast2 : 0 ≤ K0 := by linarith
  have hCOneBound2 : 0 ≤ C1 := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg zero_le_two hKCast2)
    (by positivity))
  have hQPos : 0 < Q := Real.exp_pos _
  have hX : 0 ≤ 2 * C1 * |coeffBound9| * 4 ^ μ1 := by positivity
  have hDPos : 0 < D := by linarith
  set r1 : ℝ := D⁻¹ with hr1
  have hrOnePos : 0 < r1 := inv_pos.2 hDPos
  set S : ℝ := -Real.log r1 / (2 * Real.pi) with hS4
  obtain ⟨μ2, hMuBound, hC⟩ := ModularUnlikelyIntersections.A.uniform_bound_on_compact ((δ + 1) * N) (hFrameCond (δ := δ) g) upperHalf (stripRegion S) (1 / 4)
    ModularUnlikelyIntersections.A.AnalyticFoundations.is_open_upper_half_plane is_connected_upper_half_plane (differentiableOn_polyQBasis g hg) (isCompact_strip S) (by norm_num) (by norm_num)
    (fun ζ hζ => ball_subset_upper_of_strip S hζ)
  refine ⟨max μ1 μ2, max (2 * coeffBound9 + 1) hMuBound, fun w hw ζ hζ => ?_⟩
  obtain ⟨hZetaLow, hZetaHigh, hZetaAux⟩ := hζ
  by_cases hNormLeR3 : ‖expTwoPiI ζ‖ ≤ r1
  · have hExpMulLe : ‖expTwoPiI ζ‖ * D ≤ 1 := by
      calc ‖expTwoPiI ζ‖ * D ≤ r1 * D := mul_le_mul_of_nonneg_right hNormLeR3 hDPos.le
        _ = 1 := inv_mul_cancel₀ hDPos.ne'
    have hn := norm_nonneg (expTwoPiI ζ)
    have hExpSmall : Real.exp 2 * ‖expTwoPiI ζ‖ ≤ 1 / 4 := by
      have : ‖expTwoPiI ζ‖ * (4 * Q) ≤ ‖expTwoPiI ζ‖ * D := mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ]
      linarith
    have hErrorSmall2 : (δ + 1) * (2 * K0 * (2 * Real.exp 2) ^ (K + 1)) * ‖expTwoPiI ζ‖ * |coeffBound9| * 4 ^ μ1 ≤ 1 / 2 := by
      have : ‖expTwoPiI ζ‖ * (2 * C1 * |coeffBound9| * 4 ^ μ1) ≤ ‖expTwoPiI ζ‖ * D :=
        mul_le_mul_of_nonneg_left (by linarith) hn
      rw [← hQ, ← hOneLe2]
      nlinarith
    exact ModularUnlikelyIntersections.A.taylorDominated_mono _ _ _ _ _ _ _
      (derivative_bound_of_small_exp g hg K K0 hK0 hS μ1 coeffBound9 hB w hw ζ hZetaAux hExpSmall hErrorSmall2) (le_max_left _ _)
      (le_max_left _ _)
  · have hlt : r1 < Real.exp (-2 * Real.pi * ζ.im) := by
      rw [← ModularUnlikelyIntersections.norm_expTwoPiI2]
      exact lt_of_not_ge hNormLeR3
    have hLogLt : Real.log r1 < -2 * Real.pi * ζ.im := by
      have := Real.log_lt_log hrOnePos hlt
      rwa [Real.log_exp] at this
    have hpi := Real.pi_pos
    have hK : ζ ∈ stripRegion S := by
      refine ⟨hZetaLow, hZetaHigh, hZetaAux, ?_⟩
      rw [hS4, le_div_iff₀ (by positivity)]
      linarith
    have hw' : ∃ u ∈ upperHalf, ∑ p, w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
        hFrameCond (δ := δ) g p u ≠ 0 := by
      obtain ⟨u, hu, h⟩ := hw
      exact ⟨u, hu, by rwa [sum_polyQBasis]⟩
    have h := hC _ hw' ζ hK
    simp only [sum_polyQBasis] at h
    exact ModularUnlikelyIntersections.A.taylorDominated_mono _ _ _ _ _ _ _ h (le_max_right _ _) (le_max_right _ _)

end ModularUnlikelyIntersections.A
