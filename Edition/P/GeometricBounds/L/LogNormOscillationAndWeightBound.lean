/- Reading edition
Bounds the difference of logarithmic squared Euclidean norms for nearby complex vectors
and combines cover, stability, and lower-bound hypotheses on regular weights to establish
a bundled weight property.
-/

import P.GeometricBounds.R.RegularSectionLipschitzBounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace WeightOscillation

theorem abs_log_norm_sq_sub_le_one {ι : Type} [Fintype ι] {v w : ι → ℂ} (hw : 0 < normSq2 w) (h : 16 * normSq2 (v - w) ≤ normSq2 w) :
    |Real.log (normSq2 v) - Real.log (normSq2 w)| ≤ 1 := by
  have h1 : normSq2 v ≤ 2 * normSq2 w + 2 * normSq2 (v - w) := by simpa using sum_norm_sq_add_le w (v - w)
  have h2 : normSq2 w ≤ 2 * normSq2 v + 2 * normSq2 (v - w) := by
    have e : normSq2 ((-1 : ℂ) • (v - w)) = normSq2 (v - w) := by simp only [sum_norm_sq_smul4, norm_neg, norm_one, one_pow, one_mul]
    simpa [← e] using sum_norm_sq_add_le v ((-1 : ℂ) • (v - w))
  have hNormPos : 0 < normSq2 v := by linarith
  have he := Real.exp_one_gt_d9
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≤ 5 / 2 * y → Real.log x - Real.log y ≤ 1 := fun {x y} hx hy hxy => by
    rw [← Real.log_div hx.ne' hy.ne', Real.log_le_iff_le_exp (div_pos hx hy), div_le_iff₀ hy]
    nlinarith
  rw [abs_le]
  exact ⟨by linarith [key hw hNormPos (by linarith)], key hNormPos hw (by linarith)⟩

end WeightOscillation

theorem weight_oscillation_assembly : OscillationFromFamilyLowerBound := by
  rintro - sh hBound fl n X _ U B hU ⟨k, W, hW, hB⟩
  obtain ⟨a, A, hA, ha⟩ := distance_ratio_pow_le_section_norm fl hU hW fun x hx => (hB x hx).1
  obtain ⟨b, c, hc, C, hC, hb⟩ := regular_section_weighted_lipschitz sh hBound hU hW
  obtain ⟨K, hK, hKBound⟩ := distance_ratio_pow_le_const_mul_pow U.Δ (a := 1) (b := a + 1 + b) (by omega)
  obtain ⟨L, hL, hLBound⟩ := distance_ratio_pow_le_const_mul_pow U.Δ (a := a) (b := (a + 1) * 2) (by omega)
  set M : ℝ := 16 * k * C ^ 2 * L * A with hM
  have hMNonneg : 0 ≤ M := by positivity
  obtain ⟨d, hd, hdc, hDMLe⟩ : ∃ d : ℝ, 0 < d ∧ d * K ≤ c ∧ d * (M + 1) ≤ 1 :=
    ⟨min (c / K) (1 / (M + 1)), by positivity, (le_div_iff₀ (by positivity)).1 (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  refine ⟨a + 1 + b, d, hd, fun ξ r σ hσ hr ζ hζ => ?_⟩
  change r ≤ d * normalizedEvalNorm U.Δ ξ ^ (a + 1 + b) at hr
  have hξ : ξ ∈ ball ξ r := mem_ball_self (pos_of_mem_ball hζ)
  obtain ⟨hSigmaMemDomain, hSigmaImage2⟩ := hσ.2.2 ξ hξ
  have hρ : 0 < normalizedEvalNorm U.Δ ξ := (distance_ratio_pos_iff _ _).2 (hSigmaImage2 ▸ hU.2.1 _ hSigmaMemDomain)
  have hrc : r ≤ c * normalizedEvalNorm U.Δ ξ := by
    calc r ≤ d * (K * normalizedEvalNorm U.Δ ξ ^ 1) := hr.trans (mul_le_mul_of_nonneg_left (hKBound ξ) hd.le)
      _ = d * K * normalizedEvalNorm U.Δ ξ := by ring
      _ ≤ c * normalizedEvalNorm U.Δ ξ := by gcongr
  have hdiff : ‖(fun i => W i (σ ζ)) - fun i => W i (σ ξ)‖ ≤ C * d * normalizedEvalNorm U.Δ ξ ^ (a + 1) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine le_of_mul_le_mul_left ((hb ξ r σ hσ hrc i ζ hζ).trans ?_) (pow_pos hρ b)
    calc C * ‖ζ - ξ‖ ≤ C * (d * normalizedEvalNorm U.Δ ξ ^ (a + 1 + b)) := by
          gcongr
          exact (mem_ball_iff_norm.1 hζ).le.trans hr
      _ = _ := by ring
  rw [(hB _ hSigmaMemDomain).2, (hB _ (hσ.2.2 ζ hζ).1).2]
  have hpos := (hB _ hSigmaMemDomain).1
  refine WeightOscillation.abs_log_norm_sq_sub_le_one hpos ?_
  have hPowLe : normalizedEvalNorm U.Δ ξ ^ a ≤ A * exists_lattice_matrix_factorization W (σ ξ) := by simpa only [hSigmaImage2] using ha _ hSigmaMemDomain
  have hDSqLe : d ^ 2 * M ≤ 1 := by nlinarith [mul_nonneg hd.le hMNonneg]
  calc 16 * normSq2 ((fun i => W i (σ ζ)) - fun i => W i (σ ξ))
      ≤ 16 * (k * (C * d * normalizedEvalNorm U.Δ ξ ^ (a + 1)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ((sum_norm_sq_le_card_mul_norm_sq3 _).trans ?_) (by norm_num)
        rw [Fintype.card_fin]
        gcongr
    _ = 16 * k * C ^ 2 * d ^ 2 * normalizedEvalNorm U.Δ ξ ^ ((a + 1) * 2) := by ring
    _ ≤ 16 * k * C ^ 2 * d ^ 2 * (L * (A * exists_lattice_matrix_factorization W (σ ξ))) := by
        gcongr
        exact (hLBound ξ).trans (by gcongr)
    _ = d ^ 2 * M * exists_lattice_matrix_factorization W (σ ξ) := by ring
    _ ≤ exists_lattice_matrix_factorization W (σ ξ) := mul_le_of_le_one_left hpos.le hDSqLe

end ArithmeticCore.MilnorWood2.ChartCover2
