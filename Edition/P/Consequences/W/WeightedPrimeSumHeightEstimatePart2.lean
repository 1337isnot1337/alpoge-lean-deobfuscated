/- Reading edition
Combines finite-place determinant bounds and complex embedding estimates to bound a
normalized weighted sum of logarithmic prime norms by two heights and (log p)³.
-/

module
public import P.Consequences.P.ProductFormulaForNonzeroElementsPart2
public import P.Consequences.N.NumberFieldHeightPlaceExpansionPart2
public import P.Consequences.S.SummedLocalDeterminantBoundsPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

theorem weighted_prime_sum_le_heights {L : Type} [Field L] [NumberField L] {ρ j₁ j₂ : L}
    {p N A : ℕ} {B C : ℝ} {g : HeightOneSpectrum (𝓞 L) → ℝ} (hp : 1 ≤ p) (hN : 0 < N)
    (hBC : B ≤ C) (hA : (A / p : ℝ) ≤ B * N) (hρ : ρ ≠ 0) (hg : ∀ w, 0 ≤ g w)
    (hLocalBound40 : ∀ w, WeightedJOrderBound p A N ρ j₁ j₂ w (g w))
    (hLogNormBound5 : ∀ σ : L →+* ℂ,
      log ‖σ ρ‖ ≤ C * N * (log⁺ ‖σ j₁‖ + log⁺ ‖σ j₂‖ + log p ^ 3)) :
    (∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal : ℝ)) / finrank ℚ L ≤
      C * (ht j₁ + ht j₂ + log p ^ 3) := by
  classical
  set d : ℝ := (finrank ℚ L : ℝ) with hd
  set S := ∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal : ℝ)
  set P₁ := ∑ᶠ w : HeightOneSpectrum (𝓞 L),
    max 0 (-(projectiveVanishingOrder w j₁ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ) with hP₁
  set P₂ := ∑ᶠ w : HeightOneSpectrum (𝓞 L),
    max 0 (-(projectiveVanishingOrder w j₂ : ℝ)) * log (Ideal.absNorm w.asIdeal : ℝ) with hP₂
  have hG := sum_log_norm_le_of_local_bounds hN hg hLocalBound40
  rw [finsum_order_log_norm_eq_sum_log_abs hρ] at hG
  have hH₁ := degree_mul_height_eq_place_sum j₁
  have hH₂ := degree_mul_height_eq_place_sum j₂
  have hP1Nonneg : 0 ≤ P₁ := finsum_nonneg fun w =>
    mul_nonneg (le_max_left _ _) (Real.log_natCast_nonneg _)
  have hP2Nonneg : 0 ≤ P₂ := finsum_nonneg fun w =>
    mul_nonneg (le_max_left _ _) (Real.log_natCast_nonneg _)
  have hcard : (Fintype.card (L →+* ℂ) : ℝ) = d := by
    rw [hd, NumberField.Embeddings.card L ℂ]
  have hsum : ∑ σ : L →+* ℂ, log ‖σ ρ‖ ≤
      C * N * (∑ σ : L →+* ℂ, log⁺ ‖σ j₁‖ + ∑ σ : L →+* ℂ, log⁺ ‖σ j₂‖ + d * log p ^ 3) := by
    calc ∑ σ : L →+* ℂ, log ‖σ ρ‖
        ≤ ∑ σ : L →+* ℂ, C * N * (log⁺ ‖σ j₁‖ + log⁺ ‖σ j₂‖ + log p ^ 3) :=
          Finset.sum_le_sum fun σ _ => hLogNormBound5 σ
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN
  have hdPos : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hRatioNonneg : (0 : ℝ) ≤ (A / p : ℝ) := by positivity
  have hAC : (A / p : ℝ) ≤ C * N := hA.trans (mul_le_mul_of_nonneg_right hBC hNPos.le)
  have hMulBound : (A / p : ℝ) * (P₁ + P₂) ≤ C * N * (P₁ + P₂) :=
    mul_le_mul_of_nonneg_right hAC (add_nonneg hP1Nonneg hP2Nonneg)
  have hNSBound : (N : ℝ) * S ≤ (N : ℝ) * (d * (C * (ht j₁ + ht j₂ + log p ^ 3))) := by
    have : (N : ℝ) * (d * (C * (ht j₁ + ht j₂ + log p ^ 3))) =
        C * N * (d * ht j₁ + d * ht j₂ + d * log p ^ 3) := by ring
    rw [this, hH₁, hH₂]
    linarith
  have hS : S ≤ d * (C * (ht j₁ + ht j₂ + log p ^ 3)) := le_of_mul_le_mul_left hNSBound hNPos
  rw [div_le_iff₀ hdPos]
  linarith

end ArithmeticResults
