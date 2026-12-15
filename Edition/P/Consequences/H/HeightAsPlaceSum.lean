/- Reading edition
Expresses the degree times absolute logarithmic height of a number field element as
archimedean positive log norms plus finite place pole orders weighted by log norms.
-/

module
public import P.Consequences.E.EmbeddingSumOverInfinitePlaces
public import P.Consequences.F.FinitePlaceLogarithmsAndOrders

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

theorem degree_mul_height_eq_place_sum {L : Type} [Field L] [NumberField L] (x : L) :
    (finrank ℚ L : ℝ) * ht x =
      ∑ σ : L →+* ℂ, log⁺ ‖σ x‖ +
        ∑ᶠ v : HeightOneSpectrum (𝓞 L),
          max 0 (-(projectiveVanishingOrder v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hd : (finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [ht, mul_div_cancel₀ _ hd, NumberField.logHeight₁_eq, sum_embeddings_eq_sum_infinitePlaces_mult2,
    finsum_finite_place_eq_height_one]
  simp only [log_pos_finite_place_eq_max_mul_log]

end ArithmeticResults
