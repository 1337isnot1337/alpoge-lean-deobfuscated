/- Reading edition
Proves that log max(1, |φ(x)|) for an embedding φ of a number field F is at most the
degree of F times the height of x.
-/

module
public import P.Consequences.H.HeightBoundsAndRationalDistanceReductions

@[expose] public section

namespace ArithmeticResults

open NumberField Module StatementData Real

theorem log_abs_embedding_le_degree_mul_height : EmbeddingLogNormHeightBound := by
  intro F _ _ φ x
  set w := InfinitePlace.mk φ
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := F)).ne'
  rw [ht, mul_div_cancel₀ _ hd, NumberField.logHeight₁_eq,
    ← posLog_eq_log_max_one (norm_nonneg _)]
  calc log⁺ ‖φ x‖ = 1 * log⁺ (w x) := by rw [InfinitePlace.apply, one_mul]
    _ ≤ w.mult * log⁺ (w x) :=
      mul_le_mul_of_nonneg_right InfinitePlace.one_le_mult posLog_nonneg
    _ ≤ ∑ v : InfinitePlace F, v.mult * log⁺ (v x) :=
      Finset.single_le_sum (f := fun v : InfinitePlace F ↦ (v.mult : ℝ) * log⁺ (v x))
        (fun v _ ↦ mul_nonneg v.mult.cast_nonneg posLog_nonneg) (Finset.mem_univ w)
    _ ≤ _ := le_add_of_nonneg_right (finsum_nonneg fun _ ↦ posLog_nonneg)

end ArithmeticResults
