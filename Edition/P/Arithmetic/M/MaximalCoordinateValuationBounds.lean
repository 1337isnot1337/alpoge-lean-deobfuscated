/- Reading edition
Uses positivity of the maximal coordinate valuation of a nonzero vector to derive size
bounds from a prescribed relation between two maxima.
-/

import P.Arithmetic.H.HeightComparisonHypothesisLadder

namespace ArithmeticCore.Pipeline.Localization5
namespace MaximalCoordinateValuations

theorem valuation_max_pos {L : Type} [Field L] (U : ValuationSubring L) {n : ℕ} {B : Fin n → L} (h : B ≠ 0) {j : Fin n}
    (hj : ∀ j', U.valuation (B j') ≤ U.valuation (B j)) : 0 < U.valuation (B j) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  exact ((Valuation.pos_iff _).2 ha).trans_le (hj a)

end MaximalCoordinateValuations
open MaximalCoordinateValuations

theorem size_bounds_of_valuation_maxima (_h : HypBase2) : MaxRatioValuationCharacterization := by
  rintro L _ U n₁ n₂ k A B γ hk hB ⟨hGamma, i, j, hi, hj, e⟩
  have hValNonneg := valuation_max_pos U hB hj
  refine ⟨?_, ?_⟩
  · rintro γ' ⟨-, i', j', hi', hj', e'⟩
    rw [le_antisymm (hi i') (hi' i), le_antisymm (hj j') (hj' j), e] at e'
    exact (pow_left_inj₀ zero_le zero_le hk.ne').1 (mul_right_cancel₀ hValNonneg.ne' e')
  rintro n₃ n₄ k' A' B' γ' hk' hB' ⟨hGammaPrime, i', j', hi', hj', e'⟩
  have hValNonnegPrime := valuation_max_pos U hB' hj'
  have key : U.valuation (A i) ^ k' * U.valuation (B' j') ^ k ≤ U.valuation (B j) ^ k' * U.valuation (A' i') ^ k ↔
      U.valuation γ ≤ U.valuation γ' := by
    rw [e, e', mul_pow, mul_pow, ← mul_assoc, mul_le_mul_iff_left₀ (pow_pos hValNonnegPrime k), mul_comm,
      mul_le_mul_iff_right₀ (pow_pos hValNonneg k'), ← pow_mul, ← pow_mul, mul_comm k' k,
      pow_le_pow_iff_left₀ zero_le zero_le (mul_pos hk hk').ne']
  rw [← key]
  constructor
  · rintro ⟨j₀, i₀, H⟩
    obtain ⟨G, hG, hGEq⟩ := H i j'
    have hValEq := congrArg U.valuation hGEq
    simp only [one_mul, map_mul, map_pow] at hValEq
    rw [hValEq]
    refine (mul_le_of_le_one_left' ((U.valuation_le_one_iff G).2 hG)).trans ?_
    exact mul_le_mul' (pow_le_pow_left' (hj j₀) _) (pow_le_pow_left' (hi' i₀) _)
  · intro H
    have p : 0 < U.valuation (B j ^ k' * A' i' ^ k) := by
      rw [map_mul, map_pow, map_pow, e']
      exact mul_pos (pow_pos hValNonneg _) (pow_pos (mul_pos (pow_pos ((Valuation.pos_iff _).2 hGammaPrime) _) hValNonnegPrime) _)
    refine ⟨j, i', fun a b => ⟨A a ^ k' * B' b ^ k / (B j ^ k' * A' i' ^ k), ?_, ?_⟩⟩
    · refine (U.valuation_le_one_iff _).1 ?_
      rw [map_div₀, div_le_one₀ p]
      simp only [map_mul, map_pow]
      exact (mul_le_mul' (pow_le_pow_left' (hi a) _) (pow_le_pow_left' (hj' b) _)).trans H
    · rw [one_mul, div_mul_cancel₀ _ ((Valuation.pos_iff _).1 p)]

end ArithmeticCore.Pipeline.Localization5
