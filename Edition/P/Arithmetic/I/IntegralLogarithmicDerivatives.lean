/- Reading edition
Proves that the logarithmic derivative of a valuation unit with a unit denominator in a
generated subalgebra is an integral linear combination of generator derivatives.
-/

module
public import P.Arithmetic.D.DerivationsOnAdjoinedElements

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.RegularGaussianRankBound

theorem log_derivative_integral_combination {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (O : ValuationSubring K)
    (y : ι → K) (hA : ∀ a ∈ Algebra.adjoin ℚ (Set.range y), a ∈ O) {w s : K}
    (hs : s ∈ Algebra.adjoin ℚ (Set.range y)) (hs₁ : O.valuation s = 1)
    (hMemAdjoin13 : s * w ∈ Algebra.adjoin ℚ (Set.range y)) (hw : O.valuation w = 1) :
    ∃ c : ι → K, (∀ l, c l ∈ O) ∧ ∀ D : Derivation ℚ K K, D w / w = ∑ l, c l * D (y l) := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs₁
  obtain ⟨a, haMem, ha⟩ := derivation_adjoin_eq_sum y hMemAdjoin13
  obtain ⟨b, hbMem, hb⟩ := derivation_adjoin_eq_sum y hs
  have hwMem : w ∈ O := (O.valuation_le_one_iff w).mp hw.le
  have hinv : (s * w)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_mul, hs₁, hw]
    simp
  refine ⟨fun l => (a l - w * b l) * (s * w)⁻¹,
    fun l => mul_mem (sub_mem (hA _ (haMem l)) (mul_mem hwMem (hA _ (hbMem l)))) hinv, fun D => ?_⟩
  have hD : D (s * w) = s * D w + w * D s := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hsum : ∑ l, (a l - w * b l) * (s * w)⁻¹ * D (y l) =
      (∑ l, a l * D (y l) - w * ∑ l, b l * D (y l)) * (s * w)⁻¹ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hsum, ← ha D, ← hb D, hD]
  field_simp
  ring

end ArithmeticCore.EffectiveHeights.RegularGaussianRankBound
