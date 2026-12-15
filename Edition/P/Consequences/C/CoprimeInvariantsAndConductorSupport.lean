/- Reading edition
Uses the local conductor bound for unit invariants to show that coprime integral Δ and c4
give zero logarithmic support for conductor exponent two over ℚ.
-/

module

public import P.Consequences.E.EllipticImageReductionStatements

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open StatementData IsDedekindDomain NumberField WeierstrassCurve

private theorem valuation_intCast_le_one6 (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≤ 1 := by
  simpa using v.valuation_le_one (K := ℚ) (n : 𝓞 ℚ)

private theorem integralAt_baseChange (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℤ) :
    IntegralAt2 v (W.baseChange ℚ) := by
  simp only [IntegralAt2, DivAt2, Nat.cast_zero, neg_zero, WithZero.exp_zero]
  exact ⟨valuation_intCast_le_one6 v _, valuation_intCast_le_one6 v _,
    valuation_intCast_le_one6 v _, valuation_intCast_le_one6 v _, valuation_intCast_le_one6 v _⟩

private theorem valuation_eq_one_or_of_coprime (v : HeightOneSpectrum (𝓞 ℚ)) {a b : ℤ}
    (h : IsCoprime a b) : v.valuation ℚ (a : ℚ) = 1 ∨ v.valuation ℚ (b : ℚ) = 1 := by
  obtain ⟨x, y, hxy⟩ := h
  have hq : (x : ℚ) * a + y * b = 1 := by exact_mod_cast hxy
  by_contra hNonzero
  rw [not_or] at hNonzero
  have ha := lt_of_le_of_ne (valuation_intCast_le_one6 v a) hNonzero.1
  have hb := lt_of_le_of_ne (valuation_intCast_le_one6 v b) hNonzero.2
  have hlt : v.valuation ℚ ((x : ℚ) * a + y * b) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' (valuation_intCast_le_one6 v x)).trans_lt ha
    · exact (mul_le_of_le_one_left' (valuation_intCast_le_one6 v y)).trans_lt hb
  rw [hq, map_one] at hlt
  exact lt_irrefl _ hlt

theorem conductor_support_zero_of_unit_bound : CoprimeSupportZeroFromUnitBound := by
  intro hunit W hΔ hcop
  have hDeltaQNeZero : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have hRedNe (v : HeightOneSpectrum (𝓞 ℚ)) : condExp2 v (W.baseChange ℚ) ≠ 2 := by
    have := hunit ℚ v _ hDeltaQNeZero (integralAt_baseChange v W) (by
      simpa [baseChange, map_Δ, map_c₄] using valuation_eq_one_or_of_coprime v hcop)
    omega
  simp [logConductorTwoSupport, hRedNe]

end ArithmeticResults.EllipticArithmetic
