import RationalAbc.WeightedPoint.PolynomialBounds
import RationalAbc.WeightedPoint.PointWeights

/-!
# Prime selection at the weighted point

For an ordered coprime triple violating the strict radical bound,
construct the point and apply prime selection with J = 4 log c.
The chosen prime must avoid bc because the final polynomial is
a power of Y(X + Y). We keep the vanishing test
abstract here so the arithmetic can be checked in isolation.
-/

namespace RationalAbcReading.WeightedPoint

-- Project 11 · P.M03901 · lines 23–69 · adapted
-- Stop at the selected prime, before invoking second-stage membership.
-- Use the two arithmetic inputs from P.M94397 and P.M53227.
theorem prime_avoiding_bc {V : PrimeVanishing} (hPoly : PolynomialBounds) (hPoint : PointAndWeights)
    {j r m D N κ k B a b c : ℕ} (hj : 0 < j) (hr : 0 < r) (hDN : 2 * D ≤ N)
    (hG : DegreeBalance j r m D N) (hk : requiredSize r N κ ≤ k) (hB : 2 ≤ B)
    (hSelect : PrimeSelection V (VariableIndex r) (Fin 3) (FactorIndex r) (m + 1) 2 k B B)
    (ha : 0 < a) (hab : a ≤ b) (hCoprime : a.Coprime b) (hc : a + b = c) (hBc : (B : ℝ) ≤ Real.log c)
    (hSmallRad : Real.log (naturalRadical (a * b * c)) ≤ (1 - 1 / j) * Real.log c) :
    ∃ (z : VariableIndex r → ℤ) (τ : VariableIndex r → ℝ) (p : ℕ) (hp : Fact p.Prime),
      z (.inl 0) = a ∧ z (.inl 1) = b ∧ (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) ∧ ¬ (p : ℤ) ∣ (b : ℤ) * c ∧ k < p ∧
      V (VariableIndex r) (Fin 3) (FactorIndex r) (m + 1) 2 k z (relationPoly r) (stageFactor r)
        (stageExponent r m D κ) τ (stageWeight D N κ τ) p hp := by
  have hL : 2 ≤ Real.log c := le_trans (by exact_mod_cast hB) hBc
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  -- The point construction requires c ≥ 4. The cutoff gives log c ≥ 2.
  have hcFour : 4 ≤ c := by
    have h1 : Real.exp 2 ≤ c := by
      rw [← Real.exp_log hc0]
      exact Real.exp_le_exp.2 hL
    have h2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    have h3 : (3 : ℝ) < c := by linarith
    have h4 : 3 < c := by exact_mod_cast h3
    omega
  -- Extract the integer point and its admissible weights from the failed bound.
  obtain ⟨z, τ, hza, hzb, hτ, hrel, hst⟩ := hPoint j r m D N κ k a b c hj hr hDN hG hk ha hab
      hCoprime hc hcFour hSmallRad
  -- The size hypothesis covers the degrees of the relation and factor polynomials.
  have hSize : r ^ 2 + 1 ≤ k := by
    have h1 : r ^ 2 + 1 ≤ (r + 2) ^ 3 := by nlinarith [Nat.zero_le r]
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold requiredSize at hk
    linarith
  have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (Nat.le_add_left 1 _) hSize
  have hBounds := hPoly r k B (4 * Real.log c) hSize (by linarith)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hbc : (b : ℝ) ≤ c := by exact_mod_cast (show b ≤ c by omega)
  -- Use bc as the nonzero integer that the chosen prime must avoid.
  have hbcNe : ((b : ℤ) * c) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show b ≠ 0 by omega)) (by exact_mod_cast (show c ≠ 0 by omega))
  have hbcHeight : integerLogHeight ((b : ℤ) * c) ≤ k * (4 * Real.log c) := by
    have e : max 1 |(((b : ℤ) * c : ℤ) : ℝ)| = (b : ℝ) * c := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact max_eq_right (by nlinarith)
    have hlb : Real.log b ≤ Real.log c := Real.log_le_log (by linarith) hbc
    unfold integerLogHeight
    rw [e, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  -- Apply prime selection with height parameter J = 4 log c and two stages.
  obtain ⟨p, hp, hpAvoidsBC, hkp, hVanish⟩ := hSelect (4 * Real.log c) z (relationPoly r) (stageFactor r)
      (stageExponent r m D κ) τ
    (stageWeight D N κ τ) ((b : ℤ) * c) (by linarith) (fun l => ⟨(hτ l).2.1, (hτ l).2.2⟩)
    (fun i => ⟨hBounds.1 i, hrel i⟩)
    (fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hst s hs
      exact ⟨fun f => ⟨hBounds.2 s f, (h1 f).1, (h1 f).2.1, by linarith [(h1 f).2.2]⟩, h2, h3, h4⟩)
    hbcNe hbcHeight
  exact ⟨z, τ, p, hp, hza, hzb, fun l => ⟨(hτ l).1, (hτ l).2.2⟩, hpAvoidsBC, hkp, hVanish⟩

end RationalAbcReading.WeightedPoint
