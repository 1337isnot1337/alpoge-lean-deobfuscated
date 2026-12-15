import SzpiroRationals.CurveArea

/-!
# From the lower bound for `curveArea` to a bound for `faltingsHeightInt`

Reading edition of all of project 10, `P.M16585` (lines 10–77).

`faltingsHeightIntBound_of_curveAreaBound` proves
`CurveAreaBoundImpliesFaltingsHeightIntBound`. Let `W` be an integral Weierstrass curve with
`Δ ≠ 0` and `W'` its image over `ℂ`. Then `invariantMax W' = max(|c₄|³, c₆²)`
(`invariantMax_map`), which is positive because `1728 |Δ| ≤ 2 max(|c₄|³, c₆²)`
(`discriminant_le_two_mul_max`). Under `CurveAreaLowerBound`,
`faltingsHeightInt W ≤ (1/12) log (invariantMax W')` (`faltingsHeightInt_le_log_invariantMax`).
For `0 < ε < 1/5`, `1 ≤ K`, `NaturalInequalityAt ε K` and globally minimal `W`, the assumed
`ExplicitInvariantPowerBound ε K` bounds `max(|c₄|³, c₆²)` by
`6¹² (K (36 Q)^(1+ε))^(6/(1−5ε))` with `Q = curveWeightedRadical W`, and taking logarithms gives
the bound of `AbcImpliesFaltingsHeightIntBound`.

The private lemmas of the source are public here so that the checker can compare their types.
-/

namespace SzpiroRationals

open RationalAbcReading Real

-- Project 10 · P.M16585 · lines 10–13
/-- For `W` over `ℤ`, `invariantMax` of `W` mapped to `ℂ` is `max (|c₄|³) (c₆²)`. -/
lemma invariantMax_map (W : WeierstrassCurve ℤ) :
    invariantMax (W.map (Int.castRingHom ℂ)) = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  simp [invariantMax, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast,
    sq_abs]

-- Project 10 · P.M16585 · lines 15–26
/-- For `W` over `ℤ`, `1728 |Δ| ≤ 2 max (|c₄|³) (c₆²)`. -/
lemma discriminant_le_two_mul_max (W : WeierstrassCurve ℤ) :
    1728 * |(W.Δ : ℝ)| ≤ 2 * max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have h1 : 1728 * |(W.Δ : ℝ)| ≤ |(W.c₄ : ℝ)| ^ 3 + (W.c₆ : ℝ) ^ 2 := by
    calc 1728 * |(W.Δ : ℝ)| = |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
          rw [← hrel, abs_mul]; norm_num
      _ ≤ |(W.c₄ : ℝ) ^ 3| + |(W.c₆ : ℝ) ^ 2| := abs_sub _ _
      _ = |(W.c₄ : ℝ)| ^ 3 + (W.c₆ : ℝ) ^ 2 := by rw [abs_pow, abs_pow, sq_abs]
  have h2 := le_max_left (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2)
  have h3 := le_max_right (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2)
  linarith

-- Project 10 · P.M16585 · lines 28–38
/-- Under `CurveAreaLowerBound`, for `W` over `ℤ` with `Δ ≠ 0` and `0 < invariantMax W'`, where
`W'` is `W` mapped to `ℂ`, `faltingsHeightInt W ≤ (1/12) log (invariantMax W')`. -/
lemma faltingsHeightInt_le_log_invariantMax (hA : CurveAreaLowerBound) (W : WeierstrassCurve ℤ)
    (hΔ : W.Δ ≠ 0)
    (hs : 0 < invariantMax (W.map (Int.castRingHom ℂ))) :
    faltingsHeightInt W ≤ (1 / 12) * log (invariantMax (W.map (Int.castRingHom ℂ))) := by
  set V := W.map (Int.castRingHom ℂ)
  have hVΔ : V.Δ ≠ 0 := by simpa [V, WeierstrassCurve.map_Δ] using hΔ
  have hAV := hA V hVΔ
  have hpos : 0 < invariantMax V ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hs _
  have hlog := log_le_log hpos hAV
  rw [log_rpow hs] at hlog
  unfold faltingsHeightInt
  linarith

-- Project 10 · P.M16585 · lines 40–77
/-- `CurveAreaBoundImpliesFaltingsHeightIntBound` holds. -/
theorem faltingsHeightIntBound_of_curveAreaBound : CurveAreaBoundImpliesFaltingsHeightIntBound := by
  intro hA hG ε K hε hε' hK hN W hΔ hW
  have hS := hG ε K hε hε' hK hN W hΔ hW
  set s := invariantMax (W.map (Int.castRingHom ℂ))
  have hsize : s = max (|(W.c₄ : ℝ)| ^ 3) ((W.c₆ : ℝ) ^ 2) := invariantMax_map W
  have hΔpos : 0 < |(W.Δ : ℝ)| := abs_pos.mpr (by exact_mod_cast hΔ)
  have hs : 0 < s := by
    have := discriminant_le_two_mul_max W
    rw [← hsize] at this
    linarith
  have hM :
      s ≤ 6 ^ 12 * (K * (36 * (curveWeightedRadical W : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
    refine le_trans ?_ hS
    rw [hsize]
    push_cast
    exact le_max_left _ _
  have h5 : 0 < 1 - 5 * ε := by linarith
  have hrad : 0 < (curveWeightedRadical W : ℝ) := by
    rcases (Nat.cast_nonneg (curveWeightedRadical W) : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero, zero_rpow (by linarith), mul_zero,
        zero_rpow (div_pos (by norm_num) h5).ne', mul_zero] at hM
      linarith
  have h36 : 0 < 36 * (curveWeightedRadical W : ℝ) := by positivity
  have hK0 : 0 < K := by linarith
  have hX : 0 < K * (36 * (curveWeightedRadical W : ℝ)) ^ (1 + ε) :=
    mul_pos hK0 (rpow_pos_of_pos h36 _)
  have hlog := log_le_log hs hM
  rw [log_mul (by positivity) (rpow_pos_of_pos hX _).ne', log_rpow hX, log_mul hK0.ne'
    (rpow_pos_of_pos h36 _).ne', log_rpow h36, log_pow] at hlog
  have hh := faltingsHeightInt_le_log_invariantMax hA W hΔ hs
  have key : (1 / 12 : ℝ) * (↑(12 : ℕ) * log 6 + 6 / (1 - 5 * ε) *
      (log K + (1 + ε) * log (36 * (curveWeightedRadical W : ℝ)))) =
      log 6 + (log K + (1 + ε) * log (36 * (curveWeightedRadical W : ℝ))) / (2 * (1 - 5 * ε)) := by
    field_simp
    push_cast
    ring
  linarith [key]

end SzpiroRationals
