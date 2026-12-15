import SzpiroRationals
import SzpiroRationals.ConductorComparison

/-!
# The bound for the invariants in terms of the conductor

Reading edition of project 10, `P.M66928`, lines 14–15, and `P.M75345`, lines 21–49, with an
adaptation of the first conclusion of `P.M75345`, lines 63–97.

`sizeRoot ε K N` is `6 (K (36 N)^(1+ε))^(1 / (2 (1 − 5ε)))`. For `ε < 1/5` and `1 ≤ K`, its
twelfth power is the right side of `ExplicitInvariantPowerBound ε K` with the weighted radical
replaced by `N`.

`invariantBound_of_abc_of_conductor` assumes `WeightedRadicalDividesConductor`, `0 < ε`,
`ε < 1/5`, `1 ≤ K` and `NaturalInequalityAt ε K`. For every globally minimal integral `W`
with `Δ ≠ 0` and conductor `N`, it proves
`max(|c₄|³, c₆², 1728 |Δ|) ≤ sizeRoot ε K N ^ 12`. The comparison gives
`curveWeightedRadical W ≤ N`, and for these `ε` and `K`, `sizeRoot ε K` is monotone.

The comparison is a hypothesis. `conductorComparison_of_tateData` proves it, as its first
component, under `OggFormula`, `TateNormalFormExists` and `AdditiveDiscValuationBound`.

The private declarations of the source are public here so that the checker can compare their
types.
-/

namespace SzpiroRationals

open RationalAbcReading Real

-- Project 10 · P.M66928 · lines 14–15
/-- `6 (K (36 N)^(1+ε))^(1 / (2 (1 − 5ε)))`, the same expression as
`SzpiroConjecture.Corollaries.sizeRoot` in the statement file. -/
noncomputable def sizeRoot (ε K : ℝ) (N : ℕ) : ℝ :=
  6 * (K * (36 * (N : ℝ)) ^ (1 + ε)) ^ (1 / (2 * (1 - 5 * ε)))

-- Project 10 · P.M75345 · lines 21–30
/-- For `0 < ε < 1/5` and `1 ≤ K`, `sizeRoot ε K` is monotone in `N`. -/
theorem sizeRoot_mono {ε K : ℝ} (hε : 0 < ε) (hε5 : ε < 1 / 5) (hK : 1 ≤ K) {a b : ℕ}
    (hab : a ≤ b) : sizeRoot ε K a ≤ sizeRoot ε K b := by
  have he : 0 ≤ 1 / (2 * (1 - 5 * ε)) := by
    have : 0 < 2 * (1 - 5 * ε) := by linarith
    positivity
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h36 : (0 : ℝ) ≤ 36 * (a : ℝ) := by positivity
  unfold sizeRoot
  gcongr

-- Project 10 · P.M75345 · lines 32–38
/-- For `1 ≤ K` and `1 ≤ a`, `sizeRoot ε K a` is positive. -/
theorem sizeRoot_pos {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) : 0 < sizeRoot ε K a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_pos (by linarith) (rpow_pos_of_pos (by positivity) _)
  unfold sizeRoot
  positivity

-- Project 10 · P.M75345 · lines 40–49
/-- For `ε < 1/5` and `1 ≤ K`,
`sizeRoot ε K a ^ 12 = 6 ^ 12 (K (36 a)^(1+ε))^(6 / (1 − 5ε))`. -/
theorem sizeRoot_pow_twelve {ε K : ℝ} (hε5 : ε < 1 / 5) (hK : 1 ≤ K) (a : ℕ) :
    sizeRoot ε K a ^ 12 = 6 ^ 12 * (K * (36 * (a : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
  have hX : 0 ≤ K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have h5 : (1 - 5 * ε) ≠ 0 := by linarith
  rw [sizeRoot, mul_pow, ← rpow_natCast (_ ^ _), ← rpow_mul hX]
  congr 2
  push_cast
  field_simp
  ring

-- Not a source declaration · adapted. P.M75345, lines 63–97, proves this bound (lines 71–75)
-- as the first of three conclusions, under the comparison and the Tamagawa bound `w093067`.
-- Lines 65–75 do not use the Tamagawa bound.
/-- Under `WeightedRadicalDividesConductor`, `0 < ε`, `ε < 1/5`, `1 ≤ K` and
`NaturalInequalityAt ε K`, every globally minimal integral `W` with `Δ ≠ 0` and conductor `N`
satisfies `max(|c₄|³, c₆², 1728 |Δ|) ≤ sizeRoot ε K N ^ 12`. -/
theorem invariantBound_of_abc_of_conductor (hT : WeightedRadicalDividesConductor)
    (ε K : ℝ) (hε : 0 < ε) (hε5 : ε < 1 / 5) (hK : 1 ≤ K) (habc : NaturalInequalityAt ε K)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    (N : ℕ) (hN : N = conductor (W.baseChange ℚ)) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ sizeRoot ε K N ^ 12 := by
  obtain ⟨hN1, hdvd⟩ := hT W hΔ hW
  rw [← hN] at hN1 hdvd
  have hle : curveWeightedRadical W ≤ N := Nat.le_of_dvd (by omega) hdvd
  have hpos : 1 ≤ curveWeightedRadical W := Nat.pos_of_dvd_of_pos hdvd (by omega)
  refine (explicitInvariantPowerBound_of_abc hε hε5 hK habc W hΔ hW).trans ?_
  rw [← sizeRoot_pow_twelve hε5 hK]
  exact pow_le_pow_left₀ (sizeRoot_pos hK hpos).le (sizeRoot_mono hε hε5 hK hle) 12

-- Not a source declaration. With the three local facts about Tate forms in place of the
-- comparison, through the first component of `conductorComparison_of_tateData`.
example (hOgg : OggFormula) (hTate : TateNormalFormExists) (hAdd : AdditiveDiscValuationBound)
    (ε K : ℝ) (hε : 0 < ε) (hε5 : ε < 1 / 5) (hK : 1 ≤ K) (habc : NaturalInequalityAt ε K)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) :
    ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      sizeRoot ε K (conductor (W.baseChange ℚ)) ^ 12 :=
  invariantBound_of_abc_of_conductor (conductorComparison_of_tateData hOgg hTate hAdd).1
    ε K hε hε5 hK habc W hΔ hW _ rfl

end SzpiroRationals
