import SzpiroRationals.ConductorBound
import SzpiroRationals.CubicIntegrability
import SzpiroRationals.CurveAreaLowerBound
import SzpiroRationals.FaltingsHeightIntBound

/-!
# `faltingsHeightInt` in terms of the conductor

Reading edition of project 10, `P.M74488`, lines 54–58, `P.M74234`, lines 58–60, and `P.M75345`,
lines 51–61, with an adaptation of the second conclusion of `P.M75345`, lines 63–97.

`faltingsHeightIntBound_of_steps` (`P.M74488`) deduces `AbcImpliesFaltingsHeightIntBound` from
`CurveAreaIntegrable`, `IntegrableImpliesCurveAreaLowerBound`, the four steps of the root module
and `CurveAreaBoundImpliesFaltingsHeightIntBound`. `abcImpliesFaltingsHeightIntBound`
(`P.M74234`) applies it to their proofs. `log_sizeRoot` (`P.M75345`) computes
`log (sizeRoot ε K a)`.

`faltingsHeightInt_le_log_sizeRoot` assumes `WeightedRadicalDividesConductor`, `0 < ε`, `ε < 1/5`,
`1 ≤ K` and `NaturalInequalityAt ε K`. For every globally minimal integral `W` with `Δ ≠ 0` and
conductor `N`, it proves `faltingsHeightInt W ≤ log (sizeRoot ε K N)`.

The private declaration of the source is public here so that the checker can compare its type.
-/

namespace SzpiroRationals

open RationalAbcReading Real

-- Project 10 · P.M74488 · lines 54–58
/-- From `CurveAreaIntegrable`, `IntegrableImpliesCurveAreaLowerBound`, the four statements
`AbcBoundImpliesGcdScaledBound`, `GcdScaledAbcImpliesRadicalPowerBound`,
`MinimalModelCommonScaleBound`, `RadicalPowerImpliesInvariantPower`, and
`CurveAreaBoundImpliesFaltingsHeightIntBound`, `AbcImpliesFaltingsHeightIntBound` follows. -/
theorem faltingsHeightIntBound_of_steps (hIntegrable : CurveAreaIntegrable)
    (hLower : IntegrableImpliesCurveAreaLowerBound)
    (hInt : AbcBoundImpliesGcdScaledBound) (hRadical : GcdScaledAbcImpliesRadicalPowerBound)
    (hScale : MinimalModelCommonScaleBound)
    (hInvariant : RadicalPowerImpliesInvariantPower)
    (hTop : CurveAreaBoundImpliesFaltingsHeightIntBound) : AbcImpliesFaltingsHeightIntBound :=
  hTop (hLower hIntegrable) fun ε K hε hε' hK h ↦
    hInvariant ε K hε hε' hK hScale (hRadical ε K hε hε' hK (hInt ε K h))

-- Project 10 · P.M74234 · lines 58–60
/-- `AbcImpliesFaltingsHeightIntBound` holds. -/
theorem abcImpliesFaltingsHeightIntBound : AbcImpliesFaltingsHeightIntBound :=
  faltingsHeightIntBound_of_steps curveAreaIntegrable curveAreaLowerBound_of_integrable
    gcdScaledAbcBound_of_abc
    primitiveRadicalPowerBound_of_gcdScaledAbc minimalModelCommonScaleBound
    invariantPowerBound_of_radicalPowerBound faltingsHeightIntBound_of_curveAreaBound

-- Project 10 · P.M75345 · lines 51–61
/-- For `1 ≤ K` and `1 ≤ a`,
`log (sizeRoot ε K a) = log 6 + (log K + (1 + ε) log (36 a)) / (2 (1 − 5ε))`. -/
theorem log_sizeRoot {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) :
    log (sizeRoot ε K a) =
      log 6 + (log K + (1 + ε) * log (36 * (a : ℝ))) / (2 * (1 - 5 * ε)) := by
  have ha' : (0 : ℝ) < 36 * a := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have hK0 : 0 < K := by linarith
  have hX : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) := mul_pos hK0 (rpow_pos_of_pos ha' _)
  rw [sizeRoot, log_mul (by norm_num) (rpow_pos_of_pos hX _).ne', log_rpow hX,
    log_mul hK0.ne' (rpow_pos_of_pos ha' _).ne', log_rpow ha']
  ring

-- Not a source declaration · adapted. P.M75345, lines 63–97, proves this bound (lines 77–79)
-- as the second of three conclusions. Lines 65–69 are re-derived here. The Tamagawa bound, bound
-- at line 64, is used only at line 89, so it is not a hypothesis here.
/-- Under `WeightedRadicalDividesConductor`, `0 < ε`, `ε < 1/5`, `1 ≤ K` and
`NaturalInequalityAt ε K`, every globally minimal integral `W` with `Δ ≠ 0` and conductor `N`
satisfies `faltingsHeightInt W ≤ log (sizeRoot ε K N)`. -/
theorem faltingsHeightInt_le_log_sizeRoot (hT : WeightedRadicalDividesConductor)
    (ε K : ℝ) (hε : 0 < ε) (hε5 : ε < 1 / 5) (hK : 1 ≤ K) (habc : NaturalInequalityAt ε K)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W)
    (N : ℕ) (hN : N = conductor (W.baseChange ℚ)) :
    faltingsHeightInt W ≤ log (sizeRoot ε K N) := by
  obtain ⟨hN1, hdvd⟩ := hT W hΔ hW
  rw [← hN] at hN1 hdvd
  have hle : curveWeightedRadical W ≤ N := Nat.le_of_dvd (by omega) hdvd
  have hpos : 1 ≤ curveWeightedRadical W := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hmono := sizeRoot_mono hε hε5 hK hle
  refine (abcImpliesFaltingsHeightIntBound ε K hε hε5 hK habc W hΔ hW).trans ?_
  rw [← log_sizeRoot hK hpos]
  exact log_le_log (sizeRoot_pos hK hpos) hmono

end SzpiroRationals
