import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SzpiroRationals.Basic

/-!
# The definitions of the analytic bound

Reading edition of project 10, `P.M22568`, lines 10–11, 13, 23, 25–26, 81–85, 89–90, 92–93, 95
and 187–188. The names `twoCubic`, `curveArea` and `faltingsHeightInt` are those of
`SzpiroConjectureSharp.Corollaries` in the statement file `Statements.SzpiroConjectureSharp`
(lines 89–90, 92 and 94–95 in the numbering of the archive). The other names are ours.

`CurveAreaIntegrable`, `CurveAreaLowerBound`, `IntegrableImpliesCurveAreaLowerBound`,
`AbcImpliesFaltingsHeightIntBound` and `CurveAreaBoundImpliesFaltingsHeightIntBound` are
statements. Their proofs are in `CubicIntegrability.lean`, `CurveAreaLowerBound.lean`,
`FaltingsHeightIntBound.lean` and `AnalyticBound.lean`.
-/

namespace SzpiroRationals

open RationalAbcReading Real MeasureTheory

-- Project 10 · P.M22568 · lines 10–11
/-- `4 x³ + b₂ x² + 2 b₄ x + b₆` for a Weierstrass curve `W` over a commutative ring and `x`
in that ring. -/
def twoCubic {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

-- Project 10 · P.M22568 · lines 13–13
/-- For `W` over `ℂ`, `2 ∫ x : ℂ, ‖twoCubic W x‖⁻¹` (by the convention of `∫`, `0` if the
integrand is not integrable). -/
noncomputable def curveArea (W : WeierstrassCurve ℂ) : ℝ := 2 * ∫ x : ℂ, ‖twoCubic W x‖⁻¹

-- Project 10 · P.M22568 · lines 23–23
/-- For `W` over `ℂ`, `max (‖c₄‖³) (‖c₆‖²)`. -/
noncomputable def invariantMax (W : WeierstrassCurve ℂ) : ℝ := max (‖W.c₄‖ ^ 3) (‖W.c₆‖ ^ 2)

-- Project 10 · P.M22568 · lines 25–26
/-- For `W` over `ℤ`, `-(1/2) · log (curveArea W')`, where `W'` is `W` mapped to `ℂ`. -/
noncomputable def faltingsHeightInt (W : WeierstrassCurve ℤ) : ℝ :=
  -(1 / 2) * log (curveArea (W.map (Int.castRingHom ℂ)))

-- Project 10 · P.M22568 · lines 81–85
/-- For `0 < ε < 1/5`, `1 ≤ K` and `NaturalInequalityAt ε K`, every globally minimal integral
`W` with `Δ ≠ 0` satisfies
`faltingsHeightInt W ≤ log 6 + (log K + (1 + ε) log (36 Q)) / (2 (1 − 5ε))`, where
`Q = curveWeightedRadical W`. -/
def AbcImpliesFaltingsHeightIntBound : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K →
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsGloballyMinimal W →
      faltingsHeightInt W ≤
        log 6 + (log K + (1 + ε) * log (36 * (curveWeightedRadical W : ℝ))) / (2 * (1 - 5 * ε))

-- Project 10 · P.M22568 · lines 89–90
/-- For every `W` over `ℂ` with `Δ ≠ 0`, `x ↦ ‖twoCubic W x‖⁻¹` is integrable on `ℂ`. -/
def CurveAreaIntegrable : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → Integrable fun x : ℂ => ‖twoCubic W x‖⁻¹

-- Project 10 · P.M22568 · lines 92–93
/-- For every `W` over `ℂ` with `Δ ≠ 0`, `invariantMax W ^ (-1/6) ≤ curveArea W`. -/
def CurveAreaLowerBound : Prop :=
  ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 → invariantMax W ^ (-(1 / 6 : ℝ)) ≤ curveArea W

-- Project 10 · P.M22568 · lines 95–95
/-- `CurveAreaIntegrable` implies `CurveAreaLowerBound`. -/
def IntegrableImpliesCurveAreaLowerBound : Prop := CurveAreaIntegrable → CurveAreaLowerBound

-- Project 10 · P.M22568 · lines 187–188
/-- `CurveAreaLowerBound` and the bound `ExplicitInvariantPowerBound ε K` for every `ε` and `K`
with `0 < ε < 1/5`, `1 ≤ K` and `NaturalInequalityAt ε K` imply
`AbcImpliesFaltingsHeightIntBound`. -/
def CurveAreaBoundImpliesFaltingsHeightIntBound : Prop :=
  CurveAreaLowerBound →
    (∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K →
      ExplicitInvariantPowerBound ε K) →
    AbcImpliesFaltingsHeightIntBound

end SzpiroRationals
