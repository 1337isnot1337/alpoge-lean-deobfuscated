/- Reading edition
Defines cotangent rows, the supremum of absolute values of specialized minors, a
logarithmic frame Jacobian, and two auxiliary growth bounds.
-/

module
public import P.Consequences.E.EffectiveChartLiftData
public import P.Consequences.L.LogarithmicChartMinorFamily

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta

variable {r : ℕ} {B : Finset (Fin (r + 1))}

def cotangentRows {k : Type} [Field k] [NumberField k] (Z : NormalizedFunctionField k r) {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ) : Fin ω.g → Fin Z.n → Z.K :=
  fun a i => Z.tripleForm ω a (Z.D i)

def chartMinorSup {k : Type} [Field k] [NumberField k] (Z : NormalizedFunctionField k r) {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : CotangentGenerators ρ) (t : Z.K) (e : ℕ) {F : Type} [Field F]
    (φ : ArithmeticCore.V.RationalPoint2 Z.K F) (v : AbsoluteValue F ℝ) (b : Fin (r + 1)) : ℝ :=
  ⨆ f : Z.chartMinors (cotangentRows Z ω) t e b, v (φ.val f)

def specializedLogDerivativeDet {k : Type} [Field k] [NumberField k] (Z : NormalizedFunctionField k r) (w : ChartVariable r B → Z.K)
    {F : Type} [Field F] (φ : ArithmeticCore.V.RationalPoint2 Z.K F) (I : Fin Z.n → ChartVariable r B) : F :=
  (Matrix.of fun j t => φ.val (Z.D j (w (I t))) / φ.val (w (I t))).det

def tenfoldGrowth (G : ℕ → ℕ) (m : ℕ) : ℕ := G^[10] m

def degreeAdjustedGrowthBound (G : ℕ → ℕ) (m d : ℕ) : ℕ := 2 * G (G^[12] m + d)

end Vojta

end ArithmeticResults.GeneratedCotangent2
