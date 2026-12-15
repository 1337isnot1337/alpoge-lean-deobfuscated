/- Reading edition
Defines the local weight at a prime as the infimum of 2g−2 and spread penalties of
achievable singular masses, states its basic bounds, and states a degree-gap estimate
weighted by these local quantities.
-/

import P.SurfaceInequalities.L.LocalSpreadWeightVolumeBounds
import P.SurfaceInequalities.L.LocalReductionWeightsAndDegreeBound

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Module NumberField IsDedekindDomain SmoothCurveData

variable {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F) (l : HeightOneSpectrum (𝓞 F))

def localSpreadWeight : ℝ :=
  sInf (insert (2 * C.genus2 - 2 : ℝ) (rescalingBound C.genus2 '' {s | HasModelWithSingularMass C (l.valuation F).valuationSubring s}))

def LocalSpreadWeightBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) (l : HeightOneSpectrum (𝓞 F)),
  2 ≤ C.genus2 → 0 ≤ localSpreadWeight C l ∧ localSpreadWeight C l ≤ cappedLocalBound C l ∧
    ∀ s, HasModelWithSingularMass C (l.valuation F).valuationSubring s → localSpreadWeight C l ≤ rescalingBound C.genus2 s

def DegreeGapLocalWeightBound : Prop := ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (C : SmoothCurveData F), finrank ℚ F ≤ d → C.genus2 = g → degree3 C 2 - degree3 C 1 ≤ (2 * g - 2 + ε) * Real.log |(discr F : ℝ)| +
    ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), (localSpreadWeight C l + ε) * Real.log (Ideal.absNorm l.asIdeal) + A

end ArithmeticCore.BogomolovMiyaokaYauTheory
