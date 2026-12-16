/- Reading edition
Formulate eventual rational lift bounds for bounded integer inputs and box laws
in the arithmetic scale filter. At level j and radius z, allow degree at most
degreeSlope s · j · z + s.lam ^ c.
-/

import P.PrimeCoordinates.H.HeightTransferPushforwardsAndBoxEstimates
import P.Arithmetic.A.AsymptoticScaleFilterBounds
import P.PrimeCoordinates.Q.QuantitativePrimeTransferApproximation
import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.Scales.ScaleConfig]
open MetricCone
variable {A : ArithmeticModel} (d : DegreeTheory A) (n C₀ : ℕ)
def _root_.ArithmeticCore.Scales.HasBoundedInputLifts (j a c : ℕ) : Prop :=
    ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (V :
    SampleDomain → ℤ), HasUniformPrimePowerApproximations s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.budget n C₀ (ex n j)) →
  ∃ y, IsRat d y ((ArithmeticCore.Scales.scaleParam s) + 1) (s.lam ^ c) ∧
      ArithmeticCore.Scales.GoodApprox 𝒮 ((ArithmeticCore.Scales.invScaleParamPow s) a) ((ArithmeticCore.Scales.invScaleParamPow s) a) y
      (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
variable {n C₀}
def _root_.ArithmeticCore.Scales.HasBoxLawLifts {s : Sc} (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s)
    (x : ∀ p : PrimeInDyadicInterval C₀ s.J, (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, BoxLaw s.J z L → ∃ y, IsRat d y ((ArithmeticCore.Scales.scaleParam s) + 1) D ∧
      ArithmeticCore.Scales.GoodApprox 𝒮 ε ε y x L
def _root_.ArithmeticCore.Scales.degreeSlope (s : Sc) : ℝ :=
    (1 + 3 / √(ArithmeticCore.Scales.scaleParam s)) * lo (ArithmeticCore.Scales.etaOfScale s) s.lam *
    windowLogWidth (ArithmeticCore.Scales.etaOfScale s)
variable (n C₀)
def _root_.ArithmeticCore.Scales.HasLinearBoxLiftBound (C₁ : ℝ) (j a c : ℕ) : Prop :=
    ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (z : ℝ),
    10 * s.logSizeBound n C₀ ≤ z →
  z ≤ C₁ * s.J → ArithmeticCore.Scales.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G j) z ((ArithmeticCore.Scales.invScaleParamPow s) a)
      ((ArithmeticCore.Scales.degreeSlope s) * j * z + s.lam ^ c)
end AuxiliaryTheory.PrimeCoordinates
