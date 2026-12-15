/- Reading edition
Formulates uniform bounds for the sum of logarithmic norms at bad finite places and for
the height of a coordinate satisfying a monic curve equation.
-/

module
public import P.Arithmetic.U.UniversalMonicCurveSpecialization

@[expose] public section

noncomputable section
namespace ArithmeticCore.ReciprocalDifferenceHeights.Frame.RelativeHeightBounds
open Polynomial NumberField Height Module

open Classical in
def badPlaceLogNormBound : Prop := ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin M → F), (monicPolynomial2 b).Separable →
    (∑ᶠ w : FinitePlace F, if IsGoodFinitePlace N (monicPolynomial2 b) w then 0 else Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      C * (∑ j, logHeight₁ (b j) + finrank ℚ F)

def curveCoordinateHeightBound : Prop := ∀ M N : ℕ, 1 ≤ N → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (b : Fin M → F)
  (t y : F), y ^ N = (monicPolynomial2 b).eval t →
    logHeight₁ y ≤ M * logHeight₁ t + ∑ j, logHeight₁ (b j) + C * finrank ℚ F

end ArithmeticCore.ReciprocalDifferenceHeights.Frame.RelativeHeightBounds
