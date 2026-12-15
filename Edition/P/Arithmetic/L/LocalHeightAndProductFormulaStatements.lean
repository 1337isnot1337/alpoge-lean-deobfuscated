/- Reading edition
Defines local decomposition and finite support statements for polynomial heights, the
number field product formula, inverse natural numbers and place-dependent coordinate
selections.
-/

module
public import P.Arithmetic.L.LocalFrameLogarithmicCorrections

@[expose] public section

noncomputable section
namespace ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2
open Polynomial NumberField Module ArithmeticCore.ReciprocalDifferenceHeights.Frame

def PolynomialHeightDecomposition : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), weightedCenteredCoefficients g ≠ 0 →
  (Function.support fun w : FinitePlace F => Real.log (coefficientValueSup w.1 g)).Finite ∧
    (g.natDegree.factorial : ℝ) * centeredPolynomialHeight g =
      ∑ v : InfinitePlace F, v.mult * Real.log (coefficientValueSup v.1 g) + ∑ᶠ w : FinitePlace F, Real.log (coefficientValueSup w.1 g)

def LogProductFormula2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  (Function.support fun w : FinitePlace F => Real.log (w x)).Finite ∧
    ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def InverseNatFiniteLogSum : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 1 ≤ n →
  (Function.support fun w : FinitePlace F => Real.log (max 1 (w (n : F)⁻¹))).Finite ∧
    ∑ᶠ w : FinitePlace F, Real.log (max 1 (w (n : F)⁻¹)) = finrank ℚ F * Real.log n

def SelectedCoordinateFiniteLogSupport : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Finite ι] (x : ι → F),
  (∀ i, x i ≠ 0) → ∀ q : FinitePlace F → ι, (Function.support fun w : FinitePlace F => Real.log (w (x (q w)))).Finite

end ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2
