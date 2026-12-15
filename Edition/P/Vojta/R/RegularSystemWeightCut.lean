/- Reading edition
Defines the assertion that a vanishing polynomial remaining nonzero after coefficient
extension admits an iterated partial derivative that removes one free variable while
preserving regularity.
-/

import P.Vojta.I.ImportedModelAndStateSizeBounds

section

noncomputable section
namespace ArithmeticCore.V.Vojta.QuantitativeMatrixDescent
open StatementData NumberField MvPolynomial Module

def CutOutInWeight2 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F]
    [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), IsRegularSystemAt T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤
      μ.totalDegree ∧
    IsRegularSystemAt (T.erase j) (Function.update ρ j
        (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

end ArithmeticCore.V.Vojta.QuantitativeMatrixDescent
