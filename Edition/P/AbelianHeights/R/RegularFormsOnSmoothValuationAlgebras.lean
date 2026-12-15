/- Reading edition
States that a regular top form, after scaling, is expressible with coefficients in any
smooth valuation-type subalgebra containing the base number field.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.RegularFormAtPlaces
open NumberField Neron2 Dual

def RegularOnSmoothSubalgebra : Prop := DistanceBounds → forallNumberFieldModels fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : ImportedTopFormModel L K g)
  (O : Subalgebra (𝓞 L) K), isEverywhereRegular (ψ m.coeff) (fun j => ψ (m.coord j)) → IsSmoothPlace2 L O →
    (∀ c : L, algebraMap L K c ∈ O) → RegularOn2 L (O : Set K) (m.formIn2 L K)

end ArithmeticCore.AbelianHeights2.Semistable2.RegularFormAtPlaces
