/- Reading edition
Defines the height of a vector under adelic restriction data as the normalized finite sum
over places of logarithms of maximal twisted coordinate sizes.
-/

import P.Arithmetic.U.UltraproductHeightSystems

section

noncomputable section
namespace ArithmeticCore.UltraproductHeights
open Module Real NumberField Matrix StatementData
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

namespace AdelicWeightedBasis
variable (g : AdelicWeightedBasis K n)
def normalizedWeightedHeight (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) /
    finrank ℚ K
end AdelicWeightedBasis

end ArithmeticCore.UltraproductHeights
