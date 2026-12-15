/- Reading edition
Supplies a uniform prime selection from imported constants and deduces that twice the
height of theta-related points is bounded by (g+ε)·log|disc L| plus a constant.
-/

import P.AbelianHeights.T.ThetaHeightDiscriminantFromSelectionPart2
import P.Arithmetic.E.EffectiveAbcFromExplicitVanishingBounds

namespace ArithmeticCore.AbelianHeights2

theorem uniform_prime_selection : ArithmeticCore.UniformSelection.Core.ExistsSelectionBound :=
  fun ι κ φ _ _ _ n s k h₁ h₂ h₃ h₄ h₅ h₆ =>
    ⟨ArithmeticCore.E.importedConstantZero k, ArithmeticCore.E.importedConstantZero k, ArithmeticCore.uniform_integer_vanishing ι κ φ n s k h₁ h₂ h₃ h₄ h₅ h₆⟩

theorem theta_height_discriminant_bound : thetaHeightDiscriminantBound :=
  theta_height_discr_bound_of_selection uniform_prime_selection

end ArithmeticCore.AbelianHeights2
