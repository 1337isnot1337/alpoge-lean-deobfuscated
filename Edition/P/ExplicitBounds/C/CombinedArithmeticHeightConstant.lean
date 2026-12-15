/- Reading edition
Defines the combined arithmetic height constant by substituting the explicit infinite
place, finite place and minor pair thresholds into the assembly formula.
-/

import P.ExplicitBounds.A.ArithmeticAuxiliaryDataRequirements

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2

def importedKappa28 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := combinedHeightThreshold infinitePlaceHeightThreshold importedKappa26 importedKappa27

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
