/- Reading edition
Defines the rational function field over the algebraic numbers and establishes its curve
model instance using the transcendental generator.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.A.AffineHeightAndPlaceApproximation
import P.AdditionalResults.P.ProjectiveLineOrbitIndexSets
import P.AdditionalResults.R.ReturnTimesProgressionStatement
set_option autoImplicit false
open Filter IntermediateField ArithmeticBackground SupportingFramework
open scoped ENNReal Classical
noncomputable section
namespace SupplementaryContext
abbrev F : Type := RatFunc AlgNumbers
instance : OneVariableFunctionField AlgNumbers F := of_adjoin_eq_top RatFunc.transcendental_X RatFunc.adjoin_X
section
end
end SupplementaryContext
