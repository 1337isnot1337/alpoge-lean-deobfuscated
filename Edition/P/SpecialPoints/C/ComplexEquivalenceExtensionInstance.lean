/- Reading edition
Instantiates the general equivalence extension result for the complex structure, using the
scaling compatibility and equality core lemmas.
-/

import P.SpecialPoints.E.EquivalenceExtensionViaClosures
import P.SpecialPoints.P.PairedFieldExtensionCompatibility

set_option autoImplicit false
namespace PureShimuraBounds2.FieldClosureComparison
theorem complex_equivalence_extension : K.complexEquivalenceExtension := equivalence_extension_of_closure (T := complexEquality) (fun _ => comparison_unique2) fun _ _ => equality_core_holds
end PureShimuraBounds2.FieldClosureComparison
