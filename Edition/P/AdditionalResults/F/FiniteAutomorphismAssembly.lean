/- Reading edition
Packages the finiteness of the automorphism group of a general-type field extension over
an algebraically closed base into the named statement, given the required auxiliary
hypotheses.
-/

import P.AdditionalResults.S.SubfieldDescentAndFinitenessPipeline
import P.AdditionalResults.A.AutomorphismFinitenessForGeneralType
set_option autoImplicit false

namespace UniformBounds2.AlgebraicExtensionComparison

theorem finite_automorphisms_statement : UniformBounds2.GeneralTypeAutFiniteStep := fun _ sub hSubInput vec derivation_space_properties_proof _ _ _ _ _ _ cl gt => A.fin sub hSubInput vec derivation_space_properties_proof cl gt

end UniformBounds2.AlgebraicExtensionComparison
