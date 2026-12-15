/- Reading edition
Derives uniform finite witnesses for leading monomial bounds under arbitrary field
specializations by taking the prescribed coefficient ideal to be zero.
-/

import P.AdditionalResults.U.UltrafilterSpecializationAndHeights
import P.AdditionalResults.F.FiniteDegreeWitnessesUnderSpecialization

set_option autoImplicit false
namespace Diophantine3.SpecializationDegreeWitnesses

theorem finite_specialization_test : Diophantine3.SpecializationStatements.FiniteSpecializationDegreeWitnesses := fun _ k _ _ _ _ _ m J => by
  obtain ⟨G, f, h⟩ := finite_degree_witnesses_mod_ideal (k := k) m J ⊥
  exact ⟨f.toFinset, fun φ p q z => (h φ bot_le p q z).imp fun _ a => ⟨f.mem_toFinset.2 a.1, a.2⟩⟩

end Diophantine3.SpecializationDegreeWitnesses
