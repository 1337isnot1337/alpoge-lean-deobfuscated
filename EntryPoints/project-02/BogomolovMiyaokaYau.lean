import Statements.BogomolovMiyaokaYauDefinitions
import P.M04018
import P.M09252

/-!
The proof assembles computable bounds, four identities concerning sections, degrees,
nodes and ranks, the fibre characterization and the existence of a stable global model.
An imported equivalence converts these seven results into the public
Bogomolov–Miyaoka–Yau statement.

Source · project-02 · Statements.BogomolovMiyaokaYauProved · lines 1–19
-/

namespace ReadingEdition.BogomolovMiyaokaYauAdapter

open w164065 renaming
  iff → bogomolovMiyaokaYauStatementIff
open w439130.w893729.w052580 renaming
  w168218 → importedComputableBoundsProof,
  w395860 → importedSectionDegreeNodeAndRankProofs,
  w258732 → importedFibreIdentitiesProof,
  w538445 → importedGlobalModelProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYauProof

theorem proveBogomolovMiyaokaYau : BogomolovMiyaokaYau.Statement :=
  -- The reverse implication reduces the public statement to the conjunction of the
  -- imported results.
  bogomolovMiyaokaYauStatementIff.mpr ⟨importedComputableBoundsProof,
    -- Successive projections extract the section, degree, node and rank results in the
    -- order required by the statement.
    importedSectionDegreeNodeAndRankProofs.1,
    importedSectionDegreeNodeAndRankProofs.2.1,
    importedSectionDegreeNodeAndRankProofs.2.2.1,
    importedSectionDegreeNodeAndRankProofs.2.2.2,
    -- The fibre characterization and the existence of a stable model over the rationals
    -- supply the final two conjuncts.
    importedFibreIdentitiesProof,
    importedGlobalModelProof⟩

end BogomolovMiyaokaYauProof

end ReadingEdition.BogomolovMiyaokaYauAdapter
