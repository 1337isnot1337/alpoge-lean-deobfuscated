/- Reading edition
The proof assembles computable bounds, four identities concerning sections, degrees, nodes
and ranks, the fibre characterization and the existence of a stable global model. An
imported equivalence converts these seven results into the public Bogomolov–Miyaoka–Yau
statement.
-/

import Statements.BogomolovMiyaokaYauDefinitions
import P.SurfaceInequalities.B.BmySchemeInequality
import P.SurfaceInequalities.E.EffectiveBmyCurveEstimates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYauBridge

theorem published_result : BogomolovMiyaokaYau.Statement :=
  ParshinBridge.iff.mpr ⟨ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.importedComputableBoundsProof,
    ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.section_degree_node_rank_identities.1,
    ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.section_degree_node_rank_identities.2.1,
    ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.section_degree_node_rank_identities.2.2.1,
    ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.section_degree_node_rank_identities.2.2.2,
    ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.importedFibreIdentitiesProof,
    ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.importedGlobalModelProof⟩

end BogomolovMiyaokaYauBridge
