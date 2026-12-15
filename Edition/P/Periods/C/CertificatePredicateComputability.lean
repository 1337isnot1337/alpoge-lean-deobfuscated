/- Reading edition
Combines computable algebraic number arithmetic, weighted tuple bounds, and inertia tests
to establish computability of the certificate predicates.
-/

import P.Periods.C.ComputabilityOfWeightedTupleBounds
import P.Periods.C.ComputableAlgebraicSpanTests
import P.Periods.D.DecidableHeightTableConditions
import P.Periods.D.DecidingInertiaFixityByDiscriminants

namespace PeriodLatticeRealization

theorem computable_certificate_predicates [Primcodable AbelianVarietyGalois.AlgNumbers] (field : fieldOpsComputable) : ComputableCertificatePredicates :=
  have : Computable2.tailComplementSum.ComputableArith := ⟨field.1, field.2⟩
  ⟨computable_good_table_condition, computable_weighted_tuple_bound, computable_inertia_fixed computable_weighted_tuple_bound field,
    Computable2.GaloisConjugacy.computable_mem_gen Computable2.listConjugacy_decidable, computablePred_list_mem_span, computablePred_orthogonal_eq_span⟩

end PeriodLatticeRealization
