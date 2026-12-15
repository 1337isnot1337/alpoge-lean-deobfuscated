/- Reading edition
Discharges the hypotheses of the conditional Artin holomorphy results using the proved
main hypotheses and auxiliary statement, yielding the three holomorphy statements
unconditionally.
-/

import P.Zeta.C.ConditionalArtinHolomorphy
import P.Zeta.A.AuxiliaryStatementProof
import P.ZeroEstimates.F.FieldHypothesesAssembly

namespace ZetaTheory.Closed2

theorem artin_holomorphy_dedekind_of_hyps : artinMeromorphyStatement :=
  ZetaTheory.Conditional.artin_holomorphy_dedekind_of_hyps ZeroEstimates.Field.Quantitative2.main_hypotheses_hold auxiliary_statement_proof

theorem artin_holomorphy_variant_of_hyps : artinRiemannHypothesis :=
  ZetaTheory.Conditional.artin_holomorphy_variant_of_hyps ZeroEstimates.Field.Quantitative2.main_hypotheses_hold auxiliary_statement_proof

theorem holomorphyProof : artinHolomorphyStatement :=
  ZetaTheory.Conditional.holomorphyProof ZeroEstimates.Field.Quantitative2.main_hypotheses_hold auxiliary_statement_proof

end ZetaTheory.Closed2
