/- Reading edition
Discharges the field and auxiliary hypotheses for Artin
meromorphy with a possible pole at 1, the Artin Riemann hypothesis
and holomorphy for nontrivial irreducible representations.
-/

import P.Zeta.C.ConditionalArtinHolomorphy
import P.Zeta.A.AuxiliaryStatementProof
import P.ZeroEstimates.F.FieldHypothesesAssembly

namespace ZetaTheory.Closed2

theorem artin_meromorphy : artinMeromorphyStatement :=
  ZetaTheory.Conditional.artin_meromorphy_of_hypotheses ZeroEstimates.Field.Quantitative2.main_hypotheses_hold auxiliary_statement_proof

theorem artin_riemann_hypothesis : artinRiemannHypothesis :=
  ZetaTheory.Conditional.artin_riemann_hypothesis_of_hypotheses ZeroEstimates.Field.Quantitative2.main_hypotheses_hold auxiliary_statement_proof

theorem holomorphyProof : artinHolomorphyStatement :=
  ZetaTheory.Conditional.holomorphyProof ZeroEstimates.Field.Quantitative2.main_hypotheses_hold auxiliary_statement_proof

end ZetaTheory.Closed2
