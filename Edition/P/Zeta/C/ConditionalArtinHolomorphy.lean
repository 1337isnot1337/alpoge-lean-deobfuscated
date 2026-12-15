/- Reading edition
Derives a Galois-level condition from the main field hypotheses and an auxiliary
statement, then deduces Artin holomorphy, its variant, and its Dedekind form.
-/

import P.Zeta.C.ClassicalZeroFreeImplications
import P.Zeta.F.FrobeniusShareLayeredCorrelation
import P.ZeroEstimates.F.FieldCriterionFromMainHypotheses

namespace ZetaTheory.Conditional

theorem galois_condition_of_hypotheses (h : ZeroEstimates.Field.Quantitative2.MainHypotheses) (hq : profileFamilyStatement) :
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare L)) → layeredCorrelationBound (ZeroEstimates.frobeniusShare L) :=
  fun L _ _ _ hD => frobeniusShare_layered_bound L (ZeroEstimates.Field.Quantitative2.unbounded_limit_data_of_hypotheses h L) hq hD

theorem artin_holomorphy_dedekind_of_hyps (h : ZeroEstimates.Field.Quantitative2.MainHypotheses) (hq : profileFamilyStatement) : artinMeromorphyStatement :=
  ZetaTheory.Classical.artin_holomorphy_dedekind_of_bound (ZeroEstimates.Field.Quantitative2.field_criterion_of_main_hypotheses h) (galois_condition_of_hypotheses h hq)

theorem artin_holomorphy_variant_of_hyps (h : ZeroEstimates.Field.Quantitative2.MainHypotheses) (hq : profileFamilyStatement) : artinRiemannHypothesis :=
  ZetaTheory.Classical.artin_holomorphy_variant_of_bound (ZeroEstimates.Field.Quantitative2.field_criterion_of_main_hypotheses h) (galois_condition_of_hypotheses h hq)

theorem holomorphyProof (h : ZeroEstimates.Field.Quantitative2.MainHypotheses) (hq : profileFamilyStatement) : artinHolomorphyStatement :=
  ZetaTheory.Classical.artin_holomorphy_of_bound (ZeroEstimates.Field.Quantitative2.field_criterion_of_main_hypotheses h) (galois_condition_of_hypotheses h hq)

end ZetaTheory.Conditional
