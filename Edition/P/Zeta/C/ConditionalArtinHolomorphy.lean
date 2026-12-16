/- Reading edition
Uses the main field hypotheses and a profile estimate to deduce
Artin meromorphy, the Artin Riemann hypothesis and Artin holomorphy.
-/

import P.Zeta.C.ClassicalZeroFreeImplications
import P.Zeta.F.FrobeniusShareLayeredCorrelation
import P.ZeroEstimates.F.FieldCriterionFromMainHypotheses

namespace ZetaTheory.Conditional

theorem galois_condition_of_hypotheses (h : ZeroEstimates.Field.Quantitative2.MainHypotheses) (hq : profileFamilyStatement) :
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare L)) → layeredCorrelationBound (ZeroEstimates.frobeniusShare L) :=
  fun L _ _ _ hD => frobeniusShare_layered_bound L (ZeroEstimates.Field.Quantitative2.unbounded_limit_data_of_hypotheses h L) hq hD

theorem artin_meromorphy_of_hypotheses (h : ZeroEstimates.Field.Quantitative2.MainHypotheses) (hq : profileFamilyStatement) : artinMeromorphyStatement :=
  ZetaTheory.Classical.artin_meromorphy_of_zero_free_and_correlation_bounds (ZeroEstimates.Field.Quantitative2.field_criterion_of_main_hypotheses h) (galois_condition_of_hypotheses h hq)

theorem artin_riemann_hypothesis_of_hypotheses (h : ZeroEstimates.Field.Quantitative2.MainHypotheses) (hq : profileFamilyStatement) : artinRiemannHypothesis :=
  ZetaTheory.Classical.artin_riemann_hypothesis_of_zero_free_and_correlation_bounds (ZeroEstimates.Field.Quantitative2.field_criterion_of_main_hypotheses h) (galois_condition_of_hypotheses h hq)

theorem holomorphyProof (h : ZeroEstimates.Field.Quantitative2.MainHypotheses) (hq : profileFamilyStatement) : artinHolomorphyStatement :=
  ZetaTheory.Classical.artin_holomorphy_of_bound (ZeroEstimates.Field.Quantitative2.field_criterion_of_main_hypotheses h) (galois_condition_of_hypotheses h hq)

end ZetaTheory.Conditional
