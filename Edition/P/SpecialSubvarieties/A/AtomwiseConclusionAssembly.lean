/- Reading edition
Derives a conditional conclusion by converting the joint hypothesis and applying a result
for every atom through a general reduction.
-/

import P.SpecialSubvarieties.D.DoubleExponentialReductionChoice
import P.SpecialPoints.A.ArithmeticBoundsFromAbelianVarietyInputs

theorem MainResult2.importedPureAnyModelBoundsProof : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds → PureShimuraBounds2.ArithmeticIntersectionBounds := fun h =>
  ZilberPinkAssembly4.exists_reduction_with_double_exp_bound h fun F ok al => PureShimuraBounds2.ProjectiveModelReduction.everyAtom.importedPureAnyModelBoundsProof (PureShimuraBounds2.J.to_combined_input h) F ok al (ZilberPinkAssembly4.basic_companion h)
