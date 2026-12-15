/- Reading edition
Combines the environment of standing hypotheses, period coordinate topology, Zilber-Pink
type input and a torsion level bound to derive the finiteness theorem.
-/

import P.PureShimura.F.FiniteCoordinatesBoundAssembly
import P.PureShimura.A.AtypicalIntersectionAvoidance
import P.PureShimura.T.TranscendenceTransferAssembly
import P.PureShimura.I.ImageCardinalityAndEtaleLifting
import P.PureShimura.L.LocalApproximationFromThetaBases
import P.PureShimura.L.LocalApproximationFromFrames
import P.PureShimura.I.IntegerBasisAndProjectionBounds
import P.PureShimura.G.GradedAutomorphicFormFamilies
import P.PureShimura.E.EigenvalueAndSpanHeightBounds
import P.PureShimura.H.HomogenizationOfPolynomials
import P.PureShimura.D.DimensionStatementFromHeightBounds
import P.PureShimura.C.ClosedSetsAndInvariantSaturations

set_option autoImplicit false
namespace PureShimura2.FiniteCoords

theorem finiteness_companion (v : Environment) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) (zp : ZilberPink2) (hcLe2 : ∃ S, torsionLevelFromThreeBounds S) : MainStatements :=
  all v (stepFiber.eval2 v.k1_2 v.k2 v.tensor2) (GradedForms.optimalCount_holds v.idealUnit v.a2 v.n1 v.tensor2 v.hLower8 v.p2 v.hStep16 v.hFlag2) (GradedForms.cast_val_of_dvd v.n1) (Ingredients.norm2 v.lv v.ho v.nu)
    (Ingredients.frameworkReduction_holds v.lv v.fr v.ho) Ingredients.boundedDenominator_holds (Ingredients.trivialReduction_holds v.overflow_le_bucket_capacity v.energyBounds v.minLie v.hBlock5 v.exists_iterated_contraction v.scaleChain) (GradedForms.projective_chart_result_of_embedding v (HasLocalProductExpansion.poincare_series_properties v.lv ch v.ho v.nu))
    (stepFiber.indexWeight v) (dimension_statement_of_height v.n1) (Ingredients.finiteness_of_closed_saturation v (Ingredients.frameworkReduction_holds v.lv v.fr v.ho)) zp hcLe2
theorem finiteness (v : Environment) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) (zp : ZilberPink2) (hcLe2 : ∃ S, torsionLevelFromThreeBounds S) : FinitenessConclusions := fun n L J Γ m a =>
  ⟨hcLe2.elim fun _ => lattice_statement_of_bounds (D := ⟨n, L, J, m⟩) v a (Ingredients.norm2 v.lv v.ho v.nu) (Ingredients.frameworkReduction_holds v.lv v.fr v.ho) Ingredients.minimal_span_bound,
    finiteOptimal_of_uniform (D := ⟨n, L, J, m⟩) v a (finiteness_companion v ch zp hcLe2 n L J Γ m a).2.2.2.1,
    statement_of_arithmetic_data v zp (grading_rep (D := ⟨n, L, J, m⟩) v a)⟩

end PureShimura2.FiniteCoords
