/- Reading edition
Packages chart equations, orbit equations, a Lie decomposition bound and many previously
proved inputs into the single structure of combined hypotheses used downstream.
-/

import P.SpecialSubvarieties.C.CountingToAnalyticCurveAssembly
import P.SpecialSubvarieties.L.LevelFromHeightBoundAssembly
import P.SpecialSubvarieties.A.AuxiliaryPointBoundsAssembly
import P.SpecialSubvarieties.H.HeightAlternativeAssembly
import P.SpecialSubvarieties.R.RadiusStatementAssembly
import P.SpecialSubvarieties.B.BoundedFamilyStatementAssembly
import P.SpecialSubvarieties.L.LieCorrespondenceAndSizeBounds
import P.SpecialSubvarieties.H.HeightBoundAssembly
import P.SpecialSubvarieties.R.RigidCoordinateHeightBounds

set_option autoImplicit false

namespace ZilberPink3.J
open Siegel2 BundledAxiomProjections

theorem combined_hypotheses_of_inputs (e : BoundedThetaChartEquations) (t : BoundedLieOrbitEquations) (s : BoundedLieDecomposition) (n : MixedShimura2.Special2.SegmentOutputsStatement) : CombinedHypotheses :=
  ⟨K.first_joint_of_inputs, e, countingToAnalyticCurve_holds, bounded_family_statement_holds countingToAnalyticCurve_holds, hb e, radius2 n e, level_from_height_bound, s, pair2 t, admissible_of_index, exists_galois_lift, size⟩

end ZilberPink3.J
