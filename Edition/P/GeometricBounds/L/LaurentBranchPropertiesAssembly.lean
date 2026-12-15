/- Reading edition
Combines normalized Laurent branch existence, the regular-fraction characterization of the
plane coordinate algebra, and cell-decomposition uniqueness to prove the full Laurent
branch properties package.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.P.PlaneCoordinateSubalgebraInvariance
import P.GeometricBounds.N.NormalizedLaurentBranchExistence
import P.GeometricBounds.L.LaurentBranchLinearCoordinateChange
import P.GeometricBounds.L.LaurentBranchMapsAndAutomorphisms
import P.GeometricBounds.L.LaurentBranchReparametrization

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights

theorem laurent_branch_properties : LaurentBranchesFromCells := by
  intro cells δ R _ G hG
  refine ⟨LaurentBranchExistence.exists_normalized_laurent_branch δ G hG, fun x X ρ hX => ⟨fun y => PlaneCoordinateAlgebra.mem_iff_regular_fraction X y,
    fun R' _ φ => LaurentBranchTransport.laurent_branch_map hX R' φ, fun μ Φ hΦ => LaurentBranchTransport.laurent_branch_leading_scaled_auto hX hΦ,
    fun M c G' hG' => setup8.LaurentBranchProperties.BranchCells.laurent_branch_linear_change G G' x X ρ hX M c hG',
    fun hR hx hg X' ρ' hX' => BranchReparametrization.exists_auto_map_branch_algebra cells hR hG hX hX' hx hg⟩⟩

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
