/- Reading edition
Lifts a uniform statement about p-adic images of rational matrices with bounded degree
data to a higher level of the uniform hierarchy, assuming three auxiliary hypotheses whose
exact content is defined elsewhere.
-/

import P.PureShimura.A.AssemblyOfIsogenyChartAction
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.ChartAutomorphismCompatibility
import P.PureShimura.L.LevelStructureCongruenceBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.B
theorem height_image_statement_lifted (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : EffectiveTorusFromUnipotents) (hkLe3 : EffectiveAutomorphismFiniteIndex) : A.RationalAutomorphismActsOnCharts := forAllLargePrimesEnv.up (padic_image_mem_of_hom_degree hAlgebra2 coordStepRel_spec hkLe3)
end PureShimura2.LatticeModel.B
