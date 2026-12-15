/- Reading edition
Establishes the automorphism decomposition statement by combining a quantitative reduction
from bounded fibers with domain automorphism properties and explicit inequalities.
-/

import P.PureShimura.M.MonomialRepresentativesOfWeylElements
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.E.ExplicitInequalityBundle
import P.PureShimura.B.BoundedConstantGroupStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
variable {g g' s s' : SquareMatrix n R} {w w' : IntLatticeAut l}
theorem automorphism_decomp_holds : automorphismDecompStatement :=
  PureShimuraBounds2.QuantitativeReduction.estimates_of_bounded_fibers domain_automorphism_properties3 (PureShimuraBounds2.FiniteGrowthAlgebra.of_groundRelation PureShimuraBounds2.QuantitativeReduction.ack_nine_ground).aut
end PureShimura2.FiniteGrowthAlgebra
