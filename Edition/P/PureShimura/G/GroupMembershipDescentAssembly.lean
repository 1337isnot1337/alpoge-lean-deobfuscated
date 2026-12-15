/- Reading edition
Shows that membership of a matrix in the algebraic group descends along a field embedding,
using the uniform constants supplied by the standing structural hypothesis.
-/

import P.PureShimura.C.CoweightTaggingOfGroupElements
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GoodRingConstantBound
import P.PureShimura.V.ValuedFieldConjugationStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
open Matrix PureShimura2.L SecondAuxIndex
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {Λ Λ' : AuxVar2 l} {ν μ ρ q q' : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' : SquareMatrix n R} {ϖ : Rˣ}
variable {R' : Type} [CommRing R'] (φ : R →+* R')
end
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {g g' b : SquareMatrix n K} (φ : IsUniformizer2 O ϖ)
include φ
variable (γ' : degreeFactor3 H O.toSubring)
include γ'
omit φ γ'
theorem structure_with_automorphisms : LatticeModel.GroupMembershipDescendsFields := fun _ _ _ σ => σ.exists_good_ring_bound.imp_of_const fun c h => ⟨h.1, fun _ K _ _ _ ι ok _ =>
  mem_of_map_mem ⟨(h.2 c le_rfl K ok.unit').1, (h.2 c le_rfl K ok.unit').2⟩ ι⟩
end PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
