/- Reading edition
Bounds the scale integers of rank one root data by an explicit constant alongside ring
goodness, and derives the bounded Chevalley relations statement from the corresponding
quantitative reduction.
-/

import P.PureShimura.C.ChevalleySubgroupsAndBasicRelations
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
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : AuxVar2 l} {A : Subring R} {Ψ PsiSub S : Set (Fin l → ℤ)} {g t : SquareMatrix n R}
theorem Std.exists_sl2_scale_bound (σ : Std H) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition n).conj2 ((PureShimuraBounds2.Y.Condition l).conj2 (PureShimuraBounds2.Y.Condition H))) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun c => 0 < c ∧ (∀ {i j m ν}, LocalPowers H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → IsGoodRing H R :=
  PureShimuraBounds2.QuantitativeReduction.bracket2 1 σ.exists_factorial_bound2 fun _ => PureShimuraBounds2.QuantitativeReduction.weightedLie_bound_of_step σ.exists_factorial_bound2 (PureShimuraBounds2.FiniteGrowthAlgebra.exists_cartan_unit_bound σ)
theorem chevalley_relations_holds : chevalleyRelationsStatement :=
  PureShimuraBounds2.QuantitativeReduction.estimates_of_bounded_fibers kernel_generators (PureShimuraBounds2.FiniteGrowthAlgebra.of_groundRelation PureShimuraBounds2.QuantitativeReduction.ack_nine_ground).rel
end PureShimura2.FiniteGrowthAlgebra
