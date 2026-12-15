/- Reading edition
Bounds the sum of Gram pairings of graded filtration data against a filtration by the
projective reduction pairing at a fiber and against its constant lift.
-/

module
public import P.ZeroEstimates.P.ProjectiveFiltrationReduction
public import P.ZeroEstimates.G.GramSumReductionInequality

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels Filter

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem sum_gram_le_projectiveReduction_fiber {k : ℕ} (D : LocalModels.Data2 M k) (s : OnePoint (algClosureZMod P)) (y : M.F) :
    ∑ v, pairing2 (D.z v) y ≤ pairing2 ((Z.projectiveReduction D.supportFiltration).eval2 s) (Z.restrictValue y) := by
  rw [Z.genericFiber_projectiveReduction]
  exact Z.sum_gram_le_gram_fiber D (pointToModel_ne_zero s) y

theorem sum_gram_le_projectiveReduction_const {k : ℕ} (D : LocalModels.Data2 M k) (y : M.F) :
    ∑ v, pairing2 (D.z v) y ≤ pairing2 (Z.projectiveReduction D.supportFiltration) (ProjectiveFiltration.constantLift (primeFrobeniusData P) (Z.restrictValue y)) := by
  haveI : Infinite (OnePoint (algClosureZMod P)) := Infinite.of_injective _ OnePoint.coe_injective
  refine ge_of_tendsto (ProjectiveFiltration.tendsto_gram_genericFiber (Z.projectiveReduction D.supportFiltration) (ProjectiveFiltration.constantLift (primeFrobeniusData P) (Z.restrictValue y)))
    (Eventually.of_forall fun s => ?_)
  rw [ProjectiveFiltration.genericFiber_constantLift]
  exact Z.sum_gram_le_projectiveReduction_fiber D s y

end ReductionData6
end ZeroEstimates.Field
