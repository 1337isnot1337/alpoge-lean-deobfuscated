/- Reading edition
Defines the reduced graded family associated to a saturated family and a reduction by
applying the reduction map degreewise to each graded component.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.Auxiliary.S.SaturatedFiltrationInvariants
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

def reducedGradedFamily (𝔟 : SaturatedFamily M) : StructuralData R := fun e => Z.red (𝔟.b e)

end ReductionData6

end ZeroEstimates.Field
