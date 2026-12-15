/- Reading edition
Defines the reduced saturated family associated to a reduction by generating a saturated
family in the target dimension structure from the pointwise reduced graded family.
-/

module
public import P.ZeroEstimates.R.ReductionShiftStability

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

def reducedSaturatedFamily (𝔟 : SaturatedFamily M) : SaturatedFamily R := SaturatedFamily.gen (Z.reducedGradedFamily 𝔟) (Z.reduced_graded_family_shift_closed 𝔟)

end ReductionData6

end ZeroEstimates.Field
