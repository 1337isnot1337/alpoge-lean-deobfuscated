/- Reading edition
Defines the 2×2 upper-triangular shear matrix over a commutative ring and an infimal local
relative-defect functional comparing a lifted fiber against evaluated saturated-family
images and tensor powers.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures

@[expose] public section

noncomputable section
open scoped ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

def upperShear2 {O : Type} [CommRing O] (u : O) : Matrix (Fin 2) (Fin 2) O := !![1, -u; 0, 1]

namespace IntegralModelData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓)

def frobeniusEvaluationDefect (𝔟 : SaturatedFamily M) (s : O) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, (B.T.rel (B.placeImage (𝔟.eval2 (algebraMap O 𝔽 s, 1)))
    (B.map25 (evalRow (s, 1) e) (B.placeImage (𝔟.b e)) ⊔ B.T.scale2 E (B.placeImage (𝔟.eval2 (algebraMap O 𝔽 s, 1))))).toReal

end IntegralModelData
end ZeroEstimates.Field
