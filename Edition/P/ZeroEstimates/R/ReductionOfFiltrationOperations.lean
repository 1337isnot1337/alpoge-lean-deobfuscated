/- Reading edition
Shows that reducing filtrations commutes with truncation, nonnegative scalar
multiplication and centering by the first moment.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field.ReductionData6
open AuxiliaryTheory MetricCone
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem reduce_truncate (A : ℝ≥0) (y : M.F) : Z.restrictValue (y.truncate2 A) = (Z.restrictValue y).truncate2 A :=
  Filtration2.map_truncate _ _ _ A y

theorem reduce_smul (t : ℝ≥0) (y : M.F) : Z.restrictValue (t • y) = t • Z.restrictValue y :=
  Filtration2.map_smul2 _ _ _ t y

theorem reduce_centered (y : M.F) : Z.restrictValue y.center2 = (Z.restrictValue y).center2 := by
  unfold Filtration2.center2
  rw [(Z.degree_reduce y).1]
  exact Filtration2.ext_of_dense dense_univ fun a _ => by simp only [restrictValue, Filtration2.step_map, Filtration2.step_translate]

end ZeroEstimates.Field.ReductionData6
