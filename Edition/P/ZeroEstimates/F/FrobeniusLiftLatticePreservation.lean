/- Reading edition
Proves that the Frobenius lift in grid geometry maps the top element to the origin power,
sends bottom to bottom, and preserves binary meets.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures

@[expose] public section

noncomputable section
open scoped ENNReal
namespace ZeroEstimates.Field.IntegralModelData
open AuxiliaryTheory
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem lift_top2 : B.placeImage (⊤ : M.Sub κ) = B.T.o.pow κ := by
  have h := B.pure2 (⊤ : M.Sub κ)
  exact Closed2.isIntegralSaturated.eq_of_bound h.1 Closed2.saturated_origin_pow_growth_rate.1 h.1.2.1
    (le_of_eq (by rw [Closed2.saturated_origin_pow_growth_rate.2, h.2, FiniteRankModel.dim_top, B.mass_eq_one, mul_one]))

theorem lift_bot : B.placeImage (⊥ : M.Sub κ) = ⊥ := by
  have h := B.pure2 (⊥ : M.Sub κ)
  exact (Closed2.isIntegralSaturated.eq_of_bound Closed2.saturated_bot_growth_rate.1 h.1 bot_le
    (le_of_eq (by rw [h.2, FiniteRankModel.dim_bot, Closed2.saturated_bot_growth_rate.2]))).symm

theorem lift_inf2 (S S' : M.Sub κ) : B.placeImage (S ⊓ S') = B.placeImage S ⊓ B.placeImage S' := by
  classical
  have h := B.frobeniusLift_comap (1 : Matrix κ κ O) S S'
  simpa [toF, Matrix.map_one, SubmoduleModel.Sub.comap_one] using h

end ZeroEstimates.Field.IntegralModelData
