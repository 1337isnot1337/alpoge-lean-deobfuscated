/- Reading edition
Shows that reduction preserves the integer step condition at a fixed radius and commutes
with forming the associated jet step space.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfExtremesAndTensorSums

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.ReductionData6
open AuxiliaryTheory MetricCone
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem isIntegerStep_reduce {z : M.F} {R' : ℕ} (h : LocalModels.IsIntegerStep z R') : LocalModels.IsIntegerStep (Z.restrictValue z) R' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [step_reduce, step_reduce, h1 a]
  · rw [step_reduce, h2]
    exact red_top2 Z
  · rw [step_reduce, h3]
    exact red_bot2 Z

theorem jetStepSpace_reduce (z : M.F) (R' : ℕ) : LocalModels.jetStepSpace (Z.restrictValue z) R' = Z.red (LocalModels.jetStepSpace z R') := by
  unfold LocalModels.jetStepSpace
  rw [red_sigmaTensor]
  simp only [step_reduce]

end ZeroEstimates.Field.ReductionData6
