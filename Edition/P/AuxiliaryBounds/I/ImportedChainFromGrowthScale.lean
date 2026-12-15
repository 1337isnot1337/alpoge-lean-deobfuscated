/- Reading edition
Shows that a growth scale regularity hypothesis together with log P ≤ S for every selected
prime yields the chain property for the given parameters.
-/

module
public import P.AuxiliaryBounds.G.GaloisStepAndShrinkPackage
public import P.AuxiliaryBounds.N.NumberFieldApproximationClosure
public import P.AuxiliaryBounds.R.RescaledSingleLayerUniformBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
namespace ImportedChain
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_chain_of_growth_scale {w : Setup2 L} {ω : PrimeWeights2} {S G l : ℝ} (hreg : w.GrowthScale ω S G)
    (hLogPLe3 : ∀ P ∈ ω.S, Real.log P ≤ S) : IsShrinkProperty w ω S G l := by
  intro β e q q' _ _ B err he hq hq' hParam hB hErr h
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h' := Setup2.Has2.shrink_sizes hreg (ZeroEstimates.ImportedChain.uniform_bounds_single_layer_rescaled hS1 hLogPLe3 he) (by simp; linarith [hreg.1.1]) hq hq'
    (fun _ => hParam) hB hErr h
  refine has_mono2 w h' ?_ le_rfl
  have : S ^ 30 ≤ S ^ 45 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith

end ImportedChain
end ZeroEstimates.Field.Quantitative2
