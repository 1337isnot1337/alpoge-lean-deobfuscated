/- Reading edition
Derives the shrink property from the growth scale assumptions and an upper bound of S on
logarithms of supported primes.
-/

module
public import P.ZeroEstimates.P.ProfileCoverageStepAndShrink
public import P.ZeroEstimates.W.WeightCalculusForApproximations
public import P.ZeroEstimates.R.RescaledSingleLayerAdmissibility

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
  have h' := Setup2.Has2.of_smaller_moduli hreg (ZeroEstimates.ImportedChain.uniform_bounds_single_layer_rescaled hS1 hLogPLe3 he) (by simp; linarith [hreg.1.1]) hq hq'
    (fun _ => hParam) hB hErr h
  refine has_mono2 w h' ?_ le_rfl
  have : S ^ 30 ≤ S ^ 45 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith

end ImportedChain
end ZeroEstimates.Field.Quantitative2
