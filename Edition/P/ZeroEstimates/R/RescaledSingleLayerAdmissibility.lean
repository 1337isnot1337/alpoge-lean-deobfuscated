/- Reading edition
Verifies profile size conditions for rescaled single-layer functions and derives the
associated imported chain statement under growth and prime logarithm bounds.
-/

module
public import P.ZeroEstimates.I.IteratedProfileCoveringBounds
public import P.ZeroEstimates.P.PlainLimitProfileOperations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
namespace ImportedChain
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem uniform_bounds_single_layer_rescaled {ω : PrimeWeights2} {S l : ℝ} (hS : 1 ≤ S) (hLogPLe3 : ∀ P ∈ ω.S, Real.log P ≤ S) {e : ℝ → ℝ≥0}
    (he : IsAdmissibleScaledProfile l e) :
    HasUniformProfileBounds ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => e (μ / l)) := by
  obtain ⟨hm, h1, -, -⟩ := he
  refine ⟨fun P _ => ⟨fun _ => ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm1 => ?_⟩, fun _ m μ => ?_⟩, ?_⟩
  · unfold singleLayerProfile
    dsimp only
    split_ifs
    · exact hm.comp (measurable_id.div_const l)
    · exact measurable_const
  · unfold singleLayerProfile
    dsimp only
    split_ifs
    · exact h1 _
    · exact zero_le_one
  · unfold singleLayerProfile
    simp
  · unfold singleLayerProfile
    dsimp only
    rw [if_neg (by omega)]
  · unfold singleLayerProfile
    dsimp only
    split_ifs
    · exact le_trans (by exact_mod_cast h1 _) hS
    · simp only [Pi.zero_apply, NNReal.coe_zero]; linarith
  · exact ⟨by simpa using hS, fun P hP => by simpa using hLogPLe3 P hP⟩

theorem exists_chain_of_growth_scale {w : Setup2} {ω : PrimeWeights2} {S G l : ℝ} (hreg : GrowthScale ω S G)
    (hLogPLe3 : ∀ P ∈ ω.S, Real.log P ≤ S) : IsShrinkProperty w ω S G l := by
  intro e q q' _ _ B err he hq hq' hQQCondition hB hSumLe h
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h' := Setup2.Has2.of_smaller_moduli hreg (uniform_bounds_single_layer_rescaled hS1 hLogPLe3 he) (by simp; linarith [hreg.1]) hq hq' (fun _ => hQQCondition) hB hSumLe h
  refine has_mono2 w h' ?_ le_rfl
  have : S ^ 30 ≤ S ^ 45 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith

end ImportedChain
end ZeroEstimates
