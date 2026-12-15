/- Reading edition
Assuming band approximants exist, finds a threshold beyond which transvecting selected
rows in a prime-power setup gives a filtration that cancels on steps and has nonnegative
Gram pairing against every partition mixture.
-/

module
public import P.AuxiliaryBounds.R.ReducedModelStepCancellation
public import P.AuxiliaryBounds.R.ReducedModelGramVanishing
public import P.AuxiliaryBounds.S.ScaledReductionDistanceBound
public import P.AuxiliaryBounds.T.TransvectedReductionScaling
public import P.AuxiliaryBounds.S.StepCancellationOfReducedModels
public import P.AuxiliaryBounds.P.PartitionMixtureGramPositivity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_threshold_transvect_rows_cancels (hH : BandApproximantExists L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2)
      (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → SampleDomain → ResidueVector w.D ω),
      GoodConfiguration K AlgNumbers a Λ X pos ω W →
    ∀ (k : RenamingGroup) (expansion3 expansion6 : SignedDigitExpansion), (∀ γ, rename2 k (X γ) = transvectSelectedRows w X pos W γ) → (∀ α, rename2 k (W α) = W α) →
      expansion3.Is (fun o α => X (pos α) o) → expansion6.Is (fun o α => W α o) → expansion6.isLocalOffBlock (fun o γ => X γ o) →
      expansion3.isLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      Filtration2.CancelsOnSteps (expansion6.top (w.A.res p.1.P)) (expansion6.neg2 (w.A.res p.1.P)) (w.restrictValue p (Λ.point2 X)) ∧
        pairing2 (w.restrictValue p (Λ.point2 X)) (expansion6.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (w.restrictValue p (Λ.point2 X) ⊞₂ expansion6.top (w.A.res p.1.P))) (w.restrictValue p (Λ.point2 X) ⊞₂ expansion6.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        k • w.restrictValue p (Λ.point2 X) = w.restrictValue p (Λ.point2 (transvectSelectedRows w X pos W)) ∧
        Filtration2.CancelsOnSteps (expansion3.top (w.A.res p.1.P)) (expansion3.neg2 (w.A.res p.1.P)) (w.restrictValue p (Λ.point2 X)) ∧
        ∀ C, IsPartitionMixture w p W C → 0 ≤ pairing2 (w.restrictValue p (Λ.point2 X)) C := by
  obtain ⟨c1, h1⟩ := StepCancellation.exists_reduced_model_cancelsOnSteps hH
  obtain ⟨c2, h2⟩ := StepCancellation.exists_reduced_model_gram_top_eq_zero hH
  obtain ⟨thirdConstant, h3⟩ := StepCancellation.scaled_reduction_dist_le hH
  obtain ⟨slotLabels, h4⟩ := StepCancellation.scaled_reduction_eq_transvected hH
  obtain ⟨widthFactor, h5⟩ := StepCancellation.reduced_model_cancels_on_steps hH
  obtain ⟨powerConstant, hPowerLower⟩ := StepCancellation.gram_nonneg_partition_mixture hH
  refine ⟨c1 + c2 + thirdConstant + slotLabels + widthFactor + powerConstant, ?_⟩
  intro c hc cF hcF w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ X pos ω _ W hG k expansion3 expansion6 hCancels hInW hBX hWMem hWAux hXSpec
  exact ⟨h1 c (by omega) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X pos ω W hG k expansion3 expansion6 hCancels hInW hBX hWMem hWAux hXSpec, h2 c (by omega) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X pos ω W hG k expansion3 expansion6 hCancels hInW hBX hWMem hWAux hXSpec, h3 c (by omega) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X pos ω W hG k expansion3 expansion6 hCancels hInW hBX hWMem hWAux hXSpec, h4 c (by omega) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X pos ω W hG k expansion3 expansion6 hCancels hInW hBX hWMem hWAux hXSpec, h5 c (by omega) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X pos ω W hG k expansion3 expansion6 hCancels hInW hBX hWMem hWAux hXSpec, hPowerLower c (by omega) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X pos ω W hG k expansion3 expansion6 hCancels hInW hBX hWMem hWAux hXSpec⟩

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates
