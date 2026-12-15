/- Reading edition
Shows that the mixing step hypotheses provide good approximants for each of the five
scaled profiles needed in the argument, at the appropriate moduli q and q′.
-/

module
public import P.Zeta.M.MixingStepHypotheses

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

private theorem isDecreasingProfile_smul_aux2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (t : ℝ≥0) :
    ZeroEstimates.IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

private theorem isBandConstant_smul_aux2 {inducedMap : ExtendedGridPoint} {a : ℕ → ℝ → ℝ≥0} (ha : inducedMap.IsBandConstant a) (t : ℝ≥0) :
    inducedMap.IsBandConstant (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem exists_step_approximants (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam) :
    (∃ ζ : CellStableFamily w sc q p, PrimePowerApproximation.CellApproximationBounds ζ) ∧ (∃ ζ : CellStableFamily w sc q ((1 - lam) • g'), PrimePowerApproximation.CellApproximationBounds ζ) ∧
      (∃ ζ : CellStableFamily w sc q' ((1 - lam) • g), PrimePowerApproximation.CellApproximationBounds ζ) ∧ (∃ ζ : CellStableFamily w sc q' ((1 - lam) • g'), PrimePowerApproximation.CellApproximationBounds ζ) ∧
      (∃ ζ : CellStableFamily w sc q ((1 - lam) • g), PrimePowerApproximation.CellApproximationBounds ζ) := by
  obtain ⟨sp, sg, hSup, -⟩ := H.toBoundedStep
  obtain ⟨spTile, tg, tg', -⟩ := H.tiles
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ =>
    le_trans (le_add_of_nonneg_right (by positivity)) (H.le_top j μ)
  have hg' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)
  have hg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    refine le_trans ?_ (hg' j μ)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.hGLeGPrime j μ) (by positivity)
  have hTileP := H.exists_good_modulus p sp spTile hp
  have sSub := H.exists_good_modulus _ (isDecreasingProfile_smul_aux2 hSup (1 - lam)) (isBandConstant_smul_aux2 tg' (1 - lam)) hg'
  have hTileG := H.exists_good_modulus _ (isDecreasingProfile_smul_aux2 sg (1 - lam)) (isBandConstant_smul_aux2 tg (1 - lam)) hg
  exact ⟨hTileP.2.1, sSub.2.1, hTileG.2.2, sSub.2.2, hTileG.2.1⟩

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep
