/- Reading edition
Bounds the rectangle heights used for auxiliary copies and proves that their profiles
decrease with the level and remain band constant on extended grids.
-/

module
public import P.ZeroEstimates.S.SphereCapCopyProfilesAndScaling
public import P.ZeroEstimates.R.RescaledBandPathApproximations

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels.CopyProfileBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zero_is_decreasing_profile (n : ℕ) : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem interval_copy_depth_le_one (g : ExtendedGridPoint) (n iA tA j i : ℕ) : (identityStageRectangle g n iA tA j).f i ≤ 1 := by
  unfold identityStageRectangle
  split_ifs
  · simp only [ExtendedGridPoint.intervalRect]
    split_ifs <;> omega
  · simp [unitWeightRectangle]

theorem truncated_copy_depth_le (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : stagedDecrementHeight n iL f j i ≤ f i := by
  unfold stagedDecrementHeight
  split_ifs <;> omega

theorem copy_profile_inr_decreasing {g : ExtendedGridPoint} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (Place2 L)} (iA tA : κ → ℕ)
    (S : κ → RectangleRepresentation g) (hS : ∀ α i, (S α).f i ≤ n) (hn : 1 ≤ n) (x : Ps × κ × Fin (2 * n + 1))
    (τ' : L ≃ₐ[ℚ] L) : IsDecreasingProfile n (copyProfile (Ps := Ps) g σ n iA tA S (Sum.inr x, τ')) := by
  simp only [copyProfile]
  split_ifs with hσ
  · exact zero_is_decreasing_profile n
  · refine RectangleRepresentation.toBoundedStep_isBounded _ fun i => ?_
    have h1 := interval_copy_depth_le_one g n (iA x.2.1) (tA x.2.1) (x.2.2.1 + 1) i
    have h2 := (truncated_copy_depth_le n (lowerGridIndex g (iA x.2.1) (underlyingPrime x.1.1)) (S x.2.1).f (x.2.2.1 + 1) i).trans
      (hS x.2.1 i)
    simp only [rectangleFamily, twoConjugateRectangles, unitWeightRectangle]
    split_ifs with ha hb hb
    · exact absurd (hb.symm.trans ha) hσ
    · omega
    · omega
    · omega

theorem copy_profile_inr_band_constant {g : ExtendedGridPoint} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (Place2 L)} (iA tA : κ → ℕ)
    (S : κ → RectangleRepresentation g) (T : ℝ) (x : Ps × κ × Fin (2 * n + 1)) (τ' : L ≃ₐ[ℚ] L) :
    (extendedGrid g T).IsBandConstant (copyProfile (Ps := Ps) g σ n iA tA S (Sum.inr x, τ')) := by
  simp only [copyProfile]
  split_ifs with hσ
  · exact ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  · exact band_constant_extended_grid2 (RectangleRepresentation.toBoundedStep_adapted _)

theorem copy_profile_inr_apply {g : ExtendedGridPoint} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (Place2 L)} (iA tA : κ → ℕ)
    (S : κ → RectangleRepresentation g) (x : Ps × κ × Fin (2 * n + 1)) (τ' : L ≃ₐ[ℚ] L) (m : ℕ) (μ : ℝ) :
    copyProfile (Ps := Ps) g σ n iA tA S (Sum.inr x, τ') m μ ≤ 1 := by
  simp only [copyProfile]
  split_ifs with hσ
  · simp
  · exact RectangleRepresentation.toBoundedStep_le_one _ m μ

theorem copy_profile_inr_of_depth_bound {g : ExtendedGridPoint} (σ : L ≃ₐ[ℚ] L) {n : ℕ} {κ : Type} {Ps : Finset (Place2 L)} (iA tA : κ → ℕ)
    (S : κ → RectangleRepresentation g) (hS : ∀ α i, (S α).f i ≤ n) (p : Ps) (α : κ) (τ' : L ≃ₐ[ℚ] L) :
    copyProfile (Ps := Ps) g σ n iA tA S (Sum.inr (p, α, Fin.last (2 * n)), τ') = 0 := by
  simp only [copyProfile, Fin.val_last]
  split_ifs with hσ
  · rfl
  · have h0 := translated_copies_final_height_zero g σ n (iA α) (tA α) (lowerGridIndex g (iA α) (underlyingPrime (p : Place2 L))) (S α) (hS α) τ'
    funext m μ
    simp only [RectangleRepresentation.toBoundedStep, h0, Nat.not_lt_zero, if_false, Finset.sum_const_zero, Pi.zero_apply]

end ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels.CopyProfileBounds
