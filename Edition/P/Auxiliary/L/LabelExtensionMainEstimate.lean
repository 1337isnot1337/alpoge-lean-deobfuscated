/- Reading edition
Combines continuity, segment geometry and step estimates to prove that adding a symmetric
copied label raises the valuation by at least the gain in g times log |I|.
-/

module

public import P.Auxiliary.L.LabelCopyTensorConstructions
import P.Auxiliary.R.RealGrowthAndStepLemmas
import P.Auxiliary.L.LabelExtensionConvexComparisons
import P.Auxiliary.L.LabelExtensionMidpointStep

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorLabelExtension
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

private theorem continuous_val_extend_labels (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ)
    (y : V → EuclideanPlane) :
    Continuous fun q => F.val (mkLabeled S (extendLabels q y)) :=
  continuousOn_univ.1 ((convexOn_val_extend_labels F S y).continuousOn isOpen_univ)

private theorem lineMap_mem_segment_of_le (o b : EuclideanPlane) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  exact ⟨s / t, ⟨div_nonneg hs ht.le, div_le_one_of_le₀ hst ht.le⟩, by
    rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ ht.ne']⟩

theorem val_add_g_diff_le_copy_label (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
    [MulAction G I] [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V}
    {c : X → I} (hG : HasLabelSymmetry G T u c) (y : V → EuclideanPlane) (b : EuclideanPlane) :
    F.val (mkLabeled T y) + (F.g (extendLabels b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (mkLabeled (copyLabel T u c) (extendLabels b y)) := by
  have key := sub_le_sub_of_adjacent_increments
    (𝔲 := fun r => F.val (mkLabeled (copyLabel T u c) (extendLabels (AffineMap.lineMap (y u) b r) y)))
    (h := fun r => F.g (extendLabels (AffineMap.lineMap (y u) b r) y) * Real.log (Fintype.card I))
    ((continuous_val_extend_labels F _ y).comp AffineMap.lineMap_continuous)
    ((((continuous_val_extend_labels F _ y).div_const _).comp AffineMap.lineMap_continuous).mul
      continuous_const) fun η r hη hr hr1 => by
      have := exists_power_series_correction F hG h0
        (lineMap_mem_segment_of_le (y u) b (sub_nonneg.2 hr) (by linarith) (hη.trans_le hr))
        (lineMap_mem_segment_of_le (y u) b (by linarith) (le_add_of_nonneg_right hη.le)
          (by linarith))
        (by simp [AffineMap.lineMap_apply_module]; module)
      linarith
  have hr : Set.range (extendLabels (y u) y) = Set.range y := by
    ext; constructor
    · rintro ⟨_ | v, rfl⟩ <;> exact ⟨_, rfl⟩
    · exact fun ⟨v, h⟩ => ⟨some v, h⟩
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, F.g_eq_of_range_eq hr] at key
  linarith [val_le_copy_label_at_source T u c F.toTensorValuation y]

end AuxiliaryTheory.PlanarValuation.TensorLabelExtension
