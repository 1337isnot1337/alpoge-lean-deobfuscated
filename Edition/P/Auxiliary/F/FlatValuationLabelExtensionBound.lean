/- Reading edition
For nonzero T with transitive HasLabelSymmetry on nonempty I, telescopes from y u to
b so copyLabel raises F.val by at least (F.g (extendLabels b y) - F.g y) log |I|.
-/

module

public import P.Auxiliary.T.TensorLabelExtensionDefinitions
import P.Auxiliary.L.LogarithmicErrorsAndTelescoping
import P.Auxiliary.C.ConvexityOfCopiedLabelValues
import P.Auxiliary.T.TensorPowerMidpointEstimate

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorLabelExtension
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

private theorem continuous_val_extend_labels (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ) (y : V → EuclideanPlane) :
    Continuous fun q => F.val (mkLabeled S (extendLabels q y)) :=
  continuousOn_univ.1 ((convexOn_val_extend_labels F S y).continuousOn isOpen_univ)

private theorem lineMap_mem_segment_of_le (o b : EuclideanPlane) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  refine ⟨s / t, ⟨by positivity, (div_le_one ht).2 hst⟩, ?_⟩
  rw [AffineMap.lineMap_lineMap_right]
  congr 1
  field_simp

theorem val_add_g_diff_le_copy_label (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I] [MulAction G I]
    [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V} {c : X → I} (hG : HasLabelSymmetry G T u c)
    (y : V → EuclideanPlane) (b : EuclideanPlane) :
    F.val (mkLabeled T y) + (F.g (extendLabels b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (mkLabeled (copyLabel T u c) (extendLabels b y)) := by
  let pt : ℝ → EuclideanPlane := AffineMap.lineMap (y u) b
  have hPtContinuous : Continuous pt := AffineMap.lineMap_continuous
  have total := sub_le_sub_of_adjacent_increments (𝔲 := fun t => F.val (mkLabeled (copyLabel T u c) (extendLabels (pt t) y)))
    (h := fun t => F.g (extendLabels (pt t) y) * Real.log (Fintype.card I)) ((continuous_val_extend_labels F _ y).comp hPtContinuous)
    ((((continuous_val_extend_labels F _ y).comp hPtContinuous).div_const _).mul_const _) fun η r hη hr h1 => by
      rw [← sub_mul]
      refine midpoint_val_bound F hG h0 (lineMap_mem_segment_of_le _ _ (by linarith) (by linarith) (by linarith))
        (lineMap_mem_segment_of_le _ _ (by linarith) (by linarith) (by linarith)) ?_
      simp only [pt, AffineMap.lineMap_apply_module]
      module
  have start : F.g (extendLabels (y u) y) = F.g y := F.g_eq_of_range_eq <| by
    ext q
    simpa [Option.exists] using fun h => ⟨u, h⟩
  have hEndpointBound := val_le_copy_label_at_source T u c F.toTensorValuation y
  simp only [pt, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, start] at total
  rw [sub_mul]
  linarith

end AuxiliaryTheory.PlanarValuation.TensorLabelExtension
