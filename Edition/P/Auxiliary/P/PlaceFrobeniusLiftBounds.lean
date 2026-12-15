/- Reading edition
Records basic properties of the Frobenius lift and least upper bound map at a place,
including membership, upper bounds by tensor powers, and a relative value bound by point
distance.
-/

module

public import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
import P.Auxiliary.B.BusemannSlopeHeightIntegral
import P.Auxiliary.P.PowersOfSubspacesRelativeDimension

@[expose] public section

open Set
open scoped NNReal

noncomputable section

namespace AuxiliaryTheory.IndexSet.StepBounds4
open Closed2 Closed2.PureLift
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) {z z' : Filtration2 𝔏}

theorem lift_mem_C (S : 𝔏) : v.placeImage S ∈ v.T.C Unit := (v.pure S).1

theorem lift_le_origin (S : 𝔏) : v.placeImage S ≤ v.T.o := by simpa only [Closed2.pow_unit] using (v.pure S).2.1

theorem lifted_point_mem_C (z : Filtration2 𝔏) : (v.lubMap z).pt.1 ∈ v.T.C Unit := v.T.closure3 Unit (v.lubMap z).pt.2

theorem lift_step_le_shift_point (hz : (range z.step).Finite) (c : ℝ) :
    v.placeImage (z.step c) ≤ v.T.scale2 c (v.lubMap z).pt.1 := by
  have hB := StepBounds4.lift_mem_C v (z.step c)
  rw [← shift_zero hB, ← add_neg_cancel c, shift_add5 c (-c) hB]
  exact (shift_le_shift_iff c (v.T.tensorPow_mem _ _ hB) (lifted_point_mem_C v z)).2 ((v.lubMapSpec z hz).1 ⟨c, rfl⟩)

theorem exists_bound_lubMap (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.lubMap z).pt.1 ≤ v.T.scale2 (-M) (v.placeImage (z.step c)) ⊔ v.T.scale2 (-c) v.T.o := by
  obtain ⟨R, -, -, hR⟩ := (Filtration2.boundedStep_of_finite_range hz).exists_radius_bounds
  refine ⟨max M₀ R, le_max_left _ _, (v.lubMapSpec z hz).2 ?_⟩
  rintro _ ⟨β, rfl⟩
  have hB := StepBounds4.lift_mem_C v
  rcases le_or_gt c β with hc | hc
  · rcases le_or_gt R β with hβ | hβ
    · simp only [hR β hβ, IndexSet.lift_bot, shift_bot, bot_le]
    refine le_sup_of_le_left (((shift_le_shift_iff _ (hB _) (hB _)).2 (v.placeImage.monotone (z.anti hc))).trans ?_)
    exact shift_antitone (by linarith [le_max_right M₀ R]) (hB _)
  · exact le_sup_of_le_right (((shift_le_shift_iff _ (hB _) origin_mem_C).2 (lift_le_origin v _)).trans
      (shift_antitone (by linarith) origin_mem_C))

theorem inf_shift_point_le_join_shifted_unit (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.scale2 c (v.lubMap z).pt.1 ≤ v.T.joinShiftedUnit φ (v.placeImage (z.step (c - φ))) := by
  obtain ⟨M, hM, hle⟩ := exists_bound_lubMap v hz (c - φ) c
  have hB := StepBounds4.lift_mem_C v (z.step (c - φ))
  have hs := (v.T.C Unit).sup_mem (v.T.tensorPow_mem (-M) _ hB) (v.T.tensorPow_mem (-(c - φ)) _ origin_mem_C)
  have h1 := (shift_le_shift_iff c (lifted_point_mem_C v z) hs).2 hle
  rw [shift_sup c (v.T.tensorPow_mem _ _ hB) (v.T.tensorPow_mem _ _ origin_mem_C), ← shift_add5 _ _ hB,
    ← shift_add5 _ _ origin_mem_C, show c + -(c - φ) = φ by ring] at h1
  have h2 := shift_inf_shift_origin (φ := 0) (M := M - c) (v.pure (z.step (c - φ))) (by linarith)
  rw [neg_zero, shift_zero origin_mem_C, shift_zero hB, neg_sub, ← neg_add_eq_sub, inf_comm] at h2
  rw [Closed2.joinShiftedUnit, Closed2.pow_unit, ← h2, inf_sup_assoc_of_le _ (v.T.pow_le_pow_of_le φ hφ _ origin_mem_C)]
  exact inf_le_inf_left _ (by rwa [add_comm])

theorem lift_rel_le_dist_smul (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ)
    {φ : ℝ} (hφ : 0 ≤ φ) : (v.T.rel (v.placeImage (z.step c)) (v.T.joinShiftedUnit φ (v.placeImage (z'.step (c - φ))))).toReal
      ≤ dist (v.lubMap z) (v.lubMap z') := by
  have h1 := le_inf (lift_step_le_shift_point v hz c) (lift_le_origin v (z.step c))
  have h2 := inf_comm (v.T.scale2 c (v.lubMap z').pt.1) v.T.o ▸ inf_shift_point_le_join_shifted_unit v hz' c hφ
  refine (ENNReal.toReal_mono (MeasuredLattice.rel_ne_top _ _) ?_).trans (Closed2.rel_le_dist _ _)
  exact ((MeasuredSystem.rel_mono_left _ h1 _).trans (MeasuredSystem.rel_anti_right _ _ h2)).trans
    ((MeasuredSystem.rel_inf_le _ _ _ _).trans (rel_tensor_self c (lifted_point_mem_C v z) (lifted_point_mem_C v z')).le)

end AuxiliaryTheory.IndexSet.StepBounds4
