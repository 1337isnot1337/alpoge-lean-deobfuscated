/- Reading edition
Proves that integer matrices act multiplicatively on images of sets and that the identity
acts trivially. Uses these facts to establish the canonical height property.
-/

import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.L
open Matrix Module

theorem sameValueAt_mul {n M : ℕ} {A B : SquareMatrix n ℤ} (C : SquareMatrix n ℤ) (h : sameValueAt M A B) : sameValueAt M (C * A) (C * B) := fun i j => by
  rw [← mul_sub, mul_apply]
  exact Finset.dvd_sum fun k _ => (h k j).mul_left _
theorem arithmeticAction_mul_apply {n : ℕ} (γ δ : IntGL n) (S : Set (Vec2 n ℝ)) : act2 (γ * δ) '' S = act2 γ '' (act2 δ '' S) := by
  rw [Set.image_image]
  refine Set.image_congr fun x _ => ?_
  rw [act2, act2, act2, mulVec_mulVec, ← cast_integral_matrix_mul]
theorem arithmeticAction_one_apply {n : ℕ} (S : Set (Vec2 n ℝ)) : act2 1 '' S = S :=
  (Set.image_congr fun x _ => (congrArg (· *ᵥ x) cast_integral_matrix_one).trans (one_mulVec x)).trans S.image_id'

theorem canonical_heights_holds3 : F.CanonicalHeights2 := by
  refine fun D M => ⟨fun γ => ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩, fun γ h => ⟨(rank_of_isUnit _
    ⟨⟨_, _, (cast_integral_matrix_inv_products γ).1, (cast_integral_matrix_inv_products γ).2⟩, rfl⟩).trans (Fintype.card_fin _), rfl, cast_matrix_intertwines_ad h, fun y a => h.2.le ⟨y, a, ?_⟩⟩⟩
  · induction h using Subgroup.closure_induction with
    | mem _ h => exact h
    | one => exact ⟨⟨fun x => by simp, arithmeticAction_one_apply _⟩, fun i j => by simp⟩
    | mul γ δ _ _ h h' => exact ⟨⟨harm.mul h.1.1 h'.1.1, by rw [arithmeticAction_mul_apply, h'.1.2, h.1.2]⟩, fun i j => by
        simpa using dvd_add (sameValueAt_mul γ.1 h'.2 i j) (h.2 i j)⟩
    | inv γ _ h => exact ⟨⟨harm.inv2 h.1.1 γ.mul_inv, (congrArg _ h.1.2.symm).trans (by
        rw [← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply])⟩, fun i j => by
        have := sameValueAt_mul γ⁻¹.1 h.2 i j
        rwa [γ.inv_mul, mul_one, Matrix.sub_apply, dvd_sub_comm] at this⟩
  · exact congrArg (· *ᵥ y) (Matrix.ext fun i j => (Rat.cast_intCast _).symm)

end PureShimura2.L
