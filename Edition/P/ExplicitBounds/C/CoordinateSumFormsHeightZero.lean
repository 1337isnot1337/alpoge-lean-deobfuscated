/- Reading edition
Shows that the coordinate forms and their sum have zero height, reducing the associated
field parameter to one plus the logarithm of the absolute discriminant.
-/

import P.Roth.Z.ZeroSumFrameAndHeightSpecifications
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem coordinate_sum_form_eq_zero_or_one (n : ℕ) (r : Fin (n + 1)) (j : Fin n) :
    sumAndCoordinateForms (K := K) n r j = 0 ∨ sumAndCoordinateForms (K := K) n r j = 1 := by
  unfold sumAndCoordinateForms
  split_ifs <;> simp

omit [NumberField K] in
private theorem infiniteNorm_cons_one_binary (w : InfinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : infiniteNorm2 w (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold infiniteNorm2
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem finiteNorm_cons_one_binary (v : FinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : finiteNorm2 v (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold finiteNorm2
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem coordinate_sum_form_height_zero (n : ℕ) (r : Fin (n + 1)) : formHeight2 (sumAndCoordinateForms (K := K) n r) = 0 := by
  unfold formHeight2 absoluteLogProjectiveHeight relativeMultiplicativeHeight
  simp [infiniteNorm_cons_one_binary _ _ (coordinate_sum_form_eq_zero_or_one (K := K) n r),
    finiteNorm_cons_one_binary _ _ (coordinate_sum_form_eq_zero_or_one (K := K) n r)]

theorem coordinate_sum_forms_discr_formula : sumCoordinateFormsDiscriminantIdentity := by
  intro K _ _ n
  have h : listHeight2 (sumAndCoordinateForms (K := K) n) = 0 := by
    unfold listHeight2
    simp [coordinate_sum_form_height_zero]
  unfold hhNonneg2
  rw [h, add_zero]

end ArithBounds.SubspaceTheorem2
