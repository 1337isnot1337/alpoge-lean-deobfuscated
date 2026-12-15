import RationalAbc.LocalEstimate.DoubleResolution

/-!
# The standard two-dimensional weight action

A lower shear sends the first coordinate into both coordinates and
fixes the second. Its only nonconstant block is the degree-one map
from weight 0 to weight −1. The upper shear reverses the roles.
The diagonal entries of the torus are t⁻¹ and t, as required by the
exponent −2i−1 in the bounded transfer theorem.

This verifies the hypotheses of P.M33961:16–28 for a new proof of
the doubling step used at P.M70192:62–69.
-/

open Matrix
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval.DoubleModel
open GapFrame
variable {K : Type} [Field K] (M : ValuedSpace.{0} K)

private def down (K : Type) [Field K] (l : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  if l = 0 then 1 else if l = 1 then !![0, 0; 1, 0] else 0

private def up (K : Type) [Field K] (l : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  if l = 0 then 1 else if l = 1 then !![0, 1; 0, 0] else 0

private theorem lower_block (α : K) (i : ℤ) (l : ℕ) :
    axis K i * (lower α).1 * axis K (i + l) = α ^ l • (down K l * axis K (i + l)) := by
  by_cases cols : i + l = 0 ∨ i + l = -1
  · by_cases order : l = 0 ∨ l = 1
    · have rows : i = 0 ∨ i = -1 ∨ i = -2 := by omega
      rcases rows with rfl | rfl | rfl <;> rcases order with rfl | rfl <;> try omega
      all_goals
        ext a b
        fin_cases a <;> fin_cases b <;>
          norm_num [axis, lower, down, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · simp [show axis K i = 0 by simp [axis, show i ≠ 0 by omega, show i ≠ -1 by omega],
        down, show l ≠ 0 by omega, show l ≠ 1 by omega]
  · simp [show axis K (i + l) = 0 by simp [axis, (not_or.mp cols).1, (not_or.mp cols).2]]

private theorem upper_block (β : K) (i : ℤ) (l : ℕ) :
    axis K (i + l) * (upper β).1 * axis K i = β ^ l • (up K l * axis K i) := by
  by_cases cols : i = 0 ∨ i = -1
  · by_cases order : l = 0 ∨ l = 1
    · rcases cols with rfl | rfl <;> rcases order with rfl | rfl
      all_goals
        ext a b
        fin_cases a <;> fin_cases b <;>
          norm_num [axis, upper, up, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    · have h : axis K (i + l) = 0 := by
        simp [axis, show i + (l : ℤ) ≠ 0 by omega, show i + (l : ℤ) ≠ -1 by omega]
      simp [h, up, show l ≠ 0 by omega, show l ≠ 1 by omega]
  · simp [show axis K i = 0 by simp [axis, (not_or.mp cols).1, (not_or.mp cols).2]]

private theorem lower_zero (α : K) (i j : ℤ) (h : j < i) :
    axis K i * (lower α).1 * axis K j = 0 := by
  unfold axis
  split_ifs <;> first | omega | simp
  ext a b
  fin_cases a <;> fin_cases b <;> simp [lower]

private theorem upper_zero (β : K) (i j : ℤ) (h : i < j) :
    axis K i * (upper β).1 * axis K j = 0 := by
  unfold axis
  split_ifs <;> first | omega | simp
  ext a b
  fin_cases a <;> fin_cases b <;> simp [upper]

private theorem torus_block (t : Kˣ) (i : ℤ) :
    (torus t).1 * axis K i = (t : K) ^ (-2 * i - 1) • axis K i := by
  by_cases h : i = 0 ∨ i = -1
  · rcases h with rfl | rfl <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      norm_num [axis, torus, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [axis, (not_or.mp h).1, (not_or.mp h).2]

def weights : WeightAction (resolution M) (representation M) where
  down l := act M (down K l)
  up l := act M (up K l)
  lowerBlock α i l := by
    rw [resolution_axis, resolution_axis, representation_action, ← act_mul, ← act_mul,
      ← act_mul, ← act_smul, lower_block]
  upperBlock β i l := by
    rw [resolution_axis, resolution_axis, representation_action, ← act_mul, ← act_mul,
      ← act_mul, ← act_smul, upper_block]
  lowerZero α i j h := by
    rw [resolution_axis, resolution_axis, representation_action, ← act_mul, ← act_mul,
      lower_zero α i j h, act_zero]
  upperZero β i j h := by
    rw [resolution_axis, resolution_axis, representation_action, ← act_mul, ← act_mul,
      upper_zero β i j h, act_zero]
  scale t := by
    apply (resolution M).ext_columns
    intro i
    rw [IntegerResolution.diagonal_mul, resolution_axis, representation_action,
      ← act_mul, torus_block, act_smul]

theorem admissible_repeat (T : M.Sub Unit) :
    (weights M).Admissible ((repeatHom M).app Unit T) :=
  ⟨fun i => stable M (axis K i) T, fun l => ⟨stable M (down K l) T, stable M (up K l) T⟩⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval.DoubleModel
