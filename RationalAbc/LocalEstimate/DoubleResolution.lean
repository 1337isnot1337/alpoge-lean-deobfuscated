import RationalAbc.LocalEstimate.DoubleAction

/-!
# The two weights of the doubled model

The first coordinate has index zero and the second has index minus
one. With the half-unit shift in the upper filtration these are
precisely heights 1/2 and −1/2. Thus the bounded resolution theorem
applies with bound one, independent of the old filtration's tails.

This is new infrastructure for the alternative proof of P.M70192:62–69.
-/

open Matrix
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval.DoubleModel
variable {K : Type} [Field K] (M : ValuedSpace.{0} K)

def axis (K : Type) [Field K] (i : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  if i = 0 then !![1, 0; 0, 0] else if i = -1 then !![0, 0; 0, 1] else 0

private theorem axis_mul (i j : ℤ) :
    axis K i * axis K j = if i = j then axis K i else 0 := by
  unfold axis
  split_ifs <;> try omega
  all_goals
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem axis_complete : act M (axis K 0) + act M (axis K (-1)) = 1 := by
  have h : axis K 0 + axis K (-1) = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [axis]
  rw [← act_add, h, act_one]

def resolution : IntegerResolution (space M) where
  π i := act M (axis K i)
  idem i := by rw [← act_mul, axis_mul, ite_eq_left rfl]
  orthogonal i j ne := by rw [← act_mul, axis_mul, ite_eq_right ne, act_zero]
  total := by
    apply top_unique
    have h := operatorImage_add_le (act M (axis K 0)) (act M (axis K (-1)))
    rw [axis_complete, show operatorImage (1 : EndPair M) = ⊤ from Sub.mapEnd_one _] at h
    let cells := fun j : ℤ => operatorImage (act M (axis K j))
    exact h.trans (sup_le (le_iSup cells 0) (le_iSup cells (-1)))
  sq := by
    apply summable_of_hasFiniteSupport
    refine (Set.finite_singleton (0 : ℤ) |>.insert (-1)).subset ?_
    intro i hi
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    have zero : axis K i = 0 := by simp [axis, h.1, h.2]
    have len : subspaceLength (M := space M) (⊥ : (space M).Sub Unit) = 0 :=
      CompleteValuedLattice.val_bot (L := (space M).Sub Unit)
    apply hi
    change (i : ℝ) ^ 2 * subspaceLength (M := space M) (operatorImage (act M (axis K i))) = 0
    rw [zero, act_zero, operatorImage, Sub.mapEnd_zero, len, mul_zero]

theorem resolution_axis (i : ℤ) : (resolution M).π i = act M (axis K i) := rfl

theorem supported : (resolution M).SupportedIn 1 := by
  intro i hi
  rw [resolution_axis, show axis K i = 0 by unfold axis; split_ifs <;> first | omega | rfl,
    act_zero]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval.DoubleModel
