import RationalAbc.LocalEstimate.DoubleWeights

/-!
# From the standard action to the half indicator

A cut between −1/2 and 1/2 inclusive on the right sees precisely
the first coordinate. Moving that axis by the target frame gives
the graph (w, s • w), or the vertical axis at infinity. Outside this
interval the cut is either the entire space or zero.

This identifies the directions for an alternative proof of the
doubling step in P.M70192:62–69.
-/

open Matrix
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval.DoubleModel
open GapFrame WeightAction
variable {K : Type} [Field K] (M : ValuedSpace.{0} K)

private theorem middle : (resolution M).atLeast 0 = operatorImage ((resolution M).π 0) := by
  refine le_antisymm (iSup_le fun l => iSup_le fun h => ?_) ((resolution M).image_le_atLeast le_rfl)
  by_cases e : l = 0
  · rw [e]
  · rw [supported M l (by omega), operatorImage, Sub.mapEnd_zero]
    exact bot_le

private theorem axis_action (s : OnePoint K) (x : Fin 2 → M.W) (k : Fin 2) :
    matrixAction M.W ((targetFrame s).1 * axis K 0) x k = direction s k • x 0 := by
  cases s with
  | infty =>
    change matrixAction M.W (!![(0 : K), -1; 1, 0] * axis K 0) x k = _
    fin_cases k <;> simp [axis, Fin.sum_univ_two, matrixAction_apply,
      direction, JetSteps.representative]
  | coe t =>
    change matrixAction M.W (!![1, 0; t, 1] * axis K 0) x k = _
    fin_cases k <;> simp [axis, Fin.sum_univ_two, matrixAction_apply,
      direction, JetSteps.representative]

private theorem axis_line (s : OnePoint K) :
    ((resolution M).atLeast 0).mapEnd (representation M (targetFrame s)).1 = line M s := by
  rw [middle, operatorImage, ← Sub.mapEnd_mul, representation_action, resolution_axis, ← act_mul]
  apply Sub.ext
  intro x
  refine Sub.mem_mapEnd.trans (Iff.trans ?_ (mem_line M).symm)
  constructor
  · rintro ⟨y, _, rfl⟩
    refine ⟨y () 0, funext fun i => funext fun k => ?_⟩
    cases i
    exact axis_action M s _ _
  · rintro ⟨w, rfl⟩
    exact ⟨fun _ => ![w, 0], trivial, funext fun _ => funext fun k => axis_action M s ![w, 0] k⟩

theorem direction_eq (s : OnePoint K) :
    weightDirection (resolution M) (representation M) s = halfIndicator (line M s) := by
  refine LatticeFiltration.ext <| funext fun a => ?_
  rw [weightDirection_step, step_halfIndicator]
  split_ifs with lo hi
  · have h : ⌈a - 1 / 2⌉ ≤ -(↑(1 : ℕ) : ℤ) := by
      rw [Int.ceil_le]
      push_cast
      linarith
    rw [(supported M).atLeast_eq_top h]
    obtain ⟨φ, hφ⟩ := exists_hom_of_unit (representation M (targetFrame s))
    rw [← hφ, φ.app_top]
  · have h : ⌈a - 1 / 2⌉ = (0 : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [h, axis_line]
  · have h : (↑(1 : ℕ) : ℤ) ≤ ⌈a - 1 / 2⌉ := by
      have : ¬ ⌈a - 1 / 2⌉ ≤ (0 : ℤ) := by rw [Int.ceil_le]; push_cast; linarith
      omega
    rw [(supported M).atLeast_eq_bot h]
    exact (Sub.gc_mapEnd_comapEnd _).l_bot

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval.DoubleModel
