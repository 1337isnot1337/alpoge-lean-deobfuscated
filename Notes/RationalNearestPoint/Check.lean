import Notes.RationalNearestPoint.Proof
import P.Varieties.M.MinimumNormConvexCombination
import Lean

open Matrix RationalNearestPoint
open ProjectiveVarieties2.K

-- Over ℚ the angle condition is the source statement.
theorem sourcePoint : type_of% @exists_min_norm_convex_combination := by
  intro ι σ _ _ _ w
  obtain ⟨c, hc, angle⟩ := nearest w
  exact ⟨c, hc.nonneg, hc.total, angle⟩

def triangle : Fin 3 → Fin 2 → ℚ := ![![2, 0], ![0, 4], ![3, 3]]

-- The foot of the affine span is the origin, with one negative weight.
example : ∑ s, (![6/5, 3/5, -4/5] : Fin 3 → ℚ) s = 1 ∧ mix triangle ![6/5, 3/5, -4/5] = 0 := by
  constructor
  · simp [Fin.sum_univ_three]; norm_num
  · ext i; fin_cases i <;>
      simp [Fintype.linearCombination_apply, Fin.sum_univ_three, triangle] <;> norm_num

-- From the centroid, 5/17 of the way to the origin reaches the opposite side.
example : (![1/3, 1/3, 1/3] : Fin 3 → ℚ) + (5/17 : ℚ) • (![6/5, 3/5, -4/5] - ![1/3, 1/3, 1/3]) =
    ![10/17, 7/17, 0] := by
  ext i; fin_cases i <;> simp <;> norm_num

theorem triangleNearest : mix triangle ![4/5, 1/5, 0] = ![8/5, 4/5] ∧
    ∀ t, (![8/5, 4/5] : Fin 2 → ℚ) ⬝ᵥ ![8/5, 4/5] ≤ ![8/5, 4/5] ⬝ᵥ triangle t := by
  constructor
  · ext i; fin_cases i <;>
      simp [Fintype.linearCombination_apply, Fin.sum_univ_three, triangle] <;> norm_num
  · intro t
    fin_cases t <;> simp [triangle, dotProduct, Fin.sum_univ_two] <;> norm_num

-- Other points of the triangle have larger squared length.
example (d : Fin 3 → ℚ) (hd : Convex Finset.univ d) : 16 / 5 ≤ mix triangle d ⬝ᵥ mix triangle d := by
  have h := gap triangle (c := ![4/5, 1/5, 0]) (d := d)
    (by rw [triangleNearest.1]; exact triangleNearest.2) hd
  have pos := square_nonneg (mix triangle d - mix triangle ![4/5, 1/5, 0])
  have value : mix triangle ![4/5, 1/5, 0] ⬝ᵥ mix triangle ![4/5, 1/5, 0] = 16 / 5 := by
    rw [triangleNearest.1]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  linarith

-- A convex quartic need not have a least value on the rational interval [1, 2].
-- One Newton step for √2 always improves the value.
theorem quarticHasNoMinimum (x : ℚ) (h1 : 1 ≤ x) (h2 : x ≤ 2) :
    ∃ y, 1 ≤ y ∧ y ≤ 2 ∧ (y ^ 2 - 2) ^ 2 < (x ^ 2 - 2) ^ 2 := by
  have x0 : 0 < x := by linarith
  have ne : x ^ 2 - 2 ≠ 0 := by
    intro h
    refine irrational_sqrt_two ⟨x, ?_⟩
    have : (x : ℝ) ^ 2 = 2 := by exact_mod_cast sub_eq_zero.1 h
    rw [← this, Real.sqrt_sq (by exact_mod_cast x0.le)]
  have step : ((x + 2 / x) / 2) ^ 2 - 2 = (x ^ 2 - 2) * ((x ^ 2 - 2) / (4 * x ^ 2)) := by
    field_simp
    ring
  refine ⟨(x + 2 / x) / 2, ?_, ?_, ?_⟩
  · have : 1 ≤ 2 / x := (one_le_div x0).2 h2
    linarith
  · have : 2 / x ≤ 2 := (div_le_iff₀ x0).2 (by linarith)
    linarith
  · rw [step, mul_pow]
    have small : ((x ^ 2 - 2) / (4 * x ^ 2)) ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, abs_lt, lt_div_iff₀ (by positivity), div_lt_one (by positivity)]
      constructor <;> nlinarith
    exact mul_lt_of_lt_one_right (by positivity) small

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let source := ``exists_min_norm_convex_combination
  for name in [``foot, ``reach_facet, ``exists_shortest, ``nearest, ``RationalNearestPoint.gap,
      ``point_unique, ``sourcePoint, ``triangleNearest, ``quarticHasNoMinimum, source] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, steps) in [
      (``foot, [``projection]), (``reach_facet, [``toward]),
      (``exists_shortest, [``foot, ``reach_facet]), (``nearest, [``exists_shortest]),
      (``point_unique, [``RationalNearestPoint.gap]), (``sourcePoint, [``nearest])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing step {step} in {name}"
    if deps.contains source then throwError "{name} uses the original conclusion"
