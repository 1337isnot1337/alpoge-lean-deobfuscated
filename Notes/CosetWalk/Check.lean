import Notes.CosetWalk.Proof
import P.AdditionalResults.C.CosetWalkWordDecomposition
import Lean

open CosetWalk
open scoped List

/-- The steps of a walk given by its positions. -/
def steps {G : Type} [CommGroup G] (a : ℕ → G) (N : ℕ) : List G :=
  (List.range N).map fun k => a (k + 1) / a k

theorem position {G : Type} [CommGroup G] (a : ℕ → G) (N : ℕ) : a 0 * (steps a N).prod = a N := by
  rw [steps, List.prod_range_div, mul_div_cancel]

-- `type_of%` states the result with exactly the type of the source theorem.
theorem sourceDecomposition : type_of% @Computable2.exists_short_word_decomposition := by
  intro G _ H T C N a positions letters
  have stays : StaysIn H C (a 0) (steps a N) := by
    intro p hp
    have length : p.length ≤ N := by simpa [steps] using hp.length_le
    have : p = steps a p.length := by
      rw [List.prefix_iff_eq_take.mp hp, steps, ← List.map_take, List.take_range]
      simp [steps, length]
    rw [this, position]
    exact positions _ length
  obtain ⟨u, hu, rest, short, source, total⟩ := product T (steps a N) (by
    intro t ht
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
    exact letters k (List.mem_range.mp hk)) stays
  refine ⟨u, Subgroup.closure_mono ?_ hu, rest, short.le, source, ?_⟩
  · rintro _ ⟨mem, loop, -, rest⟩
    exact ⟨mem, loop, rest⟩
  · rw [← total, ← position a N, mul_div_cancel_left]

-- The steps 2, 2, 3, 3, 2, 3, 2, 2 visit the classes 0, 2, 4 modulo 5. Three loops of
-- two steps and a remainder of two steps use the same numbers.
def exampleSteps : List ℤ := [2, 2, 3, 3, 2, 3, 2, 2]

example : (List.range 9).map (fun k => (exampleSteps.take k).sum % 5) =
    [0, 2, 4, 2, 0, 2, 0, 2, 4] := by decide

example : exampleSteps ~ [[2, 3], [2, 3], [2, 3]].flatten ++ [2, 2] ∧
    exampleSteps.sum = 3 * 5 + 4 := by decide

-- If every step is 1, then `k` steps add up to `k`. A loop modulo `m` needs `k ≥ m`,
-- so `m - 1` steps visit `m` classes and contain no loop.
example (m k : ℕ) (pos : 0 < k) (closed : m ∣ k) : m ≤ k := Nat.le_of_dvd pos closed

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``exists_loop, ``StaysIn.cut, ``decompose, ``CosetWalk.product,
      ``sourceDecomposition] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    let value := ((← getConstInfo name).value? (allowOpaque := true)).get!
    if value.getUsedConstants.contains ``Computable2.exists_short_word_decomposition then
      throwError "{name} uses the original theorem"
  for (name, steps) in [
      (``decompose, [``exists_loop, ``StaysIn.cut]),
      (``CosetWalk.product, [``decompose, ``List.Perm.prod_eq]),
      (``sourceDecomposition, [``CosetWalk.product])] do
    let value := ((← getConstInfo name).value? (allowOpaque := true)).get!
    for step in steps do
      unless value.getUsedConstants.contains step do throwError "Missing step {step} in {name}"
