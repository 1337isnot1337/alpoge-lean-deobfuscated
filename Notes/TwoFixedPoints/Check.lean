import Notes.TwoFixedPoints.Proof
import P.Consequences.F.FiniteActionsWithTwoFixedPoints
import Lean

open TwoFixedPoints

-- `type_of%` states each result with exactly the type of the source theorem.
theorem sourceClassification : type_of% @ArithmeticResults.branch_divisor_classification := by
  intro n s hn proper sum
  rcases Nat.lt_or_ge 1 n with large | small
  · rcases orbit_sizes large proper sum with rfl | ⟨k, -, -, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> simp
  · exact Or.inl (by omega)

theorem sourceTrichotomy : type_of% @ArithmeticResults.trichotomy_of_two_fixed_points := by
  intro H X _ _ _ _ two
  rcases subsingleton_or_nontrivial H with _ | _
  · exact Or.inl Nat.card_unique
  have exceptional : (Nat.card H = 12 ∧ shortOrbits H X = {6, 4, 4} ∨
      Nat.card H = 24 ∧ shortOrbits H X = {12, 8, 6} ∨
      Nat.card H = 60 ∧ shortOrbits H X = {30, 20, 12}) →
      ∀ h : H, ∃ e ∈ Finset.Icc 1 5, h ^ e = 1 := by
    intro rows h
    by_cases hh : h = 1
    · exact ⟨1, by simp, by simp [hh]⟩
    obtain ⟨d, hd, e, product, power⟩ := exists_pow_eq_one two hh
    refine ⟨e, Finset.mem_Icc.mpr ?_, power⟩
    rcases rows with ⟨order, sizes⟩ | ⟨order, sizes⟩ | ⟨order, sizes⟩ <;>
    · simp only [sizes, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl <;> omega
  rcases TwoFixedPoints.table two with sizes | ⟨k, -, -, sizes⟩ | row | row | row
  · obtain ⟨x, y, xy, fixed⟩ := fixed_pair two sizes
    obtain ⟨h, hh⟩ := exists_ne (1 : H)
    exact Or.inr (Or.inl ⟨x, y, xy, fun g => Or.inl (fixed g), h, hh, fixed h⟩)
  · exact Or.inr (Or.inl (exchanged_pair (by simp [sizes])))
  · exact Or.inr (Or.inr ⟨by simp [row.1], exceptional (by simp [row])⟩)
  · exact Or.inr (Or.inr ⟨by simp [row.1], exceptional (by simp [row])⟩)
  · exact Or.inr (Or.inr ⟨by simp [row.1], exceptional (by simp [row])⟩)

-- The rotations of a tetrahedron are the 12 even permutations of its vertices.
-- A face is labelled by the opposite vertex and an edge by its two ends.
-- Each rotation other than 1 fixes two of the 4 + 4 + 6 vertices, faces and edges.
theorem tetrahedron : ((Finset.univ : Finset (Equiv.Perm (Fin 4))).filter
      (fun σ => Equiv.Perm.sign σ = 1)).card = 12 ∧
    ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 → σ ≠ 1 →
      (Finset.univ.filter fun i => σ i = i).card + (Finset.univ.filter fun i => σ i = i).card +
        ((Finset.univ.powersetCard 2).filter fun e => e.map σ.toEmbedding = e).card = 2 := by
  decide +kernel

-- The exceptional rows satisfy the counting equation `∑ (n - d) = 2 * (n - 1)`.
example : (12 - 6) + (12 - 4) + (12 - 4) = 2 * (12 - 1) ∧
    (24 - 12) + (24 - 8) + (24 - 6) = 2 * (24 - 1) ∧
    (60 - 30) + (60 - 20) + (60 - 12) = 2 * (60 - 1) := by decide

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let original := [``ArithmeticResults.branch_divisor_classification,
    ``ArithmeticResults.trichotomy_of_two_fixed_points]
  for name in [``three_orbits, ``orbit_sizes, ``TwoFixedPoints.table, ``exists_pow_eq_one,
      ``exponents_of_sixty, ``fixed_pair, ``exchanged_pair, ``sourceClassification,
      ``sourceTrichotomy, ``tetrahedron] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    let value := ((← getConstInfo name).value? (allowOpaque := true)).get!
    for source in original do
      if value.getUsedConstants.contains source then
        throwError "{name} uses the original theorem {source}"
  for (name, steps) in [
      (``orbit_sizes, [``three_orbits]),
      (``TwoFixedPoints.table,
        [``orbit_sizes, ``ArithmeticResults.orbit_defect_sum_of_two_fixed_points]),
      (``exists_pow_eq_one, [``short_of_fixed]),
      (``fixed_pair, [``short_of_fixed])] do
    let value := ((← getConstInfo name).value? (allowOpaque := true)).get!
    for step in steps do
      unless value.getUsedConstants.contains step do throwError "Missing step {step} in {name}"
