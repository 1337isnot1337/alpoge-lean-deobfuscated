import Notes.PathHeight.Proof
import P.Auxiliary.F.FlatValuationHalfSupportFormula
import Lean

open Finset AuxiliaryTheory PathHeight

-- Specialize the two generic results to the archive's Euclidean setting.
theorem planeWalk : type_of% @Flat.two_mul_g_le_closed_path_length := by
  intro F n v
  simpa only [F.distEq] using closedWalk F.toTensorValuation n v

theorem planeOverlap (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] {W Z : Type} [Fintype W] [DecidableEq W]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {y : V → EuclideanPlane}
    {y' : V' → EuclideanPlane} {w : W → EuclideanPlane} {z : Z → EuclideanPlane}
    (cover : Set.range w ⊆ Set.range y ∪ Set.range y')
    (shared : Set.range z ⊆ Set.range y ∩ Set.range y') :
    F.g w + F.g z ≤ F.g y + F.g y' :=
  overlap F.toTensorValuation cover shared

-- Replacing a side of length 6 by two sides of length 5 adds at most 2.
example {P : Type} (F : TensorValuation P) (a b p : P)
    (ab : F.d a b = 6) (ap : F.d a p = 5) (pb : F.d p b = 5) :
    F.g ![a, p, b] ≤ 8 := by
  have h := detour F (y := ![a, b]) (w := ![a, p, b]) (a := a) (b := b) (p := p)
    ⟨0, rfl⟩ ⟨1, rfl⟩ (by simp [Set.insert_subset_iff])
  rw [ap, pb, ab] at h
  change F.g ![a, b] = 6 at ab
  linarith

example {P : Type} (F : TensorValuation P) (a b p : P)
    (between : F.d a p + F.d p b = F.d a b) : F.g ![a, p, b] = F.d a b :=
  onShortestPath F (y := ![a, b]) (a := a) (b := b) (p := p)
    ⟨0, rfl⟩ ⟨1, rfl⟩ (by simp [Set.insert_comm]) between

open Lean Elab Command in
run_cmd do
  let original := mkPrivateNameCore `P.Auxiliary.F.FlatValuationHalfSupportFormula
    `AuxiliaryTheory.Flat.g_union_inter_le_add
  let source ← getConstInfo original
  let localProof ← getConstInfo ``planeOverlap
  unless ← liftTermElabM (Meta.isDefEq localProof.type source.type) do
    throwError "The planar overlap statements differ"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``PathHeight.overlap, ``detour, ``onShortestPath, ``closedWalk,
      ``planeWalk, ``planeOverlap, original, ``Flat.two_mul_g_le_closed_path_length] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, steps) in [
      (``PathHeight.overlap, [``TensorValuation.g_submodular]),
      (``detour, [``PathHeight.overlap, ``TensorValuation.two_g_triangle_le_perimeter]),
      (``onShortestPath, [``detour]), (``closedWalk, [``detour]),
      (``planeWalk, [``closedWalk]), (``planeOverlap, [``PathHeight.overlap])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing step {step} in {name}"
