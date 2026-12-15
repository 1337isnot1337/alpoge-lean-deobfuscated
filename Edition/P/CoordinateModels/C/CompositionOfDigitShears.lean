/- Reading edition
Uses reassociation and successive shear identities for three level functions to establish
compatibility of the outer functions with the product coefficient.
-/

module
public import P.PrimeCoordinates.T.TailDominanceSlotOrder
public import P.PrimeCoordinates.I.IndependenceAndGridBoundaryShifts

@[expose] public section
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.DigitShearGeometry
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ} {x y z : LevelFunction W n}

private def degree_blockSum_ge (x y z : LevelFunction W n) (A D Z : SampleDomain → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hz : Eqv z) {A D Z : SampleDomain → ZMod (p ^ n)} (h : EquivariantIndependence.GridBoundary A D Z) (hDataZ : Uniform2 Z)
include hx hy hz h hDataZ

private theorem triple_box_assoc : degree_blockSum_ge x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (dist_box_and_assoc_of_indep h.indA (hx.outputNode A h.nondegA) (hx.eqv.perm_apply_eq_of_fixes_torsion h.nondegA) ((hy.eqv.perm_apply_eq_of_fixes_torsion h.nondegD).mono (EquivariantIndependence.fst_factors_through_pair D Z))
    ((hz.perm_apply_eq_of_fixes_torsion hDataZ).mono (EquivariantIndependence.snd_factors_through_pair D Z))).2

private theorem triple_box_swap_left : degree_blockSum_ge x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [triple_box_assoc hx hy hz h hDataZ, box_comm (x A)]
  exact (dist_box_and_assoc_of_indep h.indep_right_pair (hy.outputNode D h.nondegD) (hy.eqv.perm_apply_eq_of_fixes_torsion h.nondegD)
    ((hx.eqv.perm_apply_eq_of_fixes_torsion h.nondegA).mono (EquivariantIndependence.fst_factors_through_pair A Z)) ((hz.perm_apply_eq_of_fixes_torsion hDataZ).mono (EquivariantIndependence.snd_factors_through_pair A Z))).2.symm

private theorem triple_box_shear_first {κ : ZMod (p ^ n)} (s : DigitCombination.TaggedSlotIndex κ x y) :
    degree_blockSum_ge x y z (fun ω => A ω + κ * D ω) D Z = degree_blockSum_ge x y z A D Z := by
  rw [triple_box_assoc hx hy hz h hDataZ, triple_box_assoc hx hy hz (h.left fun c => κ * c.1) hDataZ, s A D h.exists_uniform_multiplier_of_lifts]

omit [W.IsDense] hx hy hz in
private theorem triple_box_shear_second {κ : ZMod (p ^ n)} (s : DigitCombination.TaggedSlotIndex κ y z) (A' : SampleDomain → ZMod (p ^ n)) :
    degree_blockSum_ge x y z A' (fun ω => D ω + κ * Z ω) Z = degree_blockSum_ge x y z A' D Z := by
  rw [degree_blockSum_ge, degree_blockSum_ge, s D Z (nondegenerate_pair_iff.2 ⟨h.nondegD, hDataZ, h.indZ⟩)]

private theorem triple_box_shear_product {κ κ' : ZMod (p ^ n)} (s : DigitCombination.TaggedSlotIndex κ x y) (s' : DigitCombination.TaggedSlotIndex κ' y z) :
    degree_blockSum_ge x y z (fun ω => A ω + κ * κ' * Z ω) D Z = degree_blockSum_ge x y z A D Z := by
  have back := h.left fun c => κ * -1 * c.1
  have e : (fun ω => A ω + κ * κ' * Z ω) = fun ω => (A ω + κ * -1 * D ω) + κ * (D ω + κ' * Z ω) :=
    funext fun ω => by ring
  have free : EquivariantIndependence.GridBoundary (fun ω => A ω + κ * -1 * D ω) (fun ω => D ω + κ' * Z ω) Z := back.right fun c => κ' * c
  rw [← triple_box_shear_second h hDataZ s', e, triple_box_shear_first hx hy hz free hDataZ s, triple_box_shear_second h hDataZ s',
    triple_box_shear_first hx hy hz h hDataZ (s.mul (-1))]
end Triple

theorem shear_compatible_mul (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)} (s : DigitCombination.TaggedSlotIndex κ x y)
    (s' : DigitCombination.TaggedSlotIndex κ' y z) : DigitCombination.TaggedSlotIndex (κ * κ') x z := fun A Z hLinearEq => by
  obtain ⟨hA, hDataZ, ind⟩ := nondegenerate_pair_iff.1 hLinearEq
  obtain ⟨D, h⟩ := EquivariantIndependence.exists_gridBoundary hA ind
  have h' := h.left fun c => κ * κ' * c.2
  have comm := triple_box_shear_product hx hy hz h hDataZ s s'
  rw [triple_box_swap_left hx hy hz h hDataZ, triple_box_swap_left hx hy hz h' hDataZ] at comm
  have cone := (stabilizer_fixed_closed_subcone (X := W.M.F) (pair2 A Z)).1
  have hMonoZ := (hz.perm_apply_eq_of_fixes_torsion hDataZ).mono (EquivariantIndependence.snd_factors_through_pair A Z)
  have cancel := (dist_box_and_assoc_of_indep h.indep_right_pair (hy.outputNode D h.nondegD) (hy.eqv.perm_apply_eq_of_fixes_torsion h.nondegD)
    (cone.box _ ((hx.eqv.perm_apply_eq_of_fixes_torsion h'.nondegA).mono (EquivariantIndependence.determined_comp (fun c => c.1 + κ * κ' * c.2) (pair2 A Z))) _ hMonoZ)
    (cone.box _ ((hx.eqv.perm_apply_eq_of_fixes_torsion hA).mono (EquivariantIndependence.fst_factors_through_pair A Z)) _ hMonoZ)).1
  rw [comm, dist_self] at cancel
  exact dist_eq_zero.1 cancel.symm

end AuxiliaryTheory.CoordinateModels.DigitShearGeometry
