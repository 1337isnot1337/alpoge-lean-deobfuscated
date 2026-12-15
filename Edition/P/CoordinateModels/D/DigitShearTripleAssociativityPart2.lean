/- Reading edition
Proves associativity rearrangements for a triple boxed combination and shows its
invariance under shears by tagged slot indices, deducing that tagged slot indices compose
multiplicatively from x to z.
-/

module
public import P.PrimeCoordinates.C.CoordinateTailsAndTaggedSlotsPart2
public import P.PrimeCoordinates.I.IndependenceAndDeterminacy

@[expose] public section
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.ControlledApproxOps
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ} {x y z : LevelFunction W n}

private def tripleSum (x y z : LevelFunction W n) (A D Z : SampleDomain → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hz : Eqv z) {A D Z : SampleDomain → ZMod (p ^ n)}
  (h : EquivariantIndependence.GridBoundary A D Z) (hDataZ : Uniform2 Z)
include hx hy hz h hDataZ

private theorem triple_box_assoc : tripleSum x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (dist_box_and_assoc_of_indep h.indA (hx.outputNode A h.nondegA) (hx.eqv.perm_apply_eq_of_fixes_torsion h.nondegA)
    ((hy.eqv.perm_apply_eq_of_fixes_torsion h.nondegD).mono (EquivariantIndependence.fst_factors_through_pair D Z))
    ((hz.perm_apply_eq_of_fixes_torsion hDataZ).mono (EquivariantIndependence.snd_factors_through_pair D Z))).2

private theorem triple_box_swap_left : tripleSum x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [triple_box_assoc hx hy hz h hDataZ, box_comm (x A)]
  exact (dist_box_and_assoc_of_indep h.indep_right_pair (hy.outputNode D h.nondegD) (hy.eqv.perm_apply_eq_of_fixes_torsion h.nondegD)
    ((hx.eqv.perm_apply_eq_of_fixes_torsion h.nondegA).mono (EquivariantIndependence.fst_factors_through_pair A Z))
    ((hz.perm_apply_eq_of_fixes_torsion hDataZ).mono (EquivariantIndependence.snd_factors_through_pair A Z))).2.symm

private theorem triple_box_shear_first {κ : ZMod (p ^ n)} (s : DigitCombination.TaggedSlotIndex κ x y) :
    tripleSum x y z (fun ω => A ω + κ * D ω) D Z = tripleSum x y z A D Z := by
  rw [triple_box_assoc hx hy hz (h.left fun q => κ * q.1) hDataZ, triple_box_assoc hx hy hz h hDataZ, s A D h.exists_uniform_multiplier_of_lifts]

omit [W.IsDense] hx hy hz in
private theorem triple_box_shear_second {κ : ZMod (p ^ n)} (s : DigitCombination.TaggedSlotIndex κ y z)
    (A' : SampleDomain → ZMod (p ^ n)) :
    tripleSum x y z A' (fun ω => D ω + κ * Z ω) Z = tripleSum x y z A' D Z := by
  rw [tripleSum, tripleSum, s D Z (nondegenerate_pair_iff.2 ⟨h.nondegD, hDataZ, h.indepDZ⟩)]

private theorem triple_box_shear_product {κ κ' : ZMod (p ^ n)} (s : DigitCombination.TaggedSlotIndex κ x y)
    (s' : DigitCombination.TaggedSlotIndex κ' y z) :
    tripleSum x y z (fun ω => A ω + κ * κ' * Z ω) D Z = tripleSum x y z A D Z := by
  have h₁ : EquivariantIndependence.GridBoundary (fun ω => A ω + -κ * D ω) D Z := h.left fun q => -κ * q.1
  rw [show (fun ω => A ω + κ * κ' * Z ω) = fun ω => A ω + -κ * D ω + κ * (D ω + κ' * Z ω) from
    funext fun ω => by ring, ← triple_box_shear_second h hDataZ s',
    triple_box_shear_first hx hy hz (h₁.right (κ' * ·)) hDataZ s, triple_box_shear_second h hDataZ s',
    ← triple_box_shear_first hx hy hz h₁ hDataZ s]
  congr 1; funext ω; ring

end Triple

theorem shear_compatible_mul (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)}
    (s : DigitCombination.TaggedSlotIndex κ x y) (s' : DigitCombination.TaggedSlotIndex κ' y z) : DigitCombination.TaggedSlotIndex (κ * κ') x z :=
  fun E E' hE => by
  obtain ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 hE
  obtain ⟨D, hD⟩ := EquivariantIndependence.exists_gridBoundary u ind
  have key := triple_box_shear_product hx hy hz hD u' s s'
  rw [triple_box_swap_left hx hy hz (hD.left fun q => κ * κ' * q.2) u', triple_box_swap_left hx hy hz hD u'] at key
  have fix : ∀ F, Uniform2 F → determinedBy F (pair2 E E') → Invariant2 (pair2 E E') (x F ⊞₂ z E') := fun F hF hFE =>
    (stabilizer_fixed_closed_subcone _).1.box _ ((hx.eqv.perm_apply_eq_of_fixes_torsion hF).mono hFE) _ ((hz.perm_apply_eq_of_fixes_torsion u').mono (EquivariantIndependence.snd_factors_through_pair E E'))
  have c := (dist_box_and_assoc_of_indep hD.indep_right_pair (hy.outputNode D hD.nondegD) (hy.eqv.perm_apply_eq_of_fixes_torsion hD.nondegD)
    (fix _ (nondegenerate_pair_iff.1 (DigitCombination.nondegenerate_shear2 hE (κ * κ'))).1
      fun ω ω' e => by simp_all [Prod.ext_iff]) (fix E u (EquivariantIndependence.fst_factors_through_pair E E'))).1
  simpa [key] using c

end AuxiliaryTheory.CoordinateModels.ControlledApproxOps
