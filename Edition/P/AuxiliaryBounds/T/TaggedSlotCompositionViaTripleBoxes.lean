/- Reading edition
Uses associativity and swap identities for triple box sums, plus invariance under shears
of the first and second slots, to show tagged slot relations compose multiplicatively
along a chain.
-/

module
public import P.AuxiliaryBounds.C.CoordinateTailsAndTaggedSlots
public import P.PrimeCoordinates.I.IndependenceAndDeterminacy

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.PeriodBound
open _root_.AuxiliaryTheory
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ} {x y z : DigitFamily W n}

private def tripleBox (x y z : DigitFamily W n) (A D Z : SampleDomain → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hz : Eqv z) {A D Z : SampleDomain → ZMod (p ^ n)}
  (h : EquivariantIndependence.GridBoundary A D Z) (hDataZ : Uniform2 Z)
include hx hy hz h hDataZ

private theorem triple_box_eq_left_assoc : tripleBox x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (dist_box_and_assoc_of_indep h.indA (hx.outputNode A h.nondegA) (hx.eqv.perm_apply_eq_of_fixes_torsion h.nondegA)
    ((hy.eqv.perm_apply_eq_of_fixes_torsion h.nondegD).mono (EquivariantIndependence.fst_factors_through_pair D Z))
    ((hz.perm_apply_eq_of_fixes_torsion hDataZ).mono (EquivariantIndependence.snd_factors_through_pair D Z))).2

private theorem triple_box_swap_left_middle : tripleBox x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [triple_box_eq_left_assoc hx hy hz h hDataZ, box_comm (x A)]
  exact (dist_box_and_assoc_of_indep h.indep_right_pair (hy.outputNode D h.nondegD) (hy.eqv.perm_apply_eq_of_fixes_torsion h.nondegD)
    ((hx.eqv.perm_apply_eq_of_fixes_torsion h.nondegA).mono (EquivariantIndependence.fst_factors_through_pair A Z))
    ((hz.perm_apply_eq_of_fixes_torsion hDataZ).mono (EquivariantIndependence.snd_factors_through_pair A Z))).2.symm

private theorem triple_box_shear_left {κ : ZMod (p ^ n)} (s : ExpansionData2.IsShiftCompatible κ x y) :
    tripleBox x y z (fun ω => A ω + κ * D ω) D Z = tripleBox x y z A D Z := by
  rw [triple_box_eq_left_assoc hx hy hz (h.left fun q => κ * q.1) hDataZ, triple_box_eq_left_assoc hx hy hz h hDataZ, s A D h.exists_uniform_multiplier_of_lifts]

omit [W.IsDense] hx hy hz in
private theorem triple_box_shear_middle {κ : ZMod (p ^ n)} (s : ExpansionData2.IsShiftCompatible κ y z)
    (A' : SampleDomain → ZMod (p ^ n)) :
    tripleBox x y z A' (fun ω => D ω + κ * Z ω) Z = tripleBox x y z A' D Z := by
  rw [tripleBox, tripleBox, s D Z (nondegenerate_pair_iff.2 ⟨h.nondegD, hDataZ, h.indepDZ⟩)]

private theorem triple_box_shear_left_mul {κ κ' : ZMod (p ^ n)} (s : ExpansionData2.IsShiftCompatible κ x y)
    (s' : ExpansionData2.IsShiftCompatible κ' y z) :
    tripleBox x y z (fun ω => A ω + κ * κ' * Z ω) D Z = tripleBox x y z A D Z := by
  have h₁ : EquivariantIndependence.GridBoundary (fun ω => A ω + -κ * D ω) D Z := h.left fun q => -κ * q.1
  rw [show (fun ω => A ω + κ * κ' * Z ω) = fun ω => A ω + -κ * D ω + κ * (D ω + κ' * Z ω) from
    funext fun ω => by ring, ← triple_box_shear_middle h hDataZ s',
    triple_box_shear_left hx hy hz (h₁.right (κ' * ·)) hDataZ s, triple_box_shear_middle h hDataZ s',
    ← triple_box_shear_left hx hy hz h₁ hDataZ s]
  congr 1; funext ω; ring

end Triple

theorem tagged_slot_index_mul (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)}
    (s : ExpansionData2.IsShiftCompatible κ x y) (s' : ExpansionData2.IsShiftCompatible κ' y z) : ExpansionData2.IsShiftCompatible (κ * κ') x z :=
  fun E E' hE => by
  obtain ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 hE
  obtain ⟨D, hD⟩ := EquivariantIndependence.exists_gridBoundary u ind
  have key := triple_box_shear_left_mul hx hy hz hD u' s s'
  rw [triple_box_swap_left_middle hx hy hz (hD.left fun q => κ * κ' * q.2) u', triple_box_swap_left_middle hx hy hz hD u'] at key
  have fix : ∀ F, Uniform2 F → determinedBy F (pair2 E E') → Invariant2 (pair2 E E') (x F ⊞₂ z E') := fun F hF hFE =>
    (stabilizer_fixed_closed_subcone _).1.box _ ((hx.eqv.perm_apply_eq_of_fixes_torsion hF).mono hFE) _ ((hz.perm_apply_eq_of_fixes_torsion u').mono (EquivariantIndependence.snd_factors_through_pair E E'))
  have c := (dist_box_and_assoc_of_indep hD.indep_right_pair (hy.outputNode D hD.nondegD) (hy.eqv.perm_apply_eq_of_fixes_torsion hD.nondegD)
    (fix _ (nondegenerate_pair_iff.1 (ExpansionData2.nondegenerate_pair_add_mul hE (κ * κ'))).1
      fun ω ω' e => by simp_all [Prod.ext_iff]) (fix E u (EquivariantIndependence.fst_factors_through_pair E E'))).1
  simpa [key] using c

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.PeriodBound
