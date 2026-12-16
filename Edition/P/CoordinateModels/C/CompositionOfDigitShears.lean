/- Reading edition
Proves shear_compatible_mul for dense W, equivariant polar x, y and equivariant z.
Reassociates triple sums, composes κ and κ' shears, and cancels y to get κ * κ'.
-/

module
public import P.PrimeCoordinates.T.TailDominanceSlotOrder
public import P.PrimeCoordinates.I.IndependenceAndGridBoundaryShifts

@[expose] public section
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.DigitShearGeometry
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ} {x y z : LevelFunction W n}

private def tripleSum (x y z : LevelFunction W n) (A D Z : SampleDomain → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hz : Eqv z) {A D Z : SampleDomain → ZMod (p ^ n)} (h : EquivariantIndependence.IndependentPairWithAuxiliary A D Z) (hDataZ : Uniform2 Z)
include hx hy hz h hDataZ

private theorem triple_box_assoc : tripleSum x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (dist_box_and_assoc_of_indep h.indA (hx.inFixedPolar A h.nondegA) (hx.eqv.invariant_of_uniform h.nondegA) ((hy.eqv.invariant_of_uniform h.nondegD).mono (EquivariantIndependence.fst_factors_through_pair D Z))
    ((hz.invariant_of_uniform hDataZ).mono (EquivariantIndependence.snd_factors_through_pair D Z))).2

private theorem triple_box_swap_left : tripleSum x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [triple_box_assoc hx hy hz h hDataZ, box_comm (x A)]
  exact (dist_box_and_assoc_of_indep h.indep_right_pair (hy.inFixedPolar D h.nondegD) (hy.eqv.invariant_of_uniform h.nondegD)
    ((hx.eqv.invariant_of_uniform h.nondegA).mono (EquivariantIndependence.fst_factors_through_pair A Z)) ((hz.invariant_of_uniform hDataZ).mono (EquivariantIndependence.snd_factors_through_pair A Z))).2.symm

private theorem triple_box_shear_first {κ : ZMod (p ^ n)} (s : DigitCombination.ShearInvariant κ x y) :
    tripleSum x y z (fun ω => A ω + κ * D ω) D Z = tripleSum x y z A D Z := by
  rw [triple_box_assoc hx hy hz h hDataZ, triple_box_assoc hx hy hz (h.left fun c => κ * c.1) hDataZ, s A D h.uniform_pair]

omit [W.IsDense] hx hy hz in
private theorem triple_box_shear_second {κ : ZMod (p ^ n)} (s : DigitCombination.ShearInvariant κ y z) (A' : SampleDomain → ZMod (p ^ n)) :
    tripleSum x y z A' (fun ω => D ω + κ * Z ω) Z = tripleSum x y z A' D Z := by
  rw [tripleSum, tripleSum, s D Z (uniform_pair_iff.2 ⟨h.nondegD, hDataZ, h.indepDZ⟩)]

private theorem triple_box_shear_product {κ κ' : ZMod (p ^ n)} (s : DigitCombination.ShearInvariant κ x y) (s' : DigitCombination.ShearInvariant κ' y z) :
    tripleSum x y z (fun ω => A ω + κ * κ' * Z ω) D Z = tripleSum x y z A D Z := by
  have back := h.left fun c => κ * -1 * c.1
  have e : (fun ω => A ω + κ * κ' * Z ω) = fun ω => (A ω + κ * -1 * D ω) + κ * (D ω + κ' * Z ω) :=
    funext fun ω => by ring
  have free : EquivariantIndependence.IndependentPairWithAuxiliary (fun ω => A ω + κ * -1 * D ω) (fun ω => D ω + κ' * Z ω) Z := back.right fun c => κ' * c
  rw [← triple_box_shear_second h hDataZ s', e, triple_box_shear_first hx hy hz free hDataZ s, triple_box_shear_second h hDataZ s',
    triple_box_shear_first hx hy hz h hDataZ (s.mul (-1))]
end Triple

theorem shear_compatible_mul (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)} (s : DigitCombination.ShearInvariant κ x y)
    (s' : DigitCombination.ShearInvariant κ' y z) : DigitCombination.ShearInvariant (κ * κ') x z := fun A Z hInput => by
  obtain ⟨hA, hDataZ, ind⟩ := uniform_pair_iff.1 hInput
  obtain ⟨D, h⟩ := EquivariantIndependence.exists_independentPairWithAuxiliary hA ind
  have h' := h.left fun c => κ * κ' * c.2
  have comm := triple_box_shear_product hx hy hz h hDataZ s s'
  rw [triple_box_swap_left hx hy hz h hDataZ, triple_box_swap_left hx hy hz h' hDataZ] at comm
  have cone := (stabilizer_fixed_closed_subcone (X := W.M.F) (pair2 A Z)).1
  have hMono := (hz.invariant_of_uniform hDataZ).mono (EquivariantIndependence.snd_factors_through_pair A Z)
  have cancel := (dist_box_and_assoc_of_indep h.indep_right_pair (hy.inFixedPolar D h.nondegD) (hy.eqv.invariant_of_uniform h.nondegD)
    (cone.box _ ((hx.eqv.invariant_of_uniform h'.nondegA).mono (EquivariantIndependence.determined_comp (fun c => c.1 + κ * κ' * c.2) (pair2 A Z))) _ hMono)
    (cone.box _ ((hx.eqv.invariant_of_uniform hA).mono (EquivariantIndependence.fst_factors_through_pair A Z)) _ hMono)).1
  rw [comm, dist_self] at cancel
  exact dist_eq_zero.1 cancel.symm

end AuxiliaryTheory.CoordinateModels.DigitShearGeometry
