/- Reading edition
Defines upper stacks using frames and establishes their equivariance, dimension-dependent
norms, Gram bounds and cancellation properties on coordinate subspaces.
-/

module

public import P.PrimeCoordinates.E.ExistenceAndUniquenessOfFrames

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Top
open MetricCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {Q : VectorFiltrationSystem a}

def UpperStack (Q : VectorFiltrationSystem a) (B : SubFamily p) : M.F := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (PrimePowerCombination Q B)

variable {B B' C : SubFamily p} {ξ : M.F} {d : CoordSpace p}
theorem frame_upperStack (Q : VectorFiltrationSystem a) (B : SubFamily p) [FiniteDimensional (ZMod p) B] : PrimePowerCombination Q B (UpperStack Q B) :=
  Classical.epsilon_spec (exists_frame Q B)

variable (hQ : Q.AvoidsZeroDirection)
include hQ
theorem upperStack_bot : UpperStack Q ⊥ = 0 := (frame_upperStack Q ⊥).unique2 hQ .bot
theorem upperStack_sup_line [FiniteDimensional (ZMod p) B] (hd : d ∉ B) : UpperStack Q (joinedRays d ⊔ B) = Q.F d ⊞₂ UpperStack Q B :=
  (frame_upperStack Q _).unique2 hQ ((frame_upperStack Q B).step hd)
theorem upperStack_line (hd : d ≠ 0) : UpperStack Q (joinedRays d) = Q.F d := by
  simpa [upperStack_bot hQ] using upperStack_sup_line hQ (B := ⊥) (d := d) (by simpa using hd)
theorem upperStack_equivariant (g : finitaryGL p) (B : SubFamily p) [FiniteDimensional (ZMod p) B] :
    a.toFiltration3 g (UpperStack Q B) = UpperStack Q (B.map g.1.toLinearMap) := ((frame_upperStack Q B).map g).unique2 hQ (frame_upperStack Q _)
theorem norm_upperStack_sq (B : SubFamily p) [FiniteDimensional (ZMod p) B] : norm2 (UpperStack Q B) ^ 2 = exists_lattice_matrix_factorization Q * finrank (ZMod p) B :=
  (frame_upperStack Q B).norm_sq_eq_weighted_step_sum hQ
theorem gram_upperStack_sub_rank_mono [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ pairing2 ξ (Q.F u)) :
    pairing2 ξ (UpperStack Q C) - t * finrank (ZMod p) C ≤ pairing2 ξ (UpperStack Q B) - t * finrank (ZMod p) B := by
  refine induction_by_adjoining_lines (P := fun D => _ ≤ pairing2 ξ (UpperStack Q D) - t * finrank (ZMod p) D) le le_rfl
    fun D d hD hd hd' ih => ?_
  have := finiteDimensional_of_le hD
  rw [upperStack_sup_line hQ hd', finrank_sup_line_of_notMem hd']
  linarith [inner_box_left_of_compatible ξ (Q.F d) (UpperStack Q D), ht d hd (ne_zero_of_notMem hd')]
theorem gram_upperStack_of_le [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    pairing2 (UpperStack Q C) (UpperStack Q B) = exists_lattice_matrix_factorization Q * finrank (ZMod p) C := by
  have := finiteDimensional_of_le le
  have lines := (frame_upperStack Q B).line_weight_le_gram hQ
  have up := gram_upperStack_sub_rank_mono hQ le lines
  rw [inner_self, norm_upperStack_sq hQ] at up
  rw [inner_comm]
  exact le_antisymm (by linarith) ((frame_upperStack Q C).mul_finrank_le_gram fun u hu => lines u (le hu))
theorem common_rank_le_gram_upperStack [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) B'] (le : C ≤ B) (le' : C ≤ B') :
    exists_lattice_matrix_factorization Q * finrank (ZMod p) C ≤ pairing2 (UpperStack Q B) (UpperStack Q B') := by
  have up := gram_upperStack_sub_rank_mono hQ le' (t := 0) fun u _ hu => inner_comm (Q.F u) _ ▸ (frame_upperStack Q B).gram_vector_frame_nonneg hu
  rw [inner_comm, gram_upperStack_of_le hQ le] at up
  linarith
theorem cancelsOnSteps_upperStack_coord {n n' : M.F} (h : Filtration2.IsOpposite n n') (hk : ∀ i, Filtration2.CancelsOnSteps n n' (Q.F (e p i))) (s : Finset ℕ) :
    Filtration2.CancelsOnSteps n n' (UpperStack Q (coord2 p s)) := by
  induction s using Finset.induction_on with
  | empty => rw [coord_empty, upperStack_bot hQ]; exact h.compatible_iff_params_ok.2 (compatible_zero _ _)
  | insert i s hi ih =>
    rw [coord_insert, upperStack_sup_line hQ (mt basis_mem_coord_iff.1 hi)]
    exact h.compatible_box (hk i) ih

omit hQ in
theorem defect_bound_on_basis {G : EquivariantFiltrationPair a} (h : Q.HasDefectBound G) (i : ℕ) : G.cancelsAt 0 (Q.F (e p i)) := by
  obtain rfl | hi := eq_or_ne i 0
  · exact h.1
  have fix : Equiv.swap 1 i 0 = 0 := Equiv.swap_apply_of_ne_of_ne zero_ne_one hi.symm
  have hDimIff := (mapFiltration_cancelsOnSteps_iff (a.hom (swapCoords p 1 i)) (a.size2 _ Unit)).2 h.2
  rw [← GroupAction2.toFiltration3, ← GroupAction2.toFiltration3, ← GroupAction2.toFiltration3, G.F_equivariant _ _ (e_ne_zero2 0), G.G_equivariant _ _ (admissible_coordForm 0),
    Q.F_equivariant _ _ (e_ne_zero2 1)] at hDimIff
  have form : dualAction (swapCoords p 1 i) (coordForm2 p 0) = coordForm2 p 0 := by rw [swapCoords, dualAction_ofFinitaryPerm_coordForm, fix]
  rw [dualAction] at form
  rwa [form, swapCoords, ofFinitaryPerm_e, ofFinitaryPerm_e, fix, Equiv.swap_apply_left] at hDimIff

end AuxiliaryTheory.PrimeCoordinates.Top
