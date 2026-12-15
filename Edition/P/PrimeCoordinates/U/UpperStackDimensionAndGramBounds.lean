/- Reading edition
Defines the upper stack of a subspace and derives its line extension rule, equivariance,
squared norm formula, Gram bounds, and coordinate cancellation properties.
-/

module

public import P.PrimeCoordinates.U.UniqueFiltrationFramesByLineExtension

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Top
open MetricCone
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
  {Q : VectorFiltrationSystem a}
def UpperStack (Q : VectorFiltrationSystem a) (B : SubFamily p) : M.F := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (PrimePowerCombination Q B)

variable {B B' C : SubFamily p} {ξ : M.F} {d : CoordSpace p}
theorem frame_upperStack (Q : VectorFiltrationSystem a) (B : SubFamily p) [FiniteDimensional (ZMod p) B] : PrimePowerCombination Q B (UpperStack Q B) :=
  Classical.epsilon_spec (exists_frame Q B)

variable (hQ : Q.AvoidsZeroDirection)
include hQ
theorem upperStack_bot : UpperStack Q ⊥ = 0 := (frame_upperStack Q ⊥).unique2 hQ .bot
theorem upperStack_sup_line [FiniteDimensional (ZMod p) B] (hd : d ∉ B) :
    UpperStack Q (joinedRays d ⊔ B) = Q.F d ⊞₂ UpperStack Q B := by
  exact (frame_upperStack Q _).unique2 hQ ((frame_upperStack Q B).step hd)
theorem upperStack_line (hd : d ≠ 0) : UpperStack Q (joinedRays d) = Q.F d := by
  simpa [upperStack_bot hQ] using upperStack_sup_line hQ (B := ⊥) (by simpa using hd)
theorem upperStack_equivariant (g : finitaryGL p) (B : SubFamily p) [FiniteDimensional (ZMod p) B] :
    a.toFiltration3 g (UpperStack Q B) = UpperStack Q (B.map g.1.toLinearMap) := by
  exact ((frame_upperStack Q B).map g).unique2 hQ (frame_upperStack Q _)
theorem norm_upperStack_sq (B : SubFamily p) [FiniteDimensional (ZMod p) B] :
    norm2 (UpperStack Q B) ^ 2 = exists_lattice_matrix_factorization Q * finrank (ZMod p) B := (frame_upperStack Q B).norm_sq_eq_weighted_step_sum hQ
theorem gram_upperStack_sub_rank_mono [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t : ℝ}
    (ht : ∀ u ∈ B, u ≠ 0 → t ≤ pairing2 ξ (Q.F u)) :
    pairing2 ξ (UpperStack Q C) - t * finrank (ZMod p) C ≤ pairing2 ξ (UpperStack Q B) - t * finrank (ZMod p) B := by
  refine induction_by_adjoining_lines (P := fun D => pairing2 ξ (UpperStack Q C) - t * finrank (ZMod p) C ≤
    pairing2 ξ (UpperStack Q D) - t * finrank (ZMod p) D) le le_rfl fun D d hDim hMAux hStep ih => ?_
  have := Submodule.finiteDimensional_of_le hDim
  rw [upperStack_sup_line hQ hStep, finrank_sup_line_of_notMem hStep]
  linarith [inner_box_left_of_compatible ξ (Q.F d) (UpperStack Q D), ht d hMAux (ne_zero_of_notMem hStep)]
theorem gram_upperStack_of_le [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    pairing2 (UpperStack Q C) (UpperStack Q B) = exists_lattice_matrix_factorization Q * finrank (ZMod p) C := by
  have := Submodule.finiteDimensional_of_le le
  have lines := (frame_upperStack Q B).line_weight_le_gram hQ
  have up := gram_upperStack_sub_rank_mono hQ le lines
  rw [inner_self, norm_upperStack_sq hQ, sub_self] at up
  linarith [(frame_upperStack Q C).mul_finrank_le_gram fun u hu u0 => lines u (le hu) u0, inner_comm (UpperStack Q C) (UpperStack Q B)]
theorem common_rank_le_gram_upperStack [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) B'] (le : C ≤ B)
    (le' : C ≤ B') : exists_lattice_matrix_factorization Q * finrank (ZMod p) C ≤ pairing2 (UpperStack Q B) (UpperStack Q B') := by
  have h := gram_upperStack_sub_rank_mono hQ le' (ξ := UpperStack Q B) (t := 0) fun u _ u0 =>
    (inner_comm _ _).trans_ge ((frame_upperStack Q B).gram_vector_frame_nonneg u0)
  linarith [gram_upperStack_of_le hQ le, inner_comm (UpperStack Q C) (UpperStack Q B)]
theorem cancelsOnSteps_upperStack_coord {n n' : M.F} (h : Filtration2.IsOpposite n n') (hk : ∀ i, Filtration2.CancelsOnSteps n n' (Q.F (e p i)))
    (s : Finset ℕ) : Filtration2.CancelsOnSteps n n' (UpperStack Q (coord2 p s)) := by
  induction s using Finset.induction_on with
  | empty => rw [coord_empty, upperStack_bot hQ]; exact (h.compatible_iff_inner_add_eq_zero _).2 (compatible_zero _ _)
  | insert i s hi ih =>
    rw [coord_insert, upperStack_sup_line hQ (basis_mem_coord_iff.not.2 hi)]
    exact (h.compatible_iff_inner_add_eq_zero _).2 (Orthogonal2.box h ((h.compatible_iff_inner_add_eq_zero _).1 (hk i)) ((h.compatible_iff_inner_add_eq_zero _).1 ih))
omit hQ in
theorem defect_bound_on_basis {G : EquivariantFiltrationPair a} (h : Q.HasDefectBound G) (i : ℕ) : G.cancelsAt 0 (Q.F (e p i)) := by
  obtain hi | hi := lt_or_ge i 2
  · interval_cases i; exacts [h.1, h.2]
  let g := swapCoords p 1 i
  have ⟨e0, s0⟩ : g.1 (e p 0) = e p 0 ∧ dualAction g (coordForm2 p 0) = coordForm2 p 0 := by
    simp [g, swapCoords, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega : 0 ≠ i)]
  rw [dualAction] at s0
  have e1 : g.1 (e p 1) = e p i := by simp [g, swapCoords]
  change Filtration2.CancelsOnSteps (G.F (e p 0)) (G.H (coordForm2 p 0)) _
  rw [← e0, ← s0, ← e1, ← G.F_equivariant2 g _ (e_ne_zero2 0), ← G.H_equivariant g _ (admissible_coordForm 0),
    ← Q.F_equivariant2 g _ (e_ne_zero2 1)]
  exact (mapFiltration_cancelsOnSteps_iff _ _).2 h.2

end AuxiliaryTheory.PrimeCoordinates.Top
