/- Reading edition
For vectors whose second coordinate vanishes, finds basis vectors with nonzero pairing. It
derives vanishing gram values against indicator sets and proves nonnegativity of gram
pairings through group-translation arguments.
-/

module

public import P.PrimeCoordinates.S.StepFiberGramIdentities
import P.PrimeCoordinates.F.FinitaryActionTransitivityAndReindexing

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.PushLemmas
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
  {a₂ : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair WeightedCopies

theorem coord_two_reindexed_swap_eq_zero {n : ℕ} (hn : n ≠ 1) (s : OnePoint (ZMod p)) :
    coordForm2 p 2 ((reindexHom p succEmbedding (swapCoords p 0 n)).1 (projectiveVector s)) = 0 := by
  have h₁ : (reindexHom p succEmbedding (swapCoords p 0 n)).1 (e p 1) = e p (n + 1) := by
    simpa using reindexHom_embedVector succEmbedding (swapCoords p 0 n) (e p 0)
  induction s using OnePoint.rec <;>
    simp [projectiveVector, h₁, reindexHom_e_of_notMem_range succEmbedding _ zero_notMem_range_succEmbedding, show (2 : ℕ) ≠ n + 1 by omega]

theorem exists_basis_in_coord_two_kernel {v : CoordSpace p} (hWitness : v ≠ 0) (h : coordForm2 p 2 v = 0) :
    ∃ j, coordForm2 p 2 (e p j) = 0 ∧ vectorToForm v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hWitness
  refine ⟨j, ?_, by rwa [vectorToForm_symm, vectorToForm_e]⟩
  rw [coordForm_e, ite_eq_right_iff]
  rintro rfl
  exact absurd h hj

theorem gram_indicator_zero_of_cell_split (X : EquivariantFiltrationPair a) {A : M.Sub Unit}
    (hA : ∀ v ψ, coordForm2 p 2 v = 0 → IsAdmissibleForm p ψ → ψ v ≠ 0 → Filtration2.IsCellSplit (X.F v) (X.H ψ) A)
    {v : CoordSpace p} (hWitness : v ≠ 0) (h : coordForm2 p 2 v = 0) :
    pairing2 (Filtration2.indicator2 A) (X.F v) = 0 ∧ pairing2 (Filtration2.indicator2 A) (X.H (vectorToForm v)) = 0 := by
  obtain ⟨j, hj2, hj⟩ := exists_basis_in_coord_two_kernel hWitness h
  have hNeZero : coordForm2 p j v ≠ 0 := by rwa [vectorToForm_symm, vectorToForm_e] at hj
  exact ⟨(X.gram_indicator_zero_of_cellSplit (.inr (admissible_coordForm 2)) hA h (admissible_coordForm j) hNeZero).1,
    (X.gram_indicator_zero_of_cellSplit (.inr (admissible_coordForm 2)) hA hj2 (admissible_vectorToForm hWitness) hj).2⟩
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : EquivariantFiltrationPair a₂}
  (Φ : EquivariantFamilyData X 0)
variable {i : EquivariantEmbedding a a₂} (hΦ : Φ.Good i) {z : M.F} (h₀ : pairing2 (i.toFiltration3 z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, coordForm2 p 2 v = 0 → pairing2 (i.toFiltration3 z) (X.F v) = 0)
include hΦ h₀ hz
theorem gram_basis_dual_nonneg_of_ne_one {n : ℕ} (hn : n ≠ 1) : 0 ≤ pairing2 (i.toFiltration3 z) (Φ.H (e p n)) := by
  set g := reindexHom p succEmbedding (swapCoords p 0 n)
  have back : a₂.toFiltration3 g (i.toFiltration3 (a.toFiltration3 g⁻¹ z)) = i.toFiltration3 z := by
    rw [i.toFiltration_equivariant, ← GroupAction2.act_mul, mul_inv_cancel, GroupAction2.act_one]
  have hGramInvariant : ∀ v ≠ 0, pairing2 (i.toFiltration3 (a.toFiltration3 g⁻¹ z)) (X.F v) = pairing2 (i.toFiltration3 z) (X.F (g.1 v)) :=
    fun v hWitness => by rw [← back, ← X.F_equivariant2 _ _ hWitness, gram_action2]
  have hf := hGramInvariant _ (e_ne_zero2 0)
  rw [reindexHom_e_of_notMem_range succEmbedding _ zero_notMem_range_succEmbedding, hz _ (e_ne_zero2 0) (by simp)] at hf
  have hh : pairing2 (i.toFiltration3 (a.toFiltration3 g⁻¹ z)) (X.h 0) = 0 := by rw [← gram_action2 a₂ g, back, action_reindexSucc_h_zero, h₀]
  have pos := hΦ.1 _ ((isOpposite_f_h X 0).cancels_of_le_either (by rw [hf, hh, add_zero]))
  rw [Finset.sum_eq_zero fun s _ => by
    rw [inner_comm, hGramInvariant _ (projective_vector_ne_zero s)]
    exact hz _ ((LinearEquiv.map_ne_zero_iff _).2 (projective_vector_ne_zero s)) (coord_two_reindexed_swap_eq_zero hn s)] at pos
  rw [← Equiv.swap_apply_left 0 n, ← swapCoords_e, ← Φ.H_equivariant _ _ (e_ne_zero2 0), ← back, gram_action2, inner_comm]
  simpa using pos
theorem gram_shifted_vertex_nonneg : 0 ≤ pairing2 (i.toFiltration3 z) Φ.shiftedVertexProduct := by
  have hb : 0 ≤ pairing2 Φ.b (i.toFiltration3 z) := Φ.swap_action.le_inner_limit_of_eventually ((eventually_gt_atTop 1).mono fun n hn =>
    inner_comm (i.toFiltration3 z) _ ▸ gram_basis_dual_nonneg_of_ne_one Φ hΦ h₀ hz hn.ne')
  have := inner_box_left_of_compatible (i.toFiltration3 z) Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [inner_smul_right2, h₀, mul_zero, inner_comm (i.toFiltration3 z)] at this
  rw [EquivariantFamilyData.shiftedVertexProduct]
  linarith

end AuxiliaryTheory.PrimeCoordinates.PushLemmas
