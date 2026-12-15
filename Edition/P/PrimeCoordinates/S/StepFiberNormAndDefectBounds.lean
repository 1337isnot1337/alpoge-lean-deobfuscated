/- Reading edition
Establishes basic cancellation consequences of compatibility, monotonicity of slot
conditions in the tolerance, norm bounds for step fiber components, and nonpositivity of
defects for star-cancelling opposite pairs.
-/

module

public import P.PrimeCoordinates.S.StepFiberGramIdentities
public import P.PrimeCoordinates.S.StepFiberPencilExistence
import P.PrimeCoordinates.P.ProjectiveLineCoordinateSymmetries
import P.PrimeCoordinates.P.PrimeFieldInterpolationProjectiveStar
import P.PrimeCoordinates.F.FinitaryActionTransitivityAndReindexing

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DefectReduction
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair Analytic4 WeightedCopies

section Basics
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X G : EquivariantFiltrationPair a}
theorem first_two_slots_structure (X : EquivariantFiltrationPair a) : CompatibleOppositePairs2 (X.f 0) (X.h 0) (X.f 1) (X.h 1) :=
  ⟨X.of_equiv2, WeightedCopies.isOpposite_f_h X 1, Analytic4.compatible_zero_f X 1, Analytic4.compatible_zero_h X 1⟩
theorem cancels_zero_of_compatible (h : Compatible3 G X) (i : ℕ) : X.cancelsAt 0 (G.f i) ∧ X.cancelsAt 0 (G.h i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨h.1, h.2.1⟩
  exact ⟨h.cancelsOnSteps_F (admissible_coordForm 0) (by simp) (e_ne_zero2 i) (.inl (by simp; omega)),
    h.cancelsOnSteps_H (admissible_coordForm 0) (by simp) (admissible_coordForm i) (.inl (by simp; omega))⟩
theorem cancels_zero_V_pair_of_compatible (h : Compatible3 G X) : X.cancelsAt 0 G.V ∧ X.cancelsAt 0 G.V' :=
  ⟨X.of_equiv2.compatible_box (cancels_zero_of_compatible h 0).1 (cancels_zero_of_compatible h 1).1,
    X.of_equiv2.compatible_box (cancels_zero_of_compatible h 0).2 (cancels_zero_of_compatible h 1).2⟩
theorem defect_one_le_zero_add_V (G : EquivariantFiltrationPair a) (y : M.F) :
    sectionMassDefect (G.f 1) (G.h 1) y ≤ sectionMassDefect (G.f 0) (G.h 0) y + sectionMassDefect G.V G.V' y := by
  rw [sectionMassDefect, sectionMassDefect, sectionMassDefect, Analytic4.f_one_eq_h_zero_box_vector_sum, Analytic4.h_one_eq_f_zero_box_dual_sum]
  linarith [inner_box_left_of_compatible y (G.h 0) G.V, inner_box_left_of_compatible y (G.f 0) G.V']
theorem affine_compatible_map_V {d : EquivariantDimensionMap a b} {X' : EquivariantFiltrationPair b} (h : d.AffineCompatible X X') :
    d.toFiltration3 X.V = X'.V ∧ d.toFiltration3 X.V' = X'.V' := by
  have hf i : d.toDimensionPreservingMap.toFiltration3 (X.f i) = X'.f i := (h.F (e_ne_zero2 i)).symm
  have hh i : d.toDimensionPreservingMap.toFiltration3 (X.h i) = X'.h i := (h.H (admissible_coordForm i)).symm
  refine ⟨(toFiltration_box_of_gram_le _ ?_).trans ?_, (toFiltration_box_of_gram_le _ ?_).trans ?_⟩ <;>
    simp only [hf, hh, X.gram_F_F_eq_zero, X'.gram_F_F_eq_zero, X.gram_H_H_eq_zero, X'.gram_H_H_eq_zero, le_refl] <;> rfl

end Basics

theorem cancels_on_steps_genericFiber (X : EquivariantFiltrationPair a) (t : OnePoint K) :
    Filtration2.CancelsOnSteps X.V X.V' ((primeFieldInterp X.coordinateSetoid).eval2 t) := by
  rw [generic_fiber_projective_sum]
  exact support_fiber_cancels_on_steps p (primeFieldProjectivePoints p K) (extendProjectiveFamily p X.coordinateSetoid) t X.opposite_V
    (forall_mem_prime_projective_image (P := fun v => Filtration2.CancelsOnSteps X.V X.V' (extendProjectiveFamily p X.coordinateSetoid v)) fun s => by
      rw [extend_apply_projective_embedding]; exact (X.compatible_refl.cancels_plane_projective_values s).1)

variable {X G : EquivariantFiltrationPair a} {ε : ℝ} {Φ : EquivariantFamilyData X ε}
theorem slot_mono {η η' : ℝ} {Z : M.F} (h : Φ.SlotIndex η Z) (le : η ≤ η') : Φ.SlotIndex η' Z := fun arg =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (normOf_nonneg Z)) _).trans (h arg)
theorem step_bound_mono {η η' : ℝ} (h : Φ.BoundedTensorSublattice η) (le : η ≤ η') : Φ.BoundedTensorSublattice η' :=
  fun N φ hφ n n' hn hk =>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right le (normOf_nonneg n)) _).trans (h N φ hφ n n' hn hk)
theorem norm_H0_le_star_add (Φ : EquivariantFamilyData X ε) : norm2 Φ.H₀ ≤ norm2 X.vectorStarAtInfinity + ε := by
  linarith [(abs_le.1 Φ.norm).2]
theorem norm_b_le_norm_H0 (Φ : EquivariantFamilyData X ε) : norm2 Φ.b ≤ norm2 Φ.H₀ := Φ.swap_action.norm_limit_le2
theorem norm_shifted_le (Φ : EquivariantFamilyData X ε) : norm2 Φ.shiftedVertexProduct ≤ norm2 X.vectorStarAtInfinity + ε + (p + 1) / 2 * norm2 (X.f 0) := by
  have hNormTriangle : norm2 Φ.shiftedVertexProduct ≤ norm2 Φ.b + norm2 ((((p : ℝ≥0) + 1) / 2) • X.h 0) := by
    simpa [norm2, EquivariantFamilyData.shiftedVertexProduct] using dist_box_eq_of_compatible Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0) 0 0
  rw [normOf_smul, X.of_equiv2.norm_eq2] at hNormTriangle
  push_cast at hNormTriangle
  linarith [norm_b_le_norm_H0 Φ, norm_H0_le_star_add Φ]

section Pos
variable (hΦ : ∀ Z, Φ.SlotIndex 0 Z)
include hΦ
theorem defect_nonpos_of_opposite_star {n n' : M.F} (hn : Filtration2.IsOpposite n n') (h : X.cancelsAt 0 n ∧ X.cancelsAt 0 n')
    (star : ∀ s, Filtration2.CancelsOnSteps n n' (X.F (projectiveVector s))) : sectionMassDefect n n' Φ.H₀ ≤ 0 := by
  have h₀ : ∑ s, (pairing2 (X.F (projectiveVector s)) n + pairing2 (X.F (projectiveVector s)) n') = 0 :=
    Finset.sum_eq_zero fun s _ => (hn.compatible_iff_inner_add_eq_zero _).1 (star s)
  rw [Finset.sum_add_distrib] at h₀
  rw [sectionMassDefect]
  linarith [hΦ n h.1, hΦ n' h.2]
theorem vectorJet_defect_two_nonpos (hc : Compatible3 X G) : sectionMassDefect (G.f 2) (G.h 2) Φ.H₀ ≤ 0 :=
  defect_nonpos_of_opposite_star hΦ (WeightedCopies.isOpposite_f_h G 2) (cancels_zero_of_compatible hc.symm 2) fun s =>
    hc.cancelsOnSteps_F (admissible_coordForm 2) (by simp) (projective_vector_ne_zero s) (.inl (by cases s <;> simp [projectiveVector]))
theorem defect_V_nonpos_of_compatible (hc : Compatible3 X G) : sectionMassDefect G.V G.V' Φ.H₀ ≤ 0 :=
  defect_nonpos_of_opposite_star hΦ G.opposite_V (cancels_zero_V_pair_of_compatible hc.symm) fun s => (hc.cancels_plane_projective_values s).2.1

end Pos

theorem cancels_zero_swapped_shifted {Ψ : EquivariantFamilyData X.dualValuation ε} (hΨ : ∀ Z, Ψ.SlotIndex 0 Z) (hc : Compatible3 X G) :
    G.cancelsAt 0 (a.toFiltration3 (swapCoords p 0 1) Ψ.shiftedVertexProduct) := by
  have k := (Ψ.levels_succ_of_defect_nonpos hc.dualValuation (vectorJet_defect_two_nonpos hΨ hc.dualValuation) 0).2
  simp only [EquivariantFiltrationPair.cancelsAt, zero_add, dual_f, dual_h] at k
  have k' := WeightedCopies.cancelsOnSteps_action a (swapCoords p 0 1) k
  rw [Analytic4.swap_action_h, Analytic4.swap_action_f, Equiv.swap_apply_right] at k'
  exact k'.symm

end AuxiliaryTheory.PrimeCoordinates.DefectReduction
