/- Reading edition
Defines crossPairing A B Y at distinct projective points, with A-B symmetry, scaling,
cancellation and subadditivity. Deduces Le X Z from a crossPairing bound, giving Le X
P and Le P (p • X) for extremal P over algebraically closed K with M.mass2 = 1.
-/

module

public import P.PrimeCoordinates.P.ProjectiveStarNormAndExtremality
import P.PrimeCoordinates.F.FiltrationOrderFromMixedBoxConstancy
import P.PrimeCoordinates.E.ExtremalProjectiveGramBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace ProjectiveComparison

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
namespace EquivariantFiltrationPair
def crossPairing (A B Y : EquivariantFiltrationPair a) : ℝ :=
  -pairing2 (Y.projectiveHalfBoxSum (1 : ZMod p)) (A.projectiveHalfBoxSum (0 : ZMod p) ⊞₂ B.projectiveHalfBoxSum OnePoint.infty)
variable {X Y Z L A B : EquivariantFiltrationPair a}
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
theorem Compatible3.compat_pairing_nonneg (h : Compatible3 X Y) : 0 ≤ pairing4 X Y := by
  have := (Y.opposite_projective_midpoints projective_zero_ne_infty).inner_add_inner_nonpos (X.projectiveHalfBoxSum (1 : ZMod p))
  rw [gram_distinct_coordinates h zero_ne_one'.symm, gram_distinct_coordinates h projective_infty_ne_one.symm] at this
  linarith
theorem Le.pairing_mono (h : Le X Y) (hX : Compatible3 X Z) (hY : Compatible3 Y Z) : pairing4 X Z ≤ pairing4 Y Z := by
  obtain ⟨W, hW⟩ := h
  have hWZ := hW.compatible_right_of_sum hX hY
  rw [hW.pairing4 hX hWZ]
  exact le_add_of_nonneg_right hWZ.compat_pairing_nonneg
theorem crossPairing_any_points (A B Y : EquivariantFiltrationPair a) {s t u} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    crossPairing A B Y = -pairing2 (Y.projectiveHalfBoxSum u) (A.projectiveHalfBoxSum s ⊞₂ B.projectiveHalfBoxSum t) := by
  obtain ⟨g, hg⟩ := exists_gl_map_projective_triple (a := a) projective_zero_ne_infty zero_ne_one' projective_infty_ne_one h₁ h₂ h₃
  rw [crossPairing, ← gram_to_filtration_action (a := a) g, toFiltration3_box, (hg A).1, (hg B).2.1, (hg Y).2.2]
theorem crossPairing_comm (A B Y : EquivariantFiltrationPair a) : crossPairing A B Y = crossPairing B A Y := by
  rw [crossPairing_any_points B A Y projective_zero_ne_infty.symm projective_infty_ne_one zero_ne_one', box_comm, crossPairing]
theorem crossPairing_cancel_common_summand {A' B' C : EquivariantFiltrationPair a} (hA : IsCompatibleDecomposition A C A') (hB : IsCompatibleDecomposition B C B') (hAB : Compatible3 A B) (Y) :
    crossPairing A' B' Y = crossPairing A B Y := by
  rw [crossPairing, hA.projectiveHalfBoxSum, hB.projectiveHalfBoxSum, PairingSumZero.box_box_cancel_opposite (C.opposite_projective_midpoints projective_zero_ne_infty) (orthogonal_of_distinct_coordinates hA.1 projective_zero_ne_infty)
    (orthogonal_projective_pair_right hB.1 projective_zero_ne_infty), crossPairing]
theorem crossPairing_smul (s t : ℝ≥0) (A B Y : EquivariantFiltrationPair a) : crossPairing (s • A) (s • B) (t • Y) = s * t * crossPairing A B Y := by
  rw [crossPairing, crossPairing, smul_projective_coordinate, smul_projective_coordinate, smul_projective_coordinate, ← smul_box, inner_smul_smul]
  ring
theorem crossPairing_of_sum (h : IsCompatibleDecomposition B Z A) (hZY : Compatible3 Z Y) : crossPairing A B Y = pairing4 Z Y / 2 := by
  rw [crossPairing, h.symm.projectiveHalfBoxSum, PairingSumZero.box_add_cancel_of_orthogonal (B.opposite_projective_midpoints projective_zero_ne_infty) (orthogonal_of_distinct_coordinates h.1.symm projective_zero_ne_infty), inner_comm,
    gram_distinct_coordinates hZY zero_ne_one']
  ring
theorem crossPairing_subadd_left {A₁ A₂ B₁ B₂} (hA : IsCompatibleDecomposition A₁ A₂ A) (hB : IsCompatibleDecomposition B₁ B₂ B) (h₁₁ : Compatible3 A₁ B₁)
    (h₁₂ : Compatible3 A₁ B₂) (h₂₁ : Compatible3 A₂ B₁) (h₂₂ : Compatible3 A₂ B₂) (Y) :
    crossPairing A B Y ≤ crossPairing A₁ B₁ Y + crossPairing A₂ B₂ Y := by
  have ne := projective_zero_ne_infty (p := p)
  rw [crossPairing, crossPairing, crossPairing, hA.projectiveHalfBoxSum, hB.projectiveHalfBoxSum, PairingSumZero.box_box_comm2 (A₂.opposite_projective_midpoints ne) (B₂.opposite_projective_midpoints ne.symm) (orthogonal_of_distinct_coordinates hA.1 ne)
    (orthogonal_projective_pair_right h₂₁.symm ne) (orthogonal_projective_pair_right h₁₂ ne.symm) (orthogonal_of_distinct_coordinates hB.1 ne.symm) (orthogonal_projective_pair_right h₂₂ ne.symm)]
  linarith [inner_add_le_inner_box (Y.projectiveHalfBoxSum (1 : ZMod p)) (A₁.projectiveHalfBoxSum (0 : ZMod p) ⊞₂ B₁.projectiveHalfBoxSum OnePoint.infty)
    (A₂.projectiveHalfBoxSum (0 : ZMod p) ⊞₂ B₂.projectiveHalfBoxSum OnePoint.infty)]
theorem crossPairing_subadd_right {Y₁ Y₂} (h : IsCompatibleDecomposition Y₁ Y₂ Y) (A B) : crossPairing A B Y ≤ crossPairing A B Y₁ + crossPairing A B Y₂ := by
  rw [crossPairing, crossPairing, crossPairing, h.projectiveHalfBoxSum, inner_comm, inner_comm (Y₁.projectiveHalfBoxSum _), inner_comm (Y₂.projectiveHalfBoxSum _)]
  linarith [inner_add_le_inner_box (A.projectiveHalfBoxSum (0 : ZMod p) ⊞₂ B.projectiveHalfBoxSum OnePoint.infty) (Y₁.projectiveHalfBoxSum (1 : ZMod p)) (Y₂.projectiveHalfBoxSum (1 : ZMod p))]
theorem le_of_crossPairing_bound (h : Compatible3 X Z) (hN : crossPairing Z X X ≤ (pairing4 Z X - pairing4 X X) / 2) : Le X Z := by
  refine MixedBoxConstant.le (fun s t u hst hsu => ?_) h.symm
  rcases eq_or_ne t u with rfl | htu
  · rfl
  · exact mixed_box_eq_of_neg_gram_le h.symm hst hsu (crossPairing_any_points Z X X hst hsu htu ▸ hN)
variable [IsAlgClosed K] (hM : M.mass2 = 1)
include hM
theorem IsExtremalWitness.le {P : EquivariantFiltrationPair a} (h : IsExtremalWitness X P) : Le X P ∧ Le P ((p : ℝ≥0) • X) := by
  refine ⟨le_of_crossPairing_bound h.compat (neg_gram_box_le_of_extremal hM h projective_zero_ne_infty _), ?_⟩
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ≥0) • (p : ℝ≥0)⁻¹ • P = P := by rw [EquivariantFiltrationPair.smul_smul2, mul_inv_cancel₀ hp, EquivariantFiltrationPair.one_smul3]
  have hc : Compatible3 ((p : ℝ≥0)⁻¹ • P) X := by simpa only [EquivariantFiltrationPair.one_smul3] using h.compat.symm.smul (p : ℝ≥0)⁻¹ 1
  simpa only [e] using (le_of_crossPairing_bound hc (neg_gram_box_le_of_scaled_extremal hM (e.symm ▸ h) hc projective_zero_ne_infty _)).smul p
end EquivariantFiltrationPair

end AuxiliaryTheory.PrimeCoordinates
