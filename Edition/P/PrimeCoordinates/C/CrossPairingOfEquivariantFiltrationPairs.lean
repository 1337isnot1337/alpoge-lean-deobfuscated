/- Reading edition
Defines a cross pairing of three equivariant filtration pairs through gram values at the
projective points 0, 1, ∞, proving symmetry, independence from the chosen distinct points,
homogeneity, subadditivity and an order criterion.
-/

module

public import P.PrimeCoordinates.P.ProjectiveStarNormAndExtremalityPart2
import P.PrimeCoordinates.M.MixedVectorFiltrationConstruction
import P.PrimeCoordinates.P.ProjectivePointStepComparison

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace ProjectivePoints

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
namespace EquivariantFiltrationPair
def crossPairing (A B Y : EquivariantFiltrationPair a) : ℝ :=
  -pairing2 (Y.coordinateSetoid (1 : ZMod p)) (A.coordinateSetoid (0 : ZMod p) ⊞₂ B.coordinateSetoid OnePoint.infty)
variable {X Y Z L A B : EquivariantFiltrationPair a}
theorem Compatible3.compat_pairing_nonneg (h : Compatible3 X Y) : 0 ≤ pairing4 X Y := by
  linarith [gram_distinct_coordinates h (ProjectivePoints.zero_ne_one' (p := p)).symm, gram_distinct_coordinates h projective_infty_ne_one.symm,
    inner_add_nonpos_of_box_eq_zero (Y.opposite_projective_midpoints ProjectivePoints.projective_zero_ne_infty) (X.coordinateSetoid ((1 : ZMod p) : OnePoint (ZMod p)))]

theorem Le.pairing_mono (h : Le X Y) (hX : Compatible3 X Z) (hY : Compatible3 Y Z) : pairing4 X Z ≤ pairing4 Y Z := by
  obtain ⟨W, hW⟩ := h
  linarith [hW.pairing4 hX (hW.compatible_right_of_sum hX hY), (hW.compatible_right_of_sum hX hY).compat_pairing_nonneg]

theorem crossPairing_any_points (A B Y : EquivariantFiltrationPair a) {s t u} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    crossPairing A B Y = -pairing2 (Y.coordinateSetoid u) (A.coordinateSetoid s ⊞₂ B.coordinateSetoid t) := by
  obtain ⟨g, hg⟩ := exists_gl_map_projective_triple (a := a) ProjectivePoints.projective_zero_ne_infty
    ProjectivePoints.zero_ne_one' projective_infty_ne_one h₁ h₂ h₃
  rw [crossPairing, ← ProjectivePoints.gram_to_filtration_action g, ProjectivePoints.transfer_add_of_inner_eq, (hg Y).2.2, (hg A).1, (hg B).2.1]

theorem crossPairing_comm (A B Y : EquivariantFiltrationPair a) : crossPairing A B Y = crossPairing B A Y := by
  rw [crossPairing_any_points B A Y ProjectivePoints.projective_zero_ne_infty.symm projective_infty_ne_one ProjectivePoints.zero_ne_one', box_comm]
  rfl

theorem crossPairing_sumCertificate {A' B' C : EquivariantFiltrationPair a} (hA : IsCompatibleSum A C A') (hB : IsCompatibleSum B C B')
    (hAB : Compatible3 A B) (Y) : crossPairing A' B' Y = crossPairing A B Y := by
  simp only [crossPairing]
  rw [hA.coordinateSetoid, hB.coordinateSetoid, Orthogonal2.box_box_cancel_opposite (C.opposite_projective_midpoints projective_zero_ne_infty) (orthogonal_of_distinct_coordinates hA.1 projective_zero_ne_infty)
    (orthogonal_projective_pair_right hB.1 projective_zero_ne_infty)]

theorem crossPairing_smul (s t : ℝ≥0) (A B Y : EquivariantFiltrationPair a) : crossPairing (s • A) (s • B) (t • Y) = s * t * crossPairing A B Y := by
  simp only [crossPairing, smul_projective_coordinate, ← smul_box, inner_smul_smul]
  ring

theorem crossPairing_of_sum (h : IsCompatibleSum B Z A) (hDataZ : Compatible3 Z Y) : crossPairing A B Y = pairing4 Z Y / 2 := by
  rw [crossPairing, h.coordinateSetoid, box_comm (B.coordinateSetoid _), Orthogonal2.field_point_ext_of_base_change (B.opposite_projective_midpoints projective_zero_ne_infty)
    (orthogonal_of_distinct_coordinates h.1.symm projective_zero_ne_infty), inner_comm, gram_distinct_coordinates hDataZ ProjectivePoints.zero_ne_one']
  ring

theorem crossPairing_subadd_left {A₁ A₂ B₁ B₂} (hA : IsCompatibleSum A₁ A₂ A) (hB : IsCompatibleSum B₁ B₂ B)
    (h₁₁ : Compatible3 A₁ B₁) (h₁₂ : Compatible3 A₁ B₂) (h₂₁ : Compatible3 A₂ B₁) (h₂₂ : Compatible3 A₂ B₂) (Y) :
    crossPairing A B Y ≤ crossPairing A₁ B₁ Y + crossPairing A₂ B₂ Y := by
  simp only [crossPairing]
  rw [hA.coordinateSetoid, hB.coordinateSetoid, Orthogonal2.box_box_comm2 (A₂.opposite_projective_midpoints projective_zero_ne_infty) (B₂.opposite_projective_midpoints projective_zero_ne_infty.symm)
    (orthogonal_of_distinct_coordinates hA.1 projective_zero_ne_infty) (orthogonal_projective_pair_right h₂₁.symm projective_zero_ne_infty) (orthogonal_projective_pair_right h₁₂ projective_zero_ne_infty.symm)
    (orthogonal_of_distinct_coordinates hB.1 projective_zero_ne_infty.symm) (orthogonal_projective_pair_right h₂₂ projective_zero_ne_infty.symm)]
  exact (neg_le_neg (inner_box_left_of_compatible _ _ _)).trans_eq (neg_add _ _)

theorem crossPairing_subadd_right {Y₁ Y₂} (h : IsCompatibleSum Y₁ Y₂ Y) (A B) : crossPairing A B Y ≤ crossPairing A B Y₁ + crossPairing A B Y₂ := by
  simp only [crossPairing, h.coordinateSetoid, inner_comm _ (A.coordinateSetoid _ ⊞₂ _)]
  exact (neg_le_neg (inner_box_left_of_compatible _ _ _)).trans_eq (neg_add _ _)

theorem le_of_crossPairing_bound (h : Compatible3 X Z) (hN : crossPairing Z X X ≤ (pairing4 Z X - pairing4 X X) / 2) : Le X Z := by
  refine MixedBoxConstant.le (fun s t u hst hTU => ?_) h.symm
  by_cases htu : t = u
  · rw [htu]
  exact mixed_box_eq_of_neg_gram_le h.symm hst hTU (crossPairing_any_points Z X X hst hTU htu ▸ hN)

variable [IsAlgClosed K] (hM : M.mass2 = 1)
include hM
theorem IsExtremalWitness.le {P : EquivariantFiltrationPair a} (h : IsExtremalWitness X P) : Le X P ∧ Le P ((p : ℝ≥0) • X) := by
  have hp : (p : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hP : (p : ℝ≥0) • (p : ℝ≥0)⁻¹ • P = P := by rw [smul_smul2, mul_inv_cancel₀ hp, one_smul3]
  have hc : Compatible3 ((p : ℝ≥0)⁻¹ • P) X := by simpa [one_smul3] using h.compat.symm.smul _ 1
  refine ⟨le_of_crossPairing_bound h.compat (neg_gram_box_le_of_extremal hM h projective_zero_ne_infty _), ?_⟩
  simpa only [hP] using
    (le_of_crossPairing_bound hc (neg_gram_box_le_of_scaled_extremal hM (hP.symm ▸ h) hc projective_zero_ne_infty _)).smul (p : ℝ≥0)

end EquivariantFiltrationPair

end AuxiliaryTheory.PrimeCoordinates
