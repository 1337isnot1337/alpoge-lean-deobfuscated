/- Reading edition
Shows that compatibility of equivariant filtration pairs is stable under nonzero scaling
and sum certificates. It also computes cross pairings of comparable or scaled pairs and
transfers order relations through sums.
-/

module

public import P.PrimeCoordinates.P.ProjectiveLineCoordinatePairings

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.AbcCriteria
open MetricCone CompleteCATZeroSpace LocalModels EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {A B C A' B' G L Y : EquivariantFiltrationPair a}

theorem compatible_smul_left (h : Compatible3 A B) (s : ℝ≥0) : Compatible3 (s • A) B := by
  simpa only [EquivariantFiltrationPair.one_smul3] using h.smul s 1

theorem compatible_smul_right (h : Compatible3 A B) (s : ℝ≥0) : Compatible3 A (s • B) := by
  simpa only [EquivariantFiltrationPair.one_smul3] using h.smul 1 s

theorem inv_smul_smul2 {s : ℝ≥0} (hs : s ≠ 0) (A : EquivariantFiltrationPair a) : s⁻¹ • s • A = A := by
  rw [EquivariantFiltrationPair.smul_smul2, inv_mul_cancel₀ hs, EquivariantFiltrationPair.one_smul3]

theorem smul_inv_smul2 {s : ℝ≥0} (hs : s ≠ 0) (A : EquivariantFiltrationPair a) : s • s⁻¹ • A = A := by
  rw [EquivariantFiltrationPair.smul_smul2, mul_inv_cancel₀ hs, EquivariantFiltrationPair.one_smul3]

theorem compatible_of_smul_left {s : ℝ≥0} (hs : s ≠ 0) (h : Compatible3 (s • A) B) : Compatible3 A B := by
  simpa only [AbcCriteria.inv_smul_smul2 hs] using compatible_smul_left h s⁻¹

theorem sum_compatible_left (h : IsCompatibleSum A B C) : Compatible3 C A := (Le.realizations_compatible ⟨B, h⟩).symm

theorem sum_compatible_right (h : IsCompatibleSum A B C) : Compatible3 C B := (Le.realizations_compatible ⟨A, h.symm⟩).symm

theorem left_le_sum (h : IsCompatibleSum A B C) : Le A C := ⟨B, h⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]

theorem compatible_of_le_smul {c : ℝ≥0} (h : Le G (c • L)) : Compatible3 G L := by
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨D, hD⟩ := h
    have hCompatDG : Compatible3 D G := hD.1.symm
    have hsum := hD.pairing4 G.compatible_refl hCompatDG
    rw [pairing_smul_left, NNReal.coe_zero, zero_mul, pairing_self] at hsum
    have hf : norm2 (G.f 0) = 0 := (pow_eq_zero_iff two_ne_zero).1
      (by linarith [sq_nonneg (norm2 (G.f 0)), hCompatDG.compat_pairing_nonneg])
    have hh : norm2 (G.h 0) = 0 := (G.norm_H_eq (admissible_coordForm 0)).trans hf
    exact (compatible_smul_left L.compatible_refl 0).congr
      ⟨by simp [MetricCone.normOf_eq_zero.1 hf], by simp [MetricCone.normOf_eq_zero.1 hh]⟩ ⟨rfl, rfl⟩
  · simpa only [AbcCriteria.inv_smul_smul2 hc] using compatible_smul_right h.realizations_compatible c⁻¹

theorem cross_pairing_eq_of_le (h : Le A B) (hA : Compatible3 A Y) (hB : Compatible3 B Y) :
    crossPairing B A Y = (pairing4 B Y - pairing4 A Y) / 2 := by
  obtain ⟨D, hD⟩ := h
  have hCompatRight := hD.compatible_right_of_sum hA hB
  rw [crossPairing_of_sum hD hCompatRight, hD.pairing4 hA hCompatRight]
  ring

theorem cross_pairing_same_ray (h : Compatible3 L Y) (s t : ℝ≥0) :
    crossPairing (s • L) (t • L) Y = |(s : ℝ) - t| * pairing4 L Y / 2 := by
  wlog htSpec : t ≤ s generalizing s t
  · rw [crossPairing_comm, this t s (le_of_not_ge htSpec), abs_sub_comm]
  have hsum := is_sum_smul_add L t (s - t)
  rw [add_tsub_cancel_of_le htSpec] at hsum
  rw [crossPairing_of_sum hsum (compatible_smul_left h _), pairing_smul_left, NNReal.coe_sub htSpec,
    abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 htSpec))]

theorem cross_pairing_smul_both (s : ℝ≥0) (A B Y : EquivariantFiltrationPair a) : crossPairing (s • A) (s • B) Y = s * crossPairing A B Y := by
  simpa [EquivariantFiltrationPair.one_smul3] using crossPairing_smul s 1 A B Y

theorem cross_pairing_smul_right (t : ℝ≥0) (A B Y : EquivariantFiltrationPair a) : crossPairing A B (t • Y) = t * crossPairing A B Y := by
  simpa [EquivariantFiltrationPair.one_smul3] using crossPairing_smul 1 t A B Y

theorem cross_pairing_triangle (hAB : Compatible3 A B) (hBC : Compatible3 B C) (hAC : Compatible3 A C) (Y : EquivariantFiltrationPair a) :
    crossPairing A C Y ≤ crossPairing A B Y + crossPairing B C Y :=
  (crossPairing_sumCertificate (is_sum_box hAB) (is_sum_box hBC).symm hAC Y).symm.trans_le
    (crossPairing_subadd_left (is_sum_box hAB) (is_sum_box hBC) hAB hAC B.compatible_refl hBC Y)

theorem add_le_two_pow (hA : IsCompatibleSum A C A') (hB : IsCompatibleSum B C B') (h : Le A B) : Le A' B' := by
  have hCompatAPrime : Compatible3 A A' := (sum_compatible_left hA).symm; have hCompatRightPrime := (sum_compatible_right hA).symm
  have hCompatBAPrime : Compatible3 B A' := (hA.realizations_compatible h.realizations_compatible hB.1.symm).symm
  refine le_of_crossPairing_bound (hB.realizations_compatible hCompatBAPrime hCompatRightPrime).symm ?_
  rw [crossPairing_sumCertificate hB hA h.realizations_compatible.symm, cross_pairing_eq_of_le h hCompatAPrime hCompatBAPrime, hB.pairing4 hCompatBAPrime hCompatRightPrime, hA.pairing4 hCompatAPrime hCompatRightPrime]
  linarith

theorem le_of_add_le_add_right2 (hA : IsCompatibleSum A C A') (hB : IsCompatibleSum B C B') (hAB : Compatible3 A B) (h : Le A' B') :
    Le A B := by
  have hCA : Compatible3 C A := hA.1.symm
  refine le_of_crossPairing_bound hAB ?_
  rw [← crossPairing_sumCertificate hB hA hAB.symm, cross_pairing_eq_of_le h (sum_compatible_left hA) (hB.realizations_compatible hAB.symm hCA),
    hB.pairing4 hAB.symm hCA, hA.pairing4 A.compatible_refl hCA]
  linarith

theorem le_of_cross_pairing_bound_at_upper (hLeAL : Le A L) (hAB : Compatible3 A B) (hB : Compatible3 B L)
    (h : crossPairing B A L ≤ (pairing4 B L - pairing4 A L) / 2) : Le A B := by
  obtain ⟨D, hD⟩ := hLeAL
  have hDL : Compatible3 D L := (sum_compatible_right hD).symm
  have hB' := is_sum_box (hD.compatible_right_of_sum hAB hB.symm).symm
  refine le_of_add_le_add_right2 hD hB' hAB (le_of_crossPairing_bound (hB'.realizations_compatible hB hDL).symm ?_)
  rw [crossPairing_sumCertificate hB' hD hAB.symm, hB'.pairing4 hB hDL, hD.pairing4 (sum_compatible_left hD).symm hDL]
  linarith

end AuxiliaryTheory.PrimeCoordinates.AbcCriteria
