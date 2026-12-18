/- Reading edition
Defines PrescribedPairingFiltration, constructs it for extremal L, and for
IsCompatibleDecomposition G B L builds the G case via a point-independent constant lift.
-/

module

public import P.PrimeCoordinates.P.PrimeProjectivePairingAndVariation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.AbcCriteria
open MetricCone CompleteCATZeroSpace LocalModels EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {G B L Z : EquivariantFiltrationPair a} {w η : FrobeniusProjectiveFiltration p M}

structure PrescribedPairingFiltration (L G : EquivariantFiltrationPair a) (η : FrobeniusProjectiveFiltration p M) : Prop where
  fin : η.HasFiniteDegree2
  norm_sq_eq_half_pairing : norm2 η ^ 2 = pairing4 G G / 2
  full : ∀ s, ProjectiveFiltration.localPairing (embed2 p s) (G.projectiveHalfBoxSum s) η = pairing4 G G / 2
  con : ∀ s, ProjectiveFiltration.localPairing (embed2 p s) (L.projectiveHalfBoxSum s) η = pairing4 L G / 2
  dg : η.degree4 = pairing4 L G

namespace PrescribedPairingFiltration

theorem frame_of_pairwise_distinct (h : PrescribedPairingFiltration L G η) {s t u} (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    Frame η (embed2 p s) (embed2 p t) (embed2 p u) (L.projectiveHalfBoxSum s) (L.projectiveHalfBoxSum t) (G.projectiveHalfBoxSum u) where
  a_ne_b := (embed2 p).injective.ne hst
  ac := (embed2 p).injective.ne hsu
  b_ne_c := (embed2 p).injective.ne htu
  opposite_ab := L.opposite_projective_midpoints hst
  fin := h.fin
  dg := by rw [h.con, h.con, h.dg, add_halves]
  full := by rw [norm_coordinate_sq_eq_half, h.norm_sq_eq_half_pairing, h.full, two_mul]

theorem eval2 (h : PrescribedPairingFiltration L G η) (s) : η.eval2 (embed2 p s) = G.projectiveHalfBoxSum s :=
  generic_fiber_eq_of_full_pairing (by rw [norm_coordinate_sq_eq_half, h.norm_sq_eq_half_pairing, h.full, two_mul])

theorem local_pairing_eq (h : PrescribedPairingFiltration L G η) (hDataZ : Compatible3 Z L) (s) :
    ProjectiveFiltration.localPairing (embed2 p s) (Z.projectiveHalfBoxSum s) η = pairing4 L G / 2 - crossPairing Z L G := by
  obtain ⟨t, u, hst, hsu, htu⟩ := exists_two_distinct_other_points s
  rw [(h.frame_of_pairwise_distinct hst hsu htu).local_pairing_eq (orthogonal_of_distinct_coordinates hDataZ hst), h.con, crossPairing_any_points Z L G hst hsu htu]
  ring

theorem indexWeight_eq_sum_sub_degree (h : PrescribedPairingFiltration L G η) (hDataZ : Compatible3 Z L) :
    indexWeight Z η = (p - 1) * pairing4 L G / 2 - (p + 1) * crossPairing Z L G := by
  simp only [AbcCriteria.indexWeight_eq_sum_sub_degree, h.local_pairing_eq hDataZ, sum_projective_points, h.dg]
  ring
end PrescribedPairingFiltration

theorem eq_of_pair_bounds_and_sum {x : OnePoint (ZMod p) → ℝ} {n D : ℝ} (hx : ∀ s, x s ≤ n) (hD : ∀ s t, s ≠ t → x s + x t ≤ D)
    (h : (p - 1) * n ≤ ∑ s, x s - D) : (∀ s, x s = n) ∧ D = 2 * n := by
  classical
  have h₁ : ∀ s, x s = n := fun s => by
    obtain ⟨t, u, hst, hsu, htu⟩ := exists_two_distinct_other_points s
    have h₂ : ∑ v ∈ {s, t, u}, (n - x v) ≤ ∑ v, (n - x v) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hst, hsu]), Finset.sum_pair htu, Finset.sum_sub_distrib, sum_projective_points] at h₂
    linarith [hD t u htu, hx s]
  obtain ⟨t, u, hst, -, -⟩ := exists_two_distinct_other_points (OnePoint.infty : OnePoint (ZMod p))
  have h₃ := hD _ _ hst
  simp only [h₁, sum_projective_points] at h h₃
  exact ⟨h₁, by linarith⟩

theorem exists_self_pairing_filtration (hL : L.IsExtremal) : ∃ w : FrobeniusProjectiveFiltration p M, PrescribedPairingFiltration L L w ∧ ((p : ℝ≥0) - 1) • w = projectiveLimitModel L := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hm : ((p : ℝ≥0) - 1) ≠ 0 := (tsub_pos_of_lt hp).ne'
  have hm' : (((p : ℝ≥0) - 1 : ℝ≥0) : ℝ) = p - 1 := by rw [NNReal.coe_sub hp.le]; simp
  have hp' : (p : ℝ) - 1 ≠ 0 := by rw [← hm']; exact_mod_cast hm
  set w : FrobeniusProjectiveFiltration p M := ((p : ℝ≥0) - 1)⁻¹ • projectiveLimitModel L with hw
  have hS : L.S = (p - 1) * norm2 (L.projectiveHalfBoxSum OnePoint.infty) := hL
  have hfin : w.HasFiniteDegree2 := (model_satisfies_limit_condition L).fin.smul _
  have hSquareEqHalfPairing : norm2 w ^ 2 = pairing4 L L / 2 := by
    rw [hw, normOf_smul, norm_projectiveLimitModel, hS, NNReal.coe_inv, hm', inv_mul_cancel_left₀ hp', norm_coordinate_sq_eq_half]
  have hIndexWeightEq : indexWeight L w = (p - 1) * (pairing4 L L / 2) := by
    have h₁ : indexWeight L w = (((p : ℝ≥0) - 1)⁻¹ : ℝ≥0) * indexWeight L (projectiveLimitModel L) := ProjectiveFiltration.filtrationScore_smul _ _ _ _
    rw [h₁, index_weight_model_eq_sq, hS, mul_pow, norm_coordinate_sq_eq_half, NNReal.coe_inv, hm']
    field_simp
  rw [indexWeight_eq_sum_sub_degree] at hIndexWeightEq
  obtain ⟨h₁, h₂⟩ := eq_of_pair_bounds_and_sum (x := fun s => ProjectiveFiltration.localPairing (embed2 p s) (L.projectiveHalfBoxSum s) w) (n := pairing4 L L / 2) (D := w.degree4)
    (fun s => by
      have := two_mul_local_pairing_le_norm_sq_add (embed2 p s) (L.projectiveHalfBoxSum s) w
      rw [norm_coordinate_sq_eq_half, hSquareEqHalfPairing] at this
      linarith)
    (fun s t hst => opposite_local_pairings_le_degree ((embed2 p).injective.ne hst) (L.opposite_projective_midpoints hst) hfin) hIndexWeightEq.ge
  exact ⟨w, ⟨hfin, hSquareEqHalfPairing, h₁, h₁, by linarith⟩, by rw [hw, ← mul_smul, mul_inv_cancel₀ hm, _root_.one_smul]⟩

section
variable (hw : PrescribedPairingFiltration L L w) (h : IsCompatibleDecomposition G B L)
include h

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem pairing_decomposition : pairing4 L G = pairing4 G G + pairing4 B G ∧ pairing4 L B = pairing4 B G + pairing4 B B ∧ pairing4 L L = pairing4 L G + pairing4 L B := by
  have hG := h.pairing4 G.compatible_refl h.1.symm
  have hB := h.pairing4 h.1 B.compatible_refl
  have hL := h.pairing4 (h.realizations_compatible G.compatible_refl h.1.symm).symm (h.realizations_compatible h.1 B.compatible_refl).symm
  exact ⟨hG, by rw [hB, pairing_comm2 G], by rw [hL, pairing_comm2 G, pairing_comm2 B]⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem coordinate_eq_box_of_ne {c e} (hce : c ≠ e) : G.projectiveHalfBoxSum c = L.projectiveHalfBoxSum c ⊞₂ B.projectiveHalfBoxSum e := by
  rw [h.projectiveHalfBoxSum, PairingSumZero.box_add_cancel_of_orthogonal (B.opposite_projective_midpoints hce) (orthogonal_of_distinct_coordinates h.1 hce)]

include hw

theorem gram_constantLift_eq_neg_half (e) : pairing2 w (ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum e)) = -pairing4 L B / 2 := by
  have hB : Compatible3 L B := h.realizations_compatible h.1 B.compatible_refl
  obtain ⟨t, u, het, heu, htu⟩ := exists_two_distinct_other_points e
  rw [(hw.frame_of_pairwise_distinct het heu htu).gram_constantLift (orthogonal_of_distinct_coordinates hB.symm het), gram_distinct_coordinates hB heu.symm]

theorem norm_sq_box_constantLift (e) : norm2 (w ⊞₂ ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum e)) ^ 2 = pairing4 G G / 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition h
  rw [normOf_box_sq, hw.norm_sq_eq_half_pairing, ← inner_self, ProjectiveFiltration.gram_constantLift, gram_same_coordinate B.compatible_refl, gram_constantLift_eq_neg_half hw h]
  linarith

theorem frame_box_constantLift {s e c} (hse : s ≠ e) (hsc : s ≠ c) (hec : e ≠ c) :
    Frame (w ⊞₂ ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum e)) (embed2 p s) (embed2 p e) (embed2 p c) (L.projectiveHalfBoxSum s) (L.projectiveHalfBoxSum e) (G.projectiveHalfBoxSum c) := by
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition h
  have hB : Compatible3 L B := h.realizations_compatible h.1 B.compatible_refl
  have hfin : ProjectiveFiltration.HasFiniteDegree2 (w ⊞₂ ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum e)) := hw.fin.box (constant_lift_has_finite_degree _)
  have hThreePointLe := three_point_score_add_gram_le ((embed2 p).injective.ne hse) ((embed2 p).injective.ne hsc) ((embed2 p).injective.ne hec)
    (L.projectiveHalfBoxSum s) (L.projectiveHalfBoxSum e) (G.projectiveHalfBoxSum c) (B.projectiveHalfBoxSum e) hw.fin
  rw [hw.con, hw.con, hw.dg, gram_distinct_coordinates hB hse, gram_same_coordinate hB, gram_distinct_coordinates h.1 hec.symm, pairing_comm2 G B] at hThreePointLe
  have hcon := ProjectiveFiltration.local_pairing_add_limit_le w (embed2 p c) (L.projectiveHalfBoxSum c) (B.projectiveHalfBoxSum e)
  rw [← coordinate_eq_box_of_ne h hec.symm, hw.con, inner_comm, gram_constantLift_eq_neg_half hw h] at hcon
  have htwo := opposite_local_pairings_le_degree ((embed2 p).injective.ne hse) (L.opposite_projective_midpoints hse) hfin
  have hle := two_mul_local_pairing_le_norm_sq_add (embed2 p c) (G.projectiveHalfBoxSum c) (w ⊞₂ ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum e))
  rw [norm_coordinate_sq_eq_half, norm_sq_box_constantLift hw h] at hle
  refine ⟨(embed2 p).injective.ne hse, (embed2 p).injective.ne hsc, (embed2 p).injective.ne hec, L.opposite_projective_midpoints hse, hfin, ?_, ?_⟩
  · linarith
  · rw [norm_coordinate_sq_eq_half, norm_sq_box_constantLift hw h]
    linarith

theorem half_pairing_le_gram_box (e) : pairing4 L G / 2 ≤ pairing2 w (w ⊞₂ ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum e)) := by
  obtain ⟨-, -, h₃⟩ := pairing_decomposition h
  have h₄ := inner_add_le_inner_box w w (ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum e))
  rw [inner_self, hw.norm_sq_eq_half_pairing, gram_constantLift_eq_neg_half hw h] at h₄
  linarith

theorem box_constantLift_independent (s e) : w ⊞₂ ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum s) = w ⊞₂ ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum e) := by
  by_cases hse : s = e
  · rw [hse]
  obtain ⟨h₁, h₂, h₃⟩ := pairing_decomposition h
  have hB : Compatible3 L B := h.realizations_compatible h.1 B.compatible_refl
  obtain ⟨c, hsc, hec⟩ := exists_point_ne_both s e
  have h₄ := (frame_box_constantLift hw h hse hsc hec).gram_constantLift (orthogonal_of_distinct_coordinates hB.symm hse)
  rw [gram_distinct_coordinates h.1 hsc.symm, pairing_comm2 G B] at h₄
  have h₅ := inner_add_le_inner_box (w ⊞₂ ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum e)) w (ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum s))
  have h₆ := half_pairing_le_gram_box hw h e
  rw [inner_comm] at h₆
  refine (eq_of_norm_sq_add_le_two_mul_gram ?_).symm
  rw [norm_sq_box_constantLift hw h, norm_sq_box_constantLift hw h]
  linarith

theorem prescribed_pairing_box_constantLift (e) : PrescribedPairingFiltration L G (w ⊞₂ ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum e)) := by
  have hG : Compatible3 L G := h.realizations_compatible G.compatible_refl h.1.symm
  have hfin : ProjectiveFiltration.HasFiniteDegree2 (w ⊞₂ ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum e)) := hw.fin.box (constant_lift_has_finite_degree _)
  have hPairingEqHalf : ∀ s, ProjectiveFiltration.localPairing (embed2 p s) (G.projectiveHalfBoxSum s) (w ⊞₂ ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum e)) = pairing4 G G / 2 := fun s => by
    obtain ⟨t, u, hst, hsu, htu⟩ := exists_two_distinct_other_points s
    have h₁ := (frame_box_constantLift hw h htu hst.symm hsu.symm).full
    have h₂ := two_mul_local_pairing_le_norm_sq_add (embed2 p s) (G.projectiveHalfBoxSum s) (w ⊞₂ ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum u))
    rw [norm_coordinate_sq_eq_half, norm_sq_box_constantLift hw h, box_constantLift_independent hw h u e] at h₁ h₂
    linarith
  have hcon : ∀ s, ProjectiveFiltration.localPairing (embed2 p s) (L.projectiveHalfBoxSum s) (w ⊞₂ ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum e)) = pairing4 L G / 2 := fun s => by
    have h₁ := ProjectiveFiltration.local_pairing_le_fiber_gram (w ⊞₂ ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum e)) (embed2 p s) (L.projectiveHalfBoxSum s)
    rw [generic_fiber_eq_of_full_pairing (z := G.projectiveHalfBoxSum s) (by rw [norm_coordinate_sq_eq_half, norm_sq_box_constantLift hw h, hPairingEqHalf, two_mul]), gram_same_coordinate hG] at h₁
    have h₂ := ProjectiveFiltration.local_pairing_diff_lower_bound2 w (w ⊞₂ ProjectiveFiltration.constantLift _ (B.projectiveHalfBoxSum e)) (embed2 p s) 0 (L.projectiveHalfBoxSum s)
    have h₃ : dist (0 : M.F) (L.projectiveHalfBoxSum s) ^ 2 = pairing4 L L / 2 := by rw [dist_comm]; exact norm_coordinate_sq_eq_half L s
    rw [h₃, hw.norm_sq_eq_half_pairing, hw.con, ProjectiveFiltration.local_pairing_zero_left, ProjectiveFiltration.local_pairing_zero_left] at h₂
    rw [show pairing4 L L / 2 + pairing4 L L / 2 - 2 * (pairing4 L L / 2 - 0) = 0 by ring, Real.sqrt_zero] at h₂
    linarith [half_pairing_le_gram_box hw h e]
  refine ⟨hfin, norm_sq_box_constantLift hw h e, hPairingEqHalf, hcon, le_antisymm ?_ ?_⟩
  · obtain ⟨t, u, het, heu, htu⟩ := exists_two_distinct_other_points e
    have h₁ := (frame_box_constantLift hw h het.symm htu heu).dg
    rw [hcon, hcon] at h₁
    linarith
  · obtain ⟨t, het, -⟩ := exists_point_ne_both e e
    have h₁ := opposite_local_pairings_le_degree ((embed2 p).injective.ne het) (L.opposite_projective_midpoints het) hfin
    rw [hcon, hcon] at h₁
    linarith
end

end AuxiliaryTheory.PrimeCoordinates.AbcCriteria
