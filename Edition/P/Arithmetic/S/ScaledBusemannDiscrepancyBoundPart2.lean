/- Reading edition
Uses a quadratic norm expansion to bound the scaled Busemann discrepancy for finite basic
filtrations with integer steps by a comparison term and a norm correction.
-/

import P.Arithmetic.S.SegmentBoundsAndReduction
import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
import P.Auxiliary.D.DiscretizedFiltrationIntegralBounds

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.IsAdmissibleZeta
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

theorem centered_add_centered3 {L : Type*} [CompleteValuedLattice L] (u v : Filtration2 L) : u.centerByFirstMoment ⊞₂ v.centerByFirstMoment = (u ⊞₂ v).centerByFirstMoment := by
  rw [Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm,
    Filtration2.translate2_translate2, Filtration2.firstMoment_box, neg_add_rev]

theorem mul_le_of_sq_eq_add {W B I T N : ℝ} (hN : 0 < N)
    (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) :
    W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  have key : N * (W * B) ≤ N * (N * W ^ 2 + I + T ^ 2 / (2 * N)) := by
    have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
    rw [mul_add, mul_add, e]
    nlinarith [sq_nonneg (N * W - B)]
  exact le_of_mul_le_mul_left key hN

theorem scaled_busemann_discrepancy_le : ScaledLexKeyUpperBound := by
  intro A d q w Θ R N m hFirst hSecond hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).relativeVolume ((A.pl q).centeredLift (m • w)) = 0 := ((A.pl q).centeredLift_bounds (m • w) (m • w)).2.1
  have hScaledBound : GridBounded ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := grid_bounded_one_iff_integer_step.2 (by simpa using hw.smul N)
  have mΘ : GridBounded Θ 1 ((N * R : ℕ) : ℝ) :=
    (grid_bounded_one_iff_integer_step.2 hΘ).mono_radius (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.local_b_add_sub_defect_le one_pos (hFirst.smul _) hSecond hScaledBound mΘ q _ hvol
  have h1 := ((A.pl q).inner_le_busemann ((N : ℝ≥0) • w) (m • w)).1
  rw [Filtration2.centerByFirstMoment_smul, Filtration2.centerByFirstMoment_smul, inner_smul_smul, inner_self] at h1
  have h2 := (abs_le.1 ((A.pl q).abs_busemann_le ((N : ℝ≥0) • w ⊞₂ Θ) ((A.pl q).centeredLift (m • w)))).2
  rw [(A.pl q).dist_centeredLift_origin, Filtration2.centerByFirstMoment_smul, normOf_smul] at h2
  have h3 := (A.pl q).busemann_smul_shift m 0 Θ ((A.pl q).centeredLift (m • w))
  rw [Filtration2.translate_zero] at h3
  have hsq := normOf_box_sq ((N : ℝ≥0) • w.centerByFirstMoment) Θ.centerByFirstMoment
  rw [← Filtration2.centerByFirstMoment_smul, centered_add_centered3, Filtration2.centerByFirstMoment_smul, normOf_smul, inner_smul_left2] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have hCompare := mul_le_of_sq_eq_add (W := norm2 w.centerByFirstMoment) (B := norm2 ((N : ℝ≥0) • w ⊞₂ Θ).centerByFirstMoment)
      (I := pairing2 w.centerByFirstMoment Θ.centerByFirstMoment)
    (T := norm2 Θ.centerByFirstMoment) hN' hsq
  unfold lexKey
  rw [h3, Filtration2.centerByFirstMoment_smul, Filtration2.centerByFirstMoment_smul, inner_smul_smul]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).centeredLift (m • w)) ≤ A.localBoxDefect q ((N : ℝ≥0) • w) Θ
      + m * norm2 w.centerByFirstMoment * norm2 ((N : ℝ≥0) • w ⊞₂ Θ).centerByFirstMoment - N * m * norm2 w.centerByFirstMoment ^ 2 := by
    nlinarith
  have hMulLe := mul_le_mul_of_nonneg_left hCompare (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * norm2 Θ.centerByFirstMoment ^ 2 / (2 * N)) = m * m * (norm2 Θ.centerByFirstMoment ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end ArithmeticCore.E.IsAdmissibleZeta
