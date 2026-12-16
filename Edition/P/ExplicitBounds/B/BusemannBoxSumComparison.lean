/- Reading edition
Proves busemann_box_sum_lower_bound via interpolation as N tends to infinity and
upper-bounds busemannGramGap from local box-sum defects and norm expansion.
-/

import P.ExplicitBounds.L.LocalDegreeEstimateStatements
import P.ExplicitBounds.C.CenteringFiltrationBoxSums
import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
import P.Auxiliary.D.DiscretizedFiltrationIntegralBounds
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals
import P.Auxiliary.G.GeodesicRayDistanceLimits

open scoped NNReal
open Filter Topology
noncomputable section
namespace ArithBounds.LocalDegreeBounds
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone CompleteCATZeroSpace ArithBounds.FiltrationCentering

private theorem comparison_sq_le_twice_gap {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hN : 1 ≤ N) (hCLe10 : c ≤ N * r ^ 2) (ha0 : 0 ≤ a) (ha : a ≤ r) (hBNonneg4 : 0 ≤ b)
    (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (hcmp : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) :
    d ^ 2 ≤ 2 * c := by
  have hNPos7 : 0 < N := by linarith
  have hInvNNonneg : 0 ≤ 1 / N := by positivity
  have hs : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one hNPos7]; exact hN
  have hSubDivLeD : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by rw [le_div_iff₀ hr]; nlinarith
    linarith
  have hSubDivNonneg : 0 ≤ N * r - c / r := by rw [sub_nonneg, div_le_iff₀ hr]; nlinarith
  have hSquareBound := pow_le_pow_left₀ hSubDivNonneg hSubDivLeD 2
  have hASqLe := pow_le_pow_left₀ ha0 ha 2
  have hb2 := pow_le_pow_left₀ hBNonneg4 hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2
      - 1 / N * (1 - 1 / N) * (N * r - c / r) ^ 2 =
        (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hASqLe hs
  have h2 := mul_le_mul_of_nonneg_left hb2 hInvNNonneg
  have h3 := mul_le_mul_of_nonneg_left hSquareBound (mul_nonneg hInvNNonneg hs)
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith

private theorem mul_le_of_norm_sq_expansion {W B I T N : ℝ} (hN : 0 < N)
    (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) : W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  refine le_of_mul_le_mul_left ?_ hN
  have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
  rw [mul_add, mul_add, e]
  nlinarith [sq_nonneg (N * W - B)]

section FiltrationPlace

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : FiltrationPlace 𝔏)

private theorem abs_sub_b_le_norm_mul_dist (y : Filtration2 𝔏) (n n' : v.T.toMeasuredLattice.X) :
    |v.b y n - v.b y n'| ≤ norm2 y.centerByFirstMoment * dist n n' :=
  (v.centeredLift_bounds y y).2.2.1.abs_rayPairing_sub_le n n'

private theorem dist_nu_box_sum_le (x Θ : Filtration2 𝔏) : dist (v.centeredLift (x ⊞₂ Θ)) (v.centeredLift x) ≤ norm2 Θ.centerByFirstMoment := by
  refine (v.centeredLift_bounds _ _).1.trans_eq ?_
  rw [← centered_box_centered, dist_comm, dist_self_box]

private theorem busemann_box_sum_lower (x Θ T : Filtration2 𝔏) :
    v.b T (v.centeredLift x) + pairing2 T.centerByFirstMoment Θ.centerByFirstMoment - norm2 T.centerByFirstMoment * √(2 * (v.b Θ (v.centeredLift x) - pairing2 x.centerByFirstMoment Θ.centerByFirstMoment)) ≤
      v.b T (v.centeredLift (x ⊞₂ Θ)) := by
  set r := norm2 Θ.centerByFirstMoment with hrDef
  set c := v.b Θ (v.centeredLift x) - pairing2 x.centerByFirstMoment Θ.centerByFirstMoment
  have hc : 0 ≤ c := by
    have := (v.inner_le_busemann Θ x).1
    rw [inner_comm] at this
    linarith
  have hNormNonneg : 0 ≤ norm2 T.centerByFirstMoment := dist_nonneg
  have hNuEstimate := dist_nu_box_sum_le v x Θ
  have hCoordDiffLeDistMul := abs_sub_b_le_norm_mul_dist v T (v.centeredLift (x ⊞₂ Θ)) (v.centeredLift x)
  have hAbsInnerLe := abs_inner_le_norm_mul_norm T.centerByFirstMoment Θ.centerByFirstMoment
  rw [← hrDef] at hNuEstimate hAbsInnerLe
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at hNuEstimate hAbsInnerLe
    rw [le_antisymm hNuEstimate dist_nonneg, mul_zero] at hCoordDiffLeDistMul
    rw [mul_zero] at hAbsInnerLe
    have := abs_le.1 hCoordDiffLeDistMul
    have := abs_le.1 hAbsInnerLe
    have : 0 ≤ norm2 T.centerByFirstMoment * √(2 * c) := mul_nonneg hNormNonneg (Real.sqrt_nonneg _)
    linarith
  set K := v.b T (v.centeredLift x) - pairing2 T.centerByFirstMoment x.centerByFirstMoment
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.centeredLift x) + pairing2 T.centerByFirstMoment Θ.centerByFirstMoment - norm2 T.centerByFirstMoment * √(2 * c) - K / N ≤ v.b T (v.centeredLift (x ⊞₂ Θ)) := by
    intro N hN hCLe10
    have hNPos7 : (0 : ℝ) < N := by linarith
    set p₀ := v.centeredLift x
    set p₁ := v.centeredLift (x ⊞₂ Θ)
    set shiftedPoint := v.centeredLift (x ⊞₂ (N : ℝ≥0) • Θ)
    have hCenteredAdd : (x ⊞₂ (N : ℝ≥0) • Θ).centerByFirstMoment = x.centerByFirstMoment ⊞₂ (N : ℝ≥0) • Θ.centerByFirstMoment := by
      rw [← centered_box_centered, Filtration2.centerByFirstMoment_smul]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hNPos7]; exact hN⟩
    set m := interp p₀ shiftedPoint (1 / N)
    have hDistLe : dist p₁ shiftedPoint ≤ (N - 1) * r := by
      refine (v.centeredLift_bounds _ _).1.trans ?_
      rw [hCenteredAdd, ← centered_box_centered]
      refine (dist_box_le_add_dist _ _ _ _).trans ?_
      have hDistScale : dist Θ.centerByFirstMoment ((N : ℝ≥0) • Θ.centerByFirstMoment) = norm2 Θ.centerByFirstMoment * ((N : ℝ) - 1) := by
        have h := smul_ray_constant_speed Θ.centerByFirstMoment 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, hDistScale, mul_comm]
    have hGramBound2 : pairing2 Θ.centerByFirstMoment x.centerByFirstMoment + N * r ^ 2 ≤ v.b Θ shiftedPoint := by
      refine le_trans ?_ (v.inner_le_busemann Θ _).1
      rw [hCenteredAdd]
      refine le_trans ?_ (inner_add_le_inner_box _ _ _)
      rw [inner_smul_right2, inner_self, NNReal.coe_natCast]
    have hLowerBound : N * r ^ 2 - c ≤ r * dist p₀ shiftedPoint := by
      have := abs_le.1 (abs_sub_b_le_norm_mul_dist v Θ shiftedPoint p₀)
      rw [inner_comm] at hGramBound2
      rw [dist_comm]
      linarith
    have hm : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le <|
      comparison_sq_le_twice_gap hr hc hN hCLe10 dist_nonneg hNuEstimate dist_nonneg hDistLe hLowerBound
        (dist_sq_interp_le p₀ shiftedPoint p₁ ht)
    have hScaledBound := v.geodesicConcave_busemann T p₀ shiftedPoint (1 / N) ht
    have hGramSumLe : pairing2 T.centerByFirstMoment x.centerByFirstMoment + N * pairing2 T.centerByFirstMoment Θ.centerByFirstMoment ≤ v.b T shiftedPoint := by
      refine le_trans ?_ (v.inner_le_busemann T _).1
      rw [hCenteredAdd]
      refine le_trans ?_ (inner_add_le_inner_box _ _ _)
      rw [inner_smul_right2, NNReal.coe_natCast]
    have hlip := abs_le.1 (abs_sub_b_le_norm_mul_dist v T m p₁)
    have hNormDistLe : norm2 T.centerByFirstMoment * dist m p₁ ≤ norm2 T.centerByFirstMoment * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm hNormNonneg
    have hMulBound := mul_le_mul_of_nonneg_left hGramSumLe ht.1
    have e1 : 1 / N * (pairing2 T.centerByFirstMoment x.centerByFirstMoment + N * pairing2 T.centerByFirstMoment Θ.centerByFirstMoment) =
        pairing2 T.centerByFirstMoment x.centerByFirstMoment / N + pairing2 T.centerByFirstMoment Θ.centerByFirstMoment := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - pairing2 T.centerByFirstMoment x.centerByFirstMoment / N := by simp only [K]; ring
    rw [e1] at hMulBound
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ ↦ v.b T (v.centeredLift x) + pairing2 T.centerByFirstMoment Θ.centerByFirstMoment - norm2 T.centerByFirstMoment * √(2 * c) - K / N)
      atTop (𝓝 (v.b T (v.centeredLift x) + pairing2 T.centerByFirstMoment Θ.centerByFirstMoment - norm2 T.centerByFirstMoment * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN ↦ ?_⟩
  have hN' : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  refine bound N (by linarith [le_max_left 1 (c / r ^ 2)]) ?_
  have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans hN')
  rwa [div_le_iff₀ (by positivity)] at h

end FiltrationPlace

theorem busemann_box_sum_lower_bound : BusemannBoxSumLowerBound := fun A q x Θ T ↦ busemann_box_sum_lower (A.pl q) x Θ T

theorem scaled_busemann_gap_bound : ScaledBusemannGapBound := by
  intro A d q w Θ R N m hFirst hSecond hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).relativeVolume ((A.pl q).centeredLift (m • w)) = 0 :=
    ((A.pl q).centeredLift_bounds (m • w) (m • w)).2.1
  have hScaledInput : GridBounded ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) :=
    grid_bounded_one_iff_integer_step.2 (by simpa using hw.smul N)
  have mΘ : GridBounded Θ 1 ((N * R : ℕ) : ℝ) :=
    (grid_bounded_one_iff_integer_step.2 hΘ).mono_radius (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.local_b_add_sub_defect_le one_pos (hFirst.smul _) hSecond hScaledInput mΘ q _ hvol
  have h1 := ((A.pl q).inner_le_busemann ((N : ℝ≥0) • w) (m • w)).1
  rw [Filtration2.centerByFirstMoment_smul, Filtration2.centerByFirstMoment_smul, inner_smul_smul, inner_self] at h1
  have h2 := (abs_le.1 ((A.pl q).abs_busemann_le ((N : ℝ≥0) • w ⊞₂ Θ) ((A.pl q).centeredLift (m • w)))).2
  rw [(A.pl q).dist_centeredLift_origin, Filtration2.centerByFirstMoment_smul, normOf_smul] at h2
  have h3 := (A.pl q).busemann_smul_shift m 0 Θ ((A.pl q).centeredLift (m • w))
  rw [Filtration2.translate_zero] at h3
  have hsq := normOf_box_sq ((N : ℝ≥0) • w.centerByFirstMoment) Θ.centerByFirstMoment
  rw [← Filtration2.centerByFirstMoment_smul, centered_box_centered, Filtration2.centerByFirstMoment_smul, normOf_smul, inner_smul_left2] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have hCompare := mul_le_of_norm_sq_expansion (W := norm2 w.centerByFirstMoment) (B := norm2 ((N : ℝ≥0) • w ⊞₂ Θ).centerByFirstMoment)
    (I := pairing2 w.centerByFirstMoment Θ.centerByFirstMoment) (T := norm2 Θ.centerByFirstMoment) hN' hsq
  unfold busemannGramGap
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

end ArithBounds.LocalDegreeBounds
