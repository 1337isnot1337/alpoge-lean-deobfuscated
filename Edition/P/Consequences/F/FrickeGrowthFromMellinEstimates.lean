/- Reading edition
Uses divisor count bounds to control weight-two cusp forms uniformly and combines Fricke
symmetry with Mellin estimates to derive growth near one.
-/

module
public import P.Consequences.E.EllipticLSeriesAndRegulatorBoundCriteria

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup Set
open scoped MatrixGroups ModularForm

private lemma one_mem_gamma_zero_strict_periods (M : ℕ) :
    (1 : ℝ) ∈ ((Gamma0 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem]
  · exact AddSubgroup.mem_zmultiples 1
  · exact Gamma0_mem.mpr (by simp [ModularGroup.T])

private lemma rpow_le_div_rpow_mul_exp {b x n : ℝ} (hb : 0 < b) (hx : 0 < x) (hn : 0 ≤ n) :
    n ^ b ≤ (b / x) ^ b * exp (n * x) := by
  have h1 : n * x / b ≤ exp (n * x / b) := by linarith [add_one_le_exp (n * x / b)]
  have h2 : (n * x / b) ^ b ≤ exp (n * x) := by
    calc (n * x / b) ^ b ≤ exp (n * x / b) ^ b :=
          rpow_le_rpow (by positivity) h1 hb.le
      _ = exp (n * x) := by rw [← exp_mul, div_mul_cancel₀ _ hb.ne']
  calc n ^ b = (b / x) ^ b * (n * x / b) ^ b := by
        rw [← mul_rpow (by positivity) (by positivity)]
        congr 1
        field_simp
    _ ≤ (b / x) ^ b * exp (n * x) := by gcongr

private lemma exp_neg_div_one_sub_le_inv {x : ℝ} (hx : 0 < x) : exp (-x) / (1 - exp (-x)) ≤ 1 / x := by
  have hr : exp (-x) < 1 := by simpa using exp_lt_exp.mpr (show -x < 0 by linarith)
  rw [div_le_div_iff₀ (by linarith) hx, one_mul]
  have h := add_one_le_exp x
  have h2 : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  nlinarith [exp_pos (-x)]

private lemma cusp_norm_le_of_coeff_power_bound {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : hasIntegralQCoefficients f a) {b K : ℝ} (hb : 0 < b) (hK : 0 ≤ K)
    (ha : ∀ n : ℕ, |(a n : ℝ)| ≤ K * (n : ℝ) ^ b) (τ : ℍ) :
    ‖f τ‖ ≤ K * (b / π) ^ b / π * τ.im ^ (-(b + 1)) := by
  have hY := τ.im_pos
  set Y := τ.im with hYDef
  have : Fact (IsCusp OnePoint.infty ((Gamma0 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (one_mem_gamma_zero_strict_periods M)⟩
  have hsum := ModularForm.hasSum_qExpansion (f := f) one_pos (one_mem_gamma_zero_strict_periods M) τ
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  simp only [hf'] at hsum
  have ha0 : (a 0 : ℝ) = 0 := by
    have := ha 0
    rw [Nat.cast_zero, zero_rpow hb.ne', mul_zero] at this
    exact abs_nonpos_iff.mp this
  have hSumShift := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hSumShift
  rw [show ((a 0 : ℤ) : ℂ) = 0 by exact_mod_cast ha0, sub_zero] at hSumShift
  set r := exp (-(π * Y)) with hr
  have hr1 : r < 1 := by
    rw [hr, ← exp_zero]; exact exp_lt_exp.mpr (by nlinarith [pi_pos])
  have hr0 : 0 ≤ r := (exp_pos _).le
  set D := K * (b / (π * Y)) ^ b with hD
  have hGeomSum : HasSum (fun n : ℕ => D * r ^ (n + 1)) (D * (r / (1 - r))) := by
    have := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (D * r)
    convert this using 1
    · ext n; ring
    · field_simp
  have hle := hSumShift.norm_le_of_bounded hGeomSum (fun n => by
    rw [norm_mul, norm_pow, Function.Periodic.norm_qParam, Complex.norm_intCast]
    have hq : exp (-2 * π * (τ : ℂ).im / 1) ^ (n + 1) = r ^ (n + 1) * r ^ (n + 1) := by
      rw [← mul_pow, hr, ← exp_add]
      congr 2
      rw [hYDef, UpperHalfPlane.coe_im, div_one]
      ring
    rw [hq]
    have hn := rpow_le_div_rpow_mul_exp (n := ((n + 1 : ℕ) : ℝ)) hb (mul_pos pi_pos hY) (by positivity)
    have hExpCancel : exp (((n + 1 : ℕ) : ℝ) * (π * Y)) * r ^ (n + 1) = 1 := by
      rw [hr, ← exp_nat_mul, ← exp_add]; simp
    calc |(a (n + 1) : ℝ)| * (r ^ (n + 1) * r ^ (n + 1))
        ≤ K * ((n + 1 : ℕ) : ℝ) ^ b * (r ^ (n + 1) * r ^ (n + 1)) := by
          gcongr; exact ha (n + 1)
      _ ≤ K * ((b / (π * Y)) ^ b * exp (((n + 1 : ℕ) : ℝ) * (π * Y))) *
            (r ^ (n + 1) * r ^ (n + 1)) := by gcongr
      _ = D * r ^ (n + 1) := by
          rw [hD]; linear_combination K * (b / (π * Y)) ^ b * r ^ (n + 1) * hExpCancel)
  have hRatioBound : r / (1 - r) ≤ 1 / (π * Y) := exp_neg_div_one_sub_le_inv (mul_pos pi_pos hY)
  calc ‖f τ‖ ≤ D * (r / (1 - r)) := hle
    _ ≤ D * (1 / (π * Y)) := by gcongr
    _ = K * (b / π) ^ b / π * Y ^ (-(b + 1)) := by
      rw [hD, ← div_div, div_rpow (by positivity) hY.le, rpow_neg hY.le, rpow_add hY, rpow_one]
      field_simp

private lemma exists_uniform_cusp_norm_bound (hD : DivisorCountPowerBound) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), hasIntegralQCoefficients f a →
      satisfiesDivisorSqrtBound a → ∀ τ : ℍ, ‖f τ‖ ≤ A * τ.im ^ (-(3 / 2 + ε)) := by
  obtain ⟨C, hC⟩ := hD ε hε
  have hCNonneg : 0 ≤ C := by
    have := hC 1
    simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, one_rpow, mul_one] at this
    linarith
  refine ⟨C * ((1 / 2 + ε) / π) ^ (1 / 2 + ε) / π, by positivity, fun M f a hf ha τ => ?_⟩
  have h := cusp_norm_le_of_coeff_power_bound f a hf (b := 1 / 2 + ε) (K := C) (by positivity) hCNonneg
    (fun n => ?_) τ
  · convert h using 3; ring
  · calc |(a n : ℝ)| ≤ n.divisors.card * √n := ha n
      _ ≤ C * (n : ℝ) ^ ε * (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [sqrt_eq_rpow]; gcongr; exact hC n
      _ = C * (n : ℝ) ^ (1 / 2 + ε) := by
          rw [mul_assoc, ← rpow_add' (Nat.cast_nonneg n) (by positivity), add_comm]

private lemma im_ofComplex_I_mul {t : ℝ} (ht : 0 < t) : (ofComplex (Complex.I * t)).im = t := by
  rw [ofComplex_apply_of_im_pos (by simpa using ht)]
  simp [UpperHalfPlane.im]

private lemma norm_cusp_form_imaginary_axis_le {M : ℕ} (hM : 1 ≤ M) (f : CuspForm (Gamma0 M) 2)
    (hF : IsFrickeEigenform f) {A β : ℝ} (hA : ∀ τ : ℍ, ‖f τ‖ ≤ A * τ.im ^ (-β))
    {t : ℝ} (ht : 0 < t) :
    ‖f (ofComplex (Complex.I * t))‖ ≤ A * (M : ℝ) ^ (β - 1) * t ^ (β - 2) := by
  obtain ⟨w, hw⟩ := hF
  have hMPos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMtPos : 0 < (M : ℝ) * t := mul_pos hMPos ht
  have hMtNeZero : ((M : ℂ) * t) ≠ 0 := by exact_mod_cast hMtPos.ne'
  have hTauImPos : 0 < (Complex.I / ((M : ℂ) * t)).im := by
    rw [show ((M : ℂ) * t) = (((M : ℝ) * t : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    simpa using div_pos one_pos hMtPos
  let τ : ℍ := ⟨Complex.I / ((M : ℂ) * t), hTauImPos⟩
  have hτ' : (ofComplex (Complex.I * t) : ℂ) = Complex.I * t := by
    rw [ofComplex_apply_of_im_pos (by simpa using ht)]
  have hrel : (M : ℂ) * τ * ofComplex (Complex.I * t) = -1 := by
    rw [hτ']
    change (M : ℂ) * (Complex.I / ((M : ℂ) * t)) * (Complex.I * t) = -1
    rw [show (M : ℂ) * (Complex.I / ((M : ℂ) * t)) * (Complex.I * t) =
      Complex.I ^ 2 * (((M : ℂ) * t) / ((M : ℂ) * t)) by ring, div_self hMtNeZero, Complex.I_sq]
    ring
  have key := hw τ _ hrel
  have hTauIm : τ.im = 1 / ((M : ℝ) * t) := by
    change (Complex.I / ((M : ℂ) * t)).im = _
    rw [show ((M : ℂ) * t) = (((M : ℝ) * t : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    simp
  have hTauNorm : ‖(τ : ℂ)‖ = 1 / ((M : ℝ) * t) := by
    change ‖Complex.I / ((M : ℂ) * t)‖ = _
    rw [show ((M : ℂ) * t) = (((M : ℝ) * t : ℝ) : ℂ) by push_cast; ring, norm_div,
      Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hMtPos.le]
  have hw1 : ‖((w : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or w with h | h <;> simp [h]
  rw [key, norm_mul, norm_mul, norm_mul, norm_pow, hw1, hTauNorm, Complex.norm_natCast]
  calc 1 * (M : ℝ) * (1 / ((M : ℝ) * t)) ^ 2 * ‖f τ‖
      ≤ 1 * (M : ℝ) * (1 / ((M : ℝ) * t)) ^ 2 * (A * τ.im ^ (-β)) := by gcongr; exact hA τ
    _ = A * (M : ℝ) ^ (β - 1) * t ^ (β - 2) := by
      rw [hTauIm, one_div, inv_rpow hMtPos.le, rpow_neg hMtPos.le, inv_inv, mul_rpow hMPos.le ht.le,
        rpow_sub hMPos, rpow_sub ht, rpow_one, rpow_two]
      field_simp

private lemma norm_mellin_le_of_two_power_bounds {g : ℝ → ℂ} {A β m : ℝ} {s : ℂ} (hm : 1 ≤ m) (hA : 0 ≤ A)
    (hβ : 3 / 2 ≤ β) (hσ1 : 3 / 4 ≤ s.re) (hσ2 : s.re ≤ 5 / 4)
    (h1 : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ A * t ^ (-β))
    (h2 : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ A * m ^ (β - 1) * t ^ (β - 2)) :
    ‖mellin g s‖ ≤ 8 * A * m ^ ((β - s.re) / 2) := by
  set σ := s.re with hσ
  have hm0 : 0 < m := by linarith
  set T := m ^ (-(1 / 2) : ℝ) with hTDef
  have hT : 0 < T := rpow_pos_of_pos hm0 _
  set u : ℝ → ℝ := fun t => A * m ^ (β - 1) * t ^ (σ + β - 3) with hu
  set v : ℝ → ℝ := fun t => A * t ^ (σ - 1 - β) with hWitness
  have hI1 : IntegrableOn u (Ioc 0 T) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (r := σ + β - 3)
      (by linarith)).1).const_mul _
  have hI2 : IntegrableOn v (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hT).const_mul _
  set F : ℝ → ℝ := (Ioc 0 T).indicator u + (Ioi T).indicator v with hF
  have hFIntegrable : Integrable F :=
    (hI1.integrable_indicator measurableSet_Ioc).add (hI2.integrable_indicator measurableSet_Ioi)
  have hF0 : ∀ t, 0 ≤ F t := fun t => by
    refine add_nonneg (indicator_nonneg (fun t ht => ?_) t) (indicator_nonneg (fun t ht => ?_) t)
    · have : 0 < t := ht.1
      positivity
    · have : 0 < t := hT.trans ht
      positivity
  have hbound : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ‖(t : ℂ) ^ (s - 1) • g t‖ ≤ F t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t (ht : 0 < t) => ?_)
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
    by_cases htT : t ≤ T
    · have hFEq18 : F t = u t := by
        simp [hF, indicator, ht, htT, not_lt.mpr htT]
      rw [hFEq18, hu]
      calc t ^ (σ - 1) * ‖g t‖ ≤ t ^ (σ - 1) * (A * m ^ (β - 1) * t ^ (β - 2)) := by
            gcongr; exact h2 t ht
        _ = A * m ^ (β - 1) * t ^ (σ + β - 3) := by
            rw [show σ + β - 3 = (σ - 1) + (β - 2) by ring, rpow_add ht]; ring
    · rw [not_le] at htT
      have hFEq18 : F t = v t := by
        simp [hF, indicator, htT, not_le.mpr htT]
      rw [hFEq18, hWitness]
      calc t ^ (σ - 1) * ‖g t‖ ≤ t ^ (σ - 1) * (A * t ^ (-β)) := by gcongr; exact h1 t ht
        _ = A * t ^ (σ - 1 - β) := by
            rw [show σ - 1 - β = (σ - 1) + (-β) by ring, rpow_add ht]; ring
  have hu_int : ∫ t in Ioc 0 T, u t = A * m ^ (β - 1) * (T ^ (σ + β - 2) / (σ + β - 2)) := by
    rw [hu, integral_const_mul, ← intervalIntegral.integral_of_le hT.le,
      integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith)]
    congr 2 <;> ring_nf
  have hv_int : ∫ t in Ioi T, v t = A * (T ^ (σ - β) / (β - σ)) := by
    rw [hWitness, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hT]
    rw [show σ - 1 - β + 1 = -(β - σ) by ring, div_neg, neg_div, neg_neg, neg_sub]
  have e1 : m ^ (β - 1) * T ^ (σ + β - 2) = m ^ ((β - σ) / 2) := by
    rw [hTDef, ← rpow_mul hm0.le, ← rpow_add hm0]; congr 1; ring
  have e2 : T ^ (σ - β) = m ^ ((β - σ) / 2) := by
    rw [hTDef, ← rpow_mul hm0.le]; congr 1; ring
  have hPowNonneg : 0 ≤ m ^ ((β - σ) / 2) := by positivity
  have hMulNonneg := mul_nonneg hA hPowNonneg
  calc ‖mellin g s‖ = ‖∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) • g t‖ := rfl
    _ ≤ ∫ t in Ioi 0, F t := norm_integral_le_of_norm_le hFIntegrable.integrableOn hbound
    _ ≤ ∫ t, F t := setIntegral_le_integral hFIntegrable (Filter.Eventually.of_forall hF0)
    _ = A * m ^ (β - 1) * (T ^ (σ + β - 2) / (σ + β - 2)) + A * (T ^ (σ - β) / (β - σ)) := by
      rw [hF]
      simp only [Pi.add_apply]
      rw [integral_add (hI1.integrable_indicator measurableSet_Ioc)
        (hI2.integrable_indicator measurableSet_Ioi), integral_indicator measurableSet_Ioc,
        integral_indicator measurableSet_Ioi, hu_int, hv_int]
    _ = A * m ^ ((β - σ) / 2) / (σ + β - 2) + A * m ^ ((β - σ) / 2) / (β - σ) := by
      rw [e2, ← e1]; ring
    _ ≤ 4 * (A * m ^ ((β - σ) / 2)) + 4 * (A * m ^ ((β - σ) / 2)) := by
      gcongr
      · rw [div_le_iff₀ (by linarith)]; nlinarith
      · rw [div_le_iff₀ (by linarith)]; nlinarith
    _ = 8 * A * m ^ ((β - σ) / 2) := by ring

theorem mellin_divisor_bounds_fricke_growth : MellinDivisorBoundsImplyFrickeGrowth := by
  intro hHolo hDiv δ hδ
  obtain ⟨A, hAPos, hA⟩ := exists_uniform_cusp_norm_bound hDiv hδ
  set ρ : ℝ := min (1 / 4) δ with hρ
  have hRhoPos : 0 < ρ := lt_min (by norm_num) hδ
  obtain ⟨B, hB⟩ := (isCompact_closedBall (1 : ℂ) ρ).exists_bound_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  refine ⟨(2 * π) ^ (2 : ℝ) * max B 0 * (8 * A), ρ, hRhoPos,
    fun M f a G hM hf ha hG hF s hs => ?_⟩
  have hσ : |s.re - 1| ≤ ρ := by
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    linarith
  have hRhoLeQuarter : ρ ≤ 1 / 4 := min_le_left _ _
  have hRhoLeDelta : ρ ≤ δ := min_le_right _ _
  have hσ1 : 3 / 4 ≤ s.re := by linarith [(abs_le.mp hσ).1]
  have hσ2 : s.re ≤ 5 / 4 := by linarith [(abs_le.mp hσ).2]
  have hReLower : 1 - δ ≤ s.re := by linarith [(abs_le.mp hσ).1]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hIntegral := norm_mellin_le_of_two_power_bounds (g := fun t : ℝ => f (ofComplex (Complex.I * t))) (A := A)
    (β := 3 / 2 + δ) hM1 hAPos (by linarith) hσ1 hσ2
    (fun t ht => by
      have := hA M f a hf ha (ofComplex (Complex.I * t))
      rwa [im_ofComplex_I_mul ht] at this)
    (fun t ht => norm_cusp_form_imaginary_axis_le hM f hF (hA M f a hf ha) ht)
  rw [((hHolo M f a hM hf).2 G hG s).2, div_eq_mul_inv, norm_mul, norm_mul,
    show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have hs' : s ∈ Metric.closedBall (1 : ℂ) ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hs
  have hGammaInvLe : ‖(Complex.Gamma s)⁻¹‖ ≤ max B 0 := (hB s hs').trans (le_max_left _ _)
  have h2π : (2 * π) ^ s.re ≤ (2 * π) ^ (2 : ℝ) :=
    rpow_le_rpow_of_exponent_le (by nlinarith [pi_gt_three]) (by linarith)
  have hMPowLe : (M : ℝ) ^ ((3 / 2 + δ - s.re) / 2) ≤ (M : ℝ) ^ (1 / 4 + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc (2 * π) ^ s.re * ‖(Complex.Gamma s)⁻¹‖ *
        ‖mellin (fun t : ℝ => f (ofComplex (Complex.I * t))) s‖
      ≤ (2 * π) ^ (2 : ℝ) * max B 0 * (8 * A * (M : ℝ) ^ (1 / 4 + δ)) := by
        gcongr
        exact hIntegral.trans (by gcongr)
    _ = (2 * π) ^ (2 : ℝ) * max B 0 * (8 * A) * (M : ℝ) ^ (1 / 4 + δ) := by ring

end ArithmeticResults
