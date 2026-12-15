/- Reading edition
Expands the logarithmic derivative of a product of linear factors times an entire
function, bounds Poisson kernel integrals by π, and gives local zero expansions and
log-derivative bounds for decomposition data.
-/

module

public import P.Zeta.L.LogDerivativePairingDefinitions
public import P.Zeta.E.EntireDiskZeroFactorization
public import P.Zeta.E.EntireDiskZeroCountBound
public import P.Zeta.N.NonvanishingFactorModulusBound
public import P.Zeta.E.EntireLogDerivDiskBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace ZetaTheory

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace ZeroFreeRegion

theorem logDeriv_prod_sub_mul {n : ℕ} (ρ : Fin n → ℂ) (g : ℂ → ℂ) (z : ℂ)
    (hg : Differentiable ℂ g) (hz : (∏ i, (z - ρ i)) * g z ≠ 0) :
    logDeriv (fun w => (∏ i, (w - ρ i)) * g w) z = ∑ i, (z - ρ i)⁻¹ + logDeriv g z := by
  have hP : ∏ i, (z - ρ i) ≠ 0 := left_ne_zero_of_mul hz
  have hGZNeZero : g z ≠ 0 := right_ne_zero_of_mul hz
  have hi : ∀ i, z - ρ i ≠ 0 := fun i => (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
  have hProdEq21 : (fun w => ∏ i, (w - ρ i)) = ∏ i ∈ Finset.univ, fun w => w - ρ i := by
    funext w; rw [Finset.prod_apply]
  show logDeriv ((fun w => ∏ i, (w - ρ i)) * g) z = _
  rw [logDeriv_mul z hP hGZNeZero (by fun_prop) (hg z), hProdEq21,
    logDeriv_prod (fun i _ => hi i) (fun i _ => by fun_prop)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [logDeriv_apply]

theorem integral_poisson_kernel_le_pi (a γ t : ℝ) (ha : 0 < a) :
    ∫ u in t..t + 1, a / (a ^ 2 + (u - γ) ^ 2) ≤ Real.pi := by
  have hpos : ∀ u : ℝ, 0 < a ^ 2 + (u - γ) ^ 2 := fun u => by positivity
  have hderiv : ∀ u, HasDerivAt (fun u => Real.arctan ((u - γ) / a))
      (a / (a ^ 2 + (u - γ) ^ 2)) u := by
    intro u
    have h1 : HasDerivAt (fun u => (u - γ) / a) (1 / a) u :=
      ((hasDerivAt_id' u).sub_const γ).div_const a
    convert h1.arctan using 1
    field_simp
  have hcont : Continuous fun u : ℝ => a / (a ^ 2 + (u - γ) ^ 2) :=
    continuous_const.div (by fun_prop) (fun u => (hpos u).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont.intervalIntegrable _ _)]
  linarith [Real.arctan_lt_pi_div_two ((t + 1 - γ) / a),
    Real.neg_pi_div_two_lt_arctan ((t - γ) / a)]

theorem exists_uniform_log_deriv_partial_fractions (D : LogDerivDecomposition sh) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (k : D.idx) (c : ℂ), c.re = 2 →
    ∃ (n : ℕ) (ρ : Fin n → ℂ), (n : ℝ) ≤ L * Real.log (2 + |c.im|) ∧ (∀ i, (ρ i).re ≤ 1 / 2) ∧
      ∀ z, ‖z - c‖ ≤ 13 / 8 → D.fn k z ≠ 0 →
        ‖logDeriv (D.fn k) z - ∑ i, (z - ρ i)⁻¹‖ ≤ L * Real.log (2 + |c.im|) := by
  obtain ⟨K, hK⟩ := EntireDiskEstimates.exists_logDeriv_linear_bound
  set C := D.C with hCEq
  set B := D.B with hBDef
  set a := Real.log (C ^ 2 + 2) + |B| * Real.log 3 with hA6
  set logCoeff := a / Real.log 2 + |B| with hSetEq7
  set logFactor := 1 + Real.log 14 / Real.log (15 / 14) with hLogFactorDef
  set L := (1 / Real.log (15 / 14) + |K| * logFactor) * logCoeff with hLDef
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogThreeNonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hLog14Nonneg : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
  have hLogRatioPos : 0 < Real.log (15 / 14) := Real.log_pos (by norm_num)
  have ha0 : 0 ≤ a := add_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg C]))
    (mul_nonneg (abs_nonneg B) hLogThreeNonneg)
  have hLogCoeffNonneg : 0 ≤ logCoeff := add_nonneg (div_nonneg ha0 hLogTwoPos.le) (abs_nonneg B)
  have hLogFactorNonneg : 0 ≤ logFactor := add_nonneg zero_le_one (div_nonneg hLog14Nonneg hLogRatioPos.le)
  have hLNonneg2 : 0 ≤ L := mul_nonneg (add_nonneg (div_nonneg zero_le_one hLogRatioPos.le)
    (mul_nonneg (abs_nonneg K) hLogFactorNonneg)) hLogCoeffNonneg
  refine ⟨L, hLNonneg2, fun k c hc => ?_⟩
  set x := |c.im| with hxDef
  have hx0 : 0 ≤ x := abs_nonneg _
  have hfc : D.fn k c ≠ 0 := D.hNonvanish k c (by rw [hc]; norm_num)
  have hCEqTwoAddIm : c = 2 + (c.im : ℂ) * I := by apply Complex.ext <;> simp [hc]
  have hInvCLeNormFnCenter : 1 / C ≤ ‖D.fn k c‖ := by
    have h := D.lower k c.im
    rwa [← hCEqTwoAddIm] at h
  have hCPos : 0 < C := by
    by_contra hC
    push_neg at hC
    have h := D.upperBound6 k c (by rw [hc]; norm_num)
    have h1 : C * (1 + ‖c‖) ^ B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC (by positivity)
    exact hfc (norm_le_zero_iff.mp (h.trans h1))
  set Y := (5 + x) ^ |B| with hYDef
  have hOneLeY : 1 ≤ Y := Real.one_le_rpow (by linarith) (abs_nonneg B)
  set M := C ^ 2 * Y + 2 with hMDef
  have hM2 : 2 ≤ M := by nlinarith [sq_nonneg C]
  have hM : ∀ z, ‖z - c‖ ≤ 15 / 8 → ‖D.fn k z‖ ≤ M * ‖D.fn k c‖ := by
    intro z hz
    have hReEq4 : 0 ≤ z.re := by
      have h1 := (Complex.abs_re_le_norm (z - c)).trans hz
      rw [sub_re, hc] at h1
      linarith [(abs_le.mp h1).1]
    have hNormCLeTwoAddX : ‖c‖ ≤ 2 + x := by
      have h := Complex.norm_le_abs_re_add_abs_im c
      rw [hc] at h
      norm_num at h
      linarith
    have hNormZLeFourAddX : ‖z‖ ≤ 4 + x := by
      have h := norm_add_le (z - c) c
      rw [sub_add_cancel] at h
      linarith
    have hgr := D.upperBound6 k z hReEq4
    have hOneAddNormZPowLeY : (1 + ‖z‖) ^ B ≤ Y := by
      calc (1 + ‖z‖) ^ B ≤ (1 + ‖z‖) ^ |B| :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (le_abs_self B)
        _ ≤ Y := Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg B)
    have hNormFnZLeCMulY : ‖D.fn k z‖ ≤ C * Y := hgr.trans (mul_le_mul_of_nonneg_left hOneAddNormZPowLeY hCPos.le)
    calc ‖D.fn k z‖ ≤ C * Y := hNormFnZLeCMulY
      _ = C ^ 2 * Y * (1 / C) := by field_simp
      _ ≤ C ^ 2 * Y * ‖D.fn k c‖ := mul_le_mul_of_nonneg_left hInvCLeNormFnCenter (by positivity)
      _ ≤ M * ‖D.fn k c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hLogFiveAddXUpper : Real.log (5 + x) ≤ Real.log 3 + Real.log (2 + x) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hLogTwoLeLogTwoAddX : Real.log 2 ≤ Real.log (2 + x) := Real.log_le_log (by norm_num) (by linarith)
  have hLogTwoAddXNonneg : 0 ≤ Real.log (2 + x) := hLogTwoPos.le.trans hLogTwoLeLogTwoAddX
  have hLogMUpper : Real.log M ≤ logCoeff * Real.log (2 + x) := by
    have hMLeSqAddTwoMulY : M ≤ (C ^ 2 + 2) * Y := by nlinarith [sq_nonneg C]
    have hAbsBMulLogBound := mul_le_mul_of_nonneg_left hLogFiveAddXUpper (abs_nonneg B)
    have hALeScaledLog : a ≤ a / Real.log 2 * Real.log (2 + x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLogTwoPos]
      exact mul_le_mul_of_nonneg_left hLogTwoLeLogTwoAddX ha0
    calc Real.log M ≤ Real.log ((C ^ 2 + 2) * Y) := Real.log_le_log (by linarith) hMLeSqAddTwoMulY
      _ = Real.log (C ^ 2 + 2) + |B| * Real.log (5 + x) := by
          rw [Real.log_mul (by positivity) (by positivity), hYDef, Real.log_rpow (by linarith)]
      _ ≤ a + |B| * Real.log (2 + x) := by rw [hA6]; linarith
      _ ≤ logCoeff * Real.log (2 + x) := by rw [hSetEq7, add_mul]; linarith
  have hLogMNonneg : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  obtain ⟨n, ρ, g, hρ, hg, hg0, hfg⟩ := EntireDiskEstimates.exists_zero_free_factor_on_closed_ball (D.fn k) c (D.hDifferentiable k) hfc
  have hn := EntireDiskEstimates.zero_count_mul_log_le_log_bound (D.fn k) g c n ρ M hg hρ hfg hfc hM
  have hq := EntireDiskEstimates.norm_nonvanishing_factor_le (D.fn k) g c n ρ M hg hρ hfg hfc hM
  set A := Real.log M + n * Real.log 14 with hADef
  have hANonneg : 0 ≤ A := add_nonneg hLogMNonneg (mul_nonneg (Nat.cast_nonneg n) hLog14Nonneg)
  have hNormGOnBall : ∀ z, ‖z - c‖ ≤ 7 / 4 → ‖g z‖ ≤ Real.exp A * ‖g c‖ := by
    intro z hz
    calc ‖g z‖ ≤ M * 14 ^ n * ‖g c‖ := hq z hz
      _ = Real.exp A * ‖g c‖ := by
          rw [hADef, Real.exp_add, Real.exp_log (by linarith), Real.exp_nat_mul,
            Real.exp_log (by norm_num)]
  have hBC := hK g c A hg hg0 hANonneg hNormGOnBall
  have hn' : (n : ℝ) ≤ Real.log M / Real.log (15 / 14) := by
    rw [le_div_iff₀ hLogRatioPos]; exact hn
  have hLMulLogEq : L * Real.log (2 + x) = logCoeff * Real.log (2 + x) / Real.log (15 / 14) +
      |K| * (logFactor * (logCoeff * Real.log (2 + x))) := by
    rw [hLDef]; ring
  have hAbsKMulLogTermNonneg : 0 ≤ |K| * (logFactor * (logCoeff * Real.log (2 + x))) := by positivity
  have hLogQuotientNonneg : 0 ≤ logCoeff * Real.log (2 + x) / Real.log (15 / 14) := by positivity
  have hA : A ≤ logFactor * (logCoeff * Real.log (2 + x)) := by
    have h1 : (n : ℝ) * Real.log 14 ≤ Real.log M / Real.log (15 / 14) * Real.log 14 :=
      mul_le_mul_of_nonneg_right hn' hLog14Nonneg
    calc A = Real.log M + n * Real.log 14 := rfl
      _ ≤ Real.log M + Real.log M / Real.log (15 / 14) * Real.log 14 := by linarith
      _ = logFactor * Real.log M := by rw [hLogFactorDef]; ring
      _ ≤ logFactor * (logCoeff * Real.log (2 + x)) := mul_le_mul_of_nonneg_left hLogMUpper hLogFactorNonneg
  refine ⟨n, ρ, ?_, ?_, ?_⟩
  · have h1 : Real.log M / Real.log (15 / 14) ≤ logCoeff * Real.log (2 + x) / Real.log (15 / 14) := by
      gcongr
    linarith
  · intro i
    by_contra h
    push_neg at h
    exact D.hNonvanish k (ρ i) h (by
      rw [hfg]
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)) _)
  · intro z hz hfz
    have hProdEq21 : D.fn k = fun w => (∏ i, (w - ρ i)) * g w := funext hfg
    have hz' : (∏ i, (z - ρ i)) * g z ≠ 0 := by rw [← hfg]; exact hfz
    rw [hProdEq21, logDeriv_prod_sub_mul ρ g z hg hz', add_sub_cancel_left]
    calc ‖logDeriv g z‖ ≤ K * A := hBC z hz
      _ ≤ |K| * A := mul_le_mul_of_nonneg_right (le_abs_self K) hANonneg
      _ ≤ |K| * (logFactor * (logCoeff * Real.log (2 + x))) := mul_le_mul_of_nonneg_left hA (abs_nonneg K)
      _ ≤ L * Real.log (2 + x) := by linarith

end ZeroFreeRegion

theorem LogDerivDecomposition.exists_logDeriv_bound (D : LogDerivDecomposition sh) : ∃ C : ℝ,
    (∀ (k : D.idx) (δ t : ℝ), 0 < δ → δ ≤ 1 →
      ∫ s in t..t + 1, |D.reLogDerivOnShiftedLine k δ s| ≤ C * Real.log (2 + |t|)) ∧
    ∀ (k : D.idx) (δ : ℝ) (s : ℂ), 0 < δ → δ ≤ 1 → 1 / 2 + δ ≤ s.re → s.re ≤ 3 →
      ‖logDeriv (D.fn k) s‖ ≤ C * Real.log (2 + |s.im|) / δ := by
  obtain ⟨L, hLNonneg, hL⟩ := ZeroFreeRegion.exists_uniform_log_deriv_partial_fractions D
  have hpi := Real.pi_pos
  refine ⟨2 * (Real.pi + 1) * L, ?_, ?_⟩
  · intro k δ t hδ hδ1
    set c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * I with hcEq
    have hcRePos : c.re = 2 := by simp [c]
    have hcAux13 : c.im = t + 1 / 2 := by simp [c]
    obtain ⟨n, ρ, hn, hρ, hE⟩ := hL k c hcRePos
    rw [hcAux13] at hn hE
    set size2 := Real.log (2 + |t + 1 / 2|) with hLogImDef
    have hShiftedLogNonneg : 0 ≤ size2 := Real.log_nonneg (by linarith [abs_nonneg (t + 1 / 2)])
    have hShiftedLogUpper : size2 ≤ 2 * Real.log (2 + |t|) := by
      have ht := abs_add_le t (1 / 2)
      have hAbsTNonneg := abs_nonneg t
      rw [hLogImDef, ← Real.log_rpow (by linarith)]
      apply Real.log_le_log (by linarith [abs_nonneg (t + 1 / 2)])
      rw [show (2 + |t|) ^ (2 : ℝ) = (2 + |t|) ^ (2 : ℕ) by norm_cast]
      norm_num at ht ⊢
      nlinarith
    set P : Fin n → ℝ → ℝ := fun i u =>
      (1 / 2 + δ - (ρ i).re) / ((1 / 2 + δ - (ρ i).re) ^ 2 + (u - (ρ i).im) ^ 2) with hPEq
    have hai : ∀ i, 0 < 1 / 2 + δ - (ρ i).re := fun i => by linarith [hρ i]
    have hPNonneg : ∀ i u, 0 ≤ P i u := fun i u => div_nonneg (hai i).le (by positivity)
    have hcont : ∀ i, Continuous (P i) := fun i => by
      have hpos : ∀ u : ℝ, 0 < (1 / 2 + δ - (ρ i).re) ^ 2 + (u - (ρ i).im) ^ 2 :=
        fun u => by have := hai i; positivity
      exact continuous_const.div (by fun_prop) (fun u => (hpos u).ne')
    have hAbsOnUnitInterval : ∀ u ∈ Set.Icc t (t + 1), |D.reLogDerivOnShiftedLine k δ u| ≤ ∑ i, P i u + L * size2 := by
      intro u hu
      set s : ℂ := 1 / 2 + δ + u * I with hsDef
      have hr : (s - c).re = δ - 3 / 2 := by simp [s, c]; ring
      have hi : (s - c).im = u - t - 1 / 2 := by simp [s, c]; ring
      have hDistLe20 : ‖s - c‖ ≤ 13 / 8 := by
        have hsq : ‖s - c‖ ^ 2 ≤ (13 / 8) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hr, hi]
          nlinarith [hu.1, hu.2]
        nlinarith [norm_nonneg (s - c)]
      have hNonzero21 : D.fn k s ≠ 0 := D.hNonvanish k s (by simp [s]; linarith)
      have hLogDeriv4 := hE s hDistLe20 hNonzero21
      have hReEq4 : ∀ i, ((s - ρ i)⁻¹).re = P i u := by
        intro i
        have h1 : (s - ρ i).re = 1 / 2 + δ - (ρ i).re := by simp [s]
        have h2 : (s - ρ i).im = u - (ρ i).im := by simp [s]
        rw [Complex.inv_re, Complex.normSq_apply, h1, h2, hPEq]
        ring
      have hw : D.reLogDerivOnShiftedLine k δ u = (∑ i, (s - ρ i)⁻¹).re +
          (logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re := by
        rw [LogDerivDecomposition.reLogDerivOnShiftedLine, ← Complex.add_re, add_sub_cancel]
      rw [hw, Complex.re_sum]
      simp only [hReEq4]
      calc |∑ i, P i u + (logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re|
          ≤ |∑ i, P i u| + |(logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re| := abs_add_le _ _
        _ ≤ ∑ i, P i u + L * size2 := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hPNonneg i u)]
          exact add_le_add le_rfl ((Complex.abs_re_le_norm _).trans hLogDeriv4)
    have hSumPIntervalIntegrable : IntervalIntegrable (fun u => ∑ i, P i u) volume t (t + 1) :=
      (continuous_finset_sum _ fun i _ => hcont i).intervalIntegrable _ _
    have hIntegralPLePi : ∀ i, ∫ u in t..t + 1, P i u ≤ Real.pi := fun i =>
      ZeroFreeRegion.integral_poisson_kernel_le_pi _ _ t (hai i)
    calc ∫ s in t..t + 1, |D.reLogDerivOnShiftedLine k δ s| ≤ ‖∫ s in t..t + 1, |D.reLogDerivOnShiftedLine k δ s|‖ :=
          Real.le_norm_self _
      _ ≤ ∫ u in t..t + 1, (∑ i, P i u + L * size2) := by
          apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          · exact Filter.Eventually.of_forall fun u hu => by
              rw [Real.norm_eq_abs, abs_abs]; exact hAbsOnUnitInterval u ⟨hu.1.le, hu.2⟩
          · exact hSumPIntervalIntegrable.add intervalIntegrable_const
      _ = (∑ i, ∫ u in t..t + 1, P i u) + L * size2 := by
          rw [intervalIntegral.integral_add hSumPIntervalIntegrable intervalIntegrable_const,
            intervalIntegral.integral_finset_sum fun i _ => (hcont i).intervalIntegrable _ _,
            intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
      _ ≤ (∑ _i : Fin n, Real.pi) + L * size2 := by
          gcongr with i
          exact hIntegralPLePi i
      _ = n * Real.pi + L * size2 := by simp
      _ ≤ (Real.pi + 1) * (L * size2) := by nlinarith
      _ ≤ (Real.pi + 1) * (L * (2 * Real.log (2 + |t|))) := by gcongr
      _ = 2 * (Real.pi + 1) * L * Real.log (2 + |t|) := by ring
  · intro k δ s hδ hδ1 hs1 hSUpper
    set c : ℂ := 2 + (s.im : ℂ) * I with hcEq
    have hcRePos : c.re = 2 := by simp [c]
    have hcAux13 : c.im = s.im := by simp [c]
    obtain ⟨n, ρ, hn, hρ, hE⟩ := hL k c hcRePos
    rw [hcAux13] at hn hE
    have hDistLe20 : ‖s - c‖ ≤ 13 / 8 := by
      have h := Complex.norm_le_abs_re_add_abs_im (s - c)
      have hr : (s - c).re = s.re - 2 := by simp [c]
      have hi : (s - c).im = 0 := by simp [c]
      rw [hr, hi, abs_zero, add_zero] at h
      have : |s.re - 2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hNonzero21 : D.fn k s ≠ 0 := D.hNonvanish k s (by linarith)
    have hLogDeriv4 := hE s hDistLe20 hNonzero21
    have hsum : ‖∑ i, (s - ρ i)⁻¹‖ ≤ n / δ := by
      calc ‖∑ i, (s - ρ i)⁻¹‖ ≤ ∑ i, ‖(s - ρ i)⁻¹‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, 1 / δ := Finset.sum_le_sum fun i _ => by
            rw [norm_inv, one_div]
            apply inv_anti₀ hδ
            calc δ ≤ (s - ρ i).re := by rw [sub_re]; linarith [hρ i]
              _ ≤ ‖s - ρ i‖ := Complex.re_le_norm _
        _ = n / δ := by simp [div_eq_mul_inv]
    set size2 := Real.log (2 + |s.im|) with hLogImDef
    have hlg : 0 ≤ size2 := Real.log_nonneg (by linarith [abs_nonneg s.im])
    have hLLogNonneg : 0 ≤ L * size2 := mul_nonneg hLNonneg hlg
    calc ‖logDeriv (D.fn k) s‖
        = ‖(logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹) + ∑ i, (s - ρ i)⁻¹‖ := by
          rw [sub_add_cancel]
      _ ≤ L * size2 + n / δ := (norm_add_le _ _).trans (add_le_add hLogDeriv4 hsum)
      _ ≤ L * size2 / δ + L * size2 / δ := by
          gcongr
          exact le_div_self hLLogNonneg hδ hδ1
      _ = 2 * (L * size2) / δ := by ring
      _ ≤ 2 * (Real.pi + 1) * L * size2 / δ := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hpi.le hLLogNonneg])
            (inv_nonneg.mpr hδ.le)

end ZetaTheory
