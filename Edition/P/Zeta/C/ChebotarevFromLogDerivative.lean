/- Reading edition
For a share system with logarithmic derivative data, proves the class prime sum equals
ξ divided by the group order up to a constant multiple of ξ^(9/10). The proof combines
the smoothed sum approximation with the Perron formula and a contour shift. Names to
read with care: `hIndexJ` defines the shifted contour integral J, and `hHDef2` defines
the smoothing length h.
-/

module

public import P.Zeta.R.RampMellinTransformBounds
public import P.Zeta.P.PerronFormulaForClassSums
public import P.Zeta.L.LogDerivContourShiftIdentity
public import P.Zeta.V.VerticalLineIntegralBound
public import P.Zeta.S.SmoothedClassPrimeSums

@[expose] public section

namespace ZetaTheory

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem chebotarev_of_logDerivData (hShareSystem : ZeroEstimates.isShareSystem sh) (hD : Nonempty (LogDerivDecomposition sh)) : ChebotarevEquidistributed sh := by
  obtain ⟨D⟩ := hD
  intro K0
  obtain ⟨C1, hSmoothedBound⟩ := exists_smoothed_sum_approx hShareSystem K0
  obtain ⟨integralConstant, hIntegralBound⟩ := D.exists_integral_bound
  refine ⟨120 * |C1| + |integralConstant| + 1, fun σ ξ hξ => ?_⟩
  have hXiPos : 0 < ξ := by linarith
  set h : ℝ := ξ ^ (17 / 20 : ℝ) with hHDef2
  have hOneLeH : 1 ≤ h := Real.one_le_rpow hξ (by norm_num)
  have hh : 0 < h := by linarith
  have hHLeXi : h ≤ ξ := by
    calc h ≤ ξ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
      _ = ξ := Real.rpow_one ξ
  set z : ℂ := 1 / (2 * Real.pi) * ∫ t : ℝ, D.smoothedExplicitIntegrand σ ξ h (2 + t * I) with hz
  set J : ℂ := 1 / (2 * Real.pi) * ∫ t : ℝ, D.smoothedExplicitIntegrand σ ξ h (3 / 5 + t * I) with hIndexJ
  have hP := D.hasSum_perron hShareSystem σ hXiPos hh
  have hP' : HasSum (fun pj : ℕ × ℕ => vonMangoldtClassWeight sh σ pj * rampCutoff ξ h ((pj.1 : ℝ) ^ pj.2))
      z.re := by
    have := Complex.reCLM.hasSum hP
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at this
    exact this
  have hzJ : z = rampMellinKernel ξ h 1 / Fintype.card G + J := D.contour_shift_two_to_three_fifths σ hXiPos hh
  have hZRe : z.re = (ξ + h / 2) / Fintype.card G + J.re := by
    have e : rampMellinKernel ξ h 1 / (Fintype.card G : ℂ) =
        (((ξ + h / 2) / Fintype.card G : ℝ) : ℂ) := by
      rw [rampMellin_one hh.ne']
      push_cast
      ring
    rw [hzJ, Complex.add_re, e, Complex.ofReal_re]
  have hc := hSmoothedBound σ ξ h z.re hξ hh hHLeXi hP'
  have hl := hIntegralBound σ ξ h hξ hh hHLeXi
  have hG : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h5 : 0 ≤ ξ ^ (1 / 20 : ℝ) := Real.rpow_nonneg hXiPos.le _
  have hLogXiBound : Real.log (2 + ξ) ≤ 60 * ξ ^ (1 / 20 : ℝ) := by
    have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 2 + ξ) (by norm_num : (0 : ℝ) < 1 / 20)
    have h2 : (2 + ξ) ^ (1 / 20 : ℝ) ≤ (3 * ξ) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h3 : (3 * ξ) ^ (1 / 20 : ℝ) = (3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ) :=
      Real.mul_rpow (by norm_num) hXiPos.le
    have h4 : (3 : ℝ) ^ (1 / 20 : ℝ) ≤ 3 := by
      calc (3 : ℝ) ^ (1 / 20 : ℝ) ≤ 3 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    have hRpowDivEq : (3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ) / (1 / 20) =
        20 * ((3 : ℝ) ^ (1 / 20 : ℝ) * ξ ^ (1 / 20 : ℝ)) := by ring
    calc Real.log (2 + ξ) ≤ (2 + ξ) ^ (1 / 20 : ℝ) / (1 / 20) := h1
      _ ≤ (3 * ξ) ^ (1 / 20 : ℝ) / (1 / 20) := (div_le_div_iff_of_pos_right (by norm_num)).2 h2
      _ ≤ 60 * ξ ^ (1 / 20 : ℝ) := by
          rw [h3, hRpowDivEq]
          nlinarith [mul_le_mul_of_nonneg_right h4 h5]
  have e1 : h * ξ ^ (1 / 20 : ℝ) = ξ ^ (9 / 10 : ℝ) := by
    rw [hHDef2, ← Real.rpow_add hXiPos]
    norm_num
  have e2 : ξ ^ (8 / 5 : ℝ) / h = ξ ^ (3 / 4 : ℝ) := by
    rw [hHDef2, ← Real.rpow_sub hXiPos]
    norm_num
  have hXiRpowLe : ξ ^ (3 / 4 : ℝ) ≤ ξ ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
  have hHLeXiRpow : h ≤ ξ ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ (by norm_num)
  have hX : 0 ≤ ξ ^ (8 / 5 : ℝ) := Real.rpow_nonneg hXiPos.le _
  have hLogXiNonneg : 0 ≤ Real.log (2 + ξ) := Real.log_nonneg (by linarith)
  have hApproxZRe : |primePowerSum sh K0 σ ξ - z.re| ≤ 120 * |C1| * ξ ^ (9 / 10 : ℝ) := by
    calc |primePowerSum sh K0 σ ξ - z.re| ≤ C1 * (h + 1) * Real.log (2 + ξ) := hc
      _ ≤ |C1| * (h + 1) * Real.log (2 + ξ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) (by linarith))
            hLogXiNonneg
      _ ≤ |C1| * (2 * h) * (60 * ξ ^ (1 / 20 : ℝ)) := by
          gcongr
          linarith
      _ = 120 * |C1| * ξ ^ (9 / 10 : ℝ) := by
          rw [← e1]
          ring
  have hZReError : |z.re - ξ / Fintype.card G| ≤ ξ ^ (9 / 10 : ℝ) + |integralConstant| * ξ ^ (9 / 10 : ℝ) := by
    have hZReSubEq : z.re - ξ / Fintype.card G = h / 2 / Fintype.card G + J.re := by
      rw [hZRe]
      ring
    have hHalfDivLeH : |h / 2 / Fintype.card G| ≤ h := by
      rw [abs_of_nonneg (by positivity)]
      calc h / 2 / Fintype.card G ≤ h / 2 := div_le_self (by positivity) hG
        _ ≤ h := by linarith
    have hJReBound : |J.re| ≤ |integralConstant| * ξ ^ (9 / 10 : ℝ) := by
      calc |J.re| ≤ ‖J‖ := Complex.abs_re_le_norm J
        _ ≤ integralConstant * ξ ^ (8 / 5 : ℝ) / h := hl
        _ ≤ |integralConstant| * ξ ^ (8 / 5 : ℝ) / h :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self integralConstant) hX) hh.le
        _ = |integralConstant| * ξ ^ (3 / 4 : ℝ) := by rw [mul_div_assoc, e2]
        _ ≤ |integralConstant| * ξ ^ (9 / 10 : ℝ) := mul_le_mul_of_nonneg_left hXiRpowLe (abs_nonneg integralConstant)
    rw [hZReSubEq]
    calc |h / 2 / Fintype.card G + J.re| ≤ |h / 2 / Fintype.card G| + |J.re| := abs_add_le _ _
      _ ≤ ξ ^ (9 / 10 : ℝ) + |integralConstant| * ξ ^ (9 / 10 : ℝ) := add_le_add (hHalfDivLeH.trans hHLeXiRpow) hJReBound
  calc |primePowerSum sh K0 σ ξ - ξ / Fintype.card G|
      ≤ |primePowerSum sh K0 σ ξ - z.re| + |z.re - ξ / Fintype.card G| := abs_sub_le _ _ _
    _ ≤ 120 * |C1| * ξ ^ (9 / 10 : ℝ) + (ξ ^ (9 / 10 : ℝ) + |integralConstant| * ξ ^ (9 / 10 : ℝ)) :=
        add_le_add hApproxZRe hZReError
    _ = (120 * |C1| + |integralConstant| + 1) * ξ ^ (9 / 10 : ℝ) := by ring

end ZetaTheory
