/- Reading edition
Verifies the numerical inequalities needed by a transcendence argument for parameters l ≥
10⁸ and T ≥ l^15. Exponential bounds on auxiliary quantities are combined with an external
assembly step.
-/

module
public import P.Consequences.T.TranscendenceParameterChoiceAssembly
public import P.Consequences.P.PolarizationOfDirectionalDerivatives
public import P.Consequences.A.AuxiliaryFunctionAnalyticity
public import P.Consequences.S.ShiftedHalfPeriodLatticeAvoidance
public import P.Consequences.C.CauchyDerivativeEstimateProof
public import P.Consequences.S.StripInterpolationBoundAssembly
public import P.Consequences.T.TorsionIndexShiftUnderTranslation
public import P.Consequences.B.BilinearCombinationAnalyticBounds
public import P.Consequences.B.BilinearCombinationFactorizationProof
public import P.Consequences.T.TaylorCoefficientFromStripBoundProof
public import P.Consequences.F.FinalCountingInequality
public import P.Consequences.T.TaylorCoefficientSmallnessProof
public import P.Consequences.V.VanishingTorsionCombinationAssembly

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory

open Real FinalCountingInequality

namespace TranscendenceParameterChoice

private lemma power_bounds_of_large_l {l T : ℝ} (hl : 10 ^ 8 ≤ l) (hT : l ^ 15 ≤ T) :
    192 * l ^ 9 ≤ T ∧ 10 ^ 8 * l ≤ T := by
  have h1 : 1 ≤ l := by linarith
  have h6 : (192 : ℝ) ≤ l ^ 6 := by
    calc (192 : ℝ) ≤ (10 ^ 8) ^ 6 := by norm_num
      _ ≤ l ^ 6 := by gcongr
  have hFour : (10 : ℝ) ^ 8 ≤ l ^ 14 := le_trans hl (le_self_pow₀ h1 (by norm_num))
  have h0 : 0 ≤ l := by linarith
  refine ⟨?_, ?_⟩
  · calc 192 * l ^ 9 ≤ l ^ 6 * l ^ 9 := by gcongr
      _ = l ^ 15 := by ring
      _ ≤ T := hT
  · calc 10 ^ 8 * l ≤ l ^ 14 * l := by gcongr
      _ = l ^ 15 := by ring
      _ ≤ T := hT

private lemma T_le_exp {p T : ℕ} {l : ℝ} (hLabelBound : (p : ℝ) ≤ exp (l / 100)) (hTPow5 : T ≤ p ^ 2) :
    (T : ℝ) ≤ exp (l / 50) := by
  calc (T : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hTPow5
    _ ≤ exp (l / 100) ^ 2 := by gcongr
    _ = exp (l / 50) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma exp_add_one_le {x : ℝ} (hx : 0 ≤ x) : exp x + 1 ≤ exp (x + 1) := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 ≤ exp x := Real.one_le_exp hx
  rw [Real.exp_add]
  nlinarith

private lemma auxiliary_le_exp {p N T : ℕ} {l w : ℝ} (hl : 10 ^ 8 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (hLabelBound : (p : ℝ) ≤ exp (l / 100)) (hpBound : N ≤ p ^ 4)
    (hT : l ^ 15 ≤ T) : stripSupBound p N T l w ≤ exp (302 * T) := by
  obtain ⟨-, hLogT⟩ := power_bounds_of_large_l hl hT
  have hFourBound : (p : ℝ) ^ 4 ≤ exp (l / 25) := by
    calc (p : ℝ) ^ 4 ≤ exp (l / 100) ^ 4 := by gcongr
      _ = exp (l / 25) := by rw [← Real.exp_nat_mul]; ring_nf
  have hN : (N : ℝ) ≤ exp (l / 25) := le_trans (by exact_mod_cast hpBound) hFourBound
  have hAux3 : (p : ℝ) / w ≤ exp (l / 50) := by
    rw [div_eq_mul_inv]
    calc (p : ℝ) * w⁻¹ ≤ exp (l / 100) * exp (l / 100) := by gcongr
      _ = exp (l / 50) := by rw [← Real.exp_add]; ring_nf
  have hTwoDivT : (2 : ℝ) ^ T ≤ exp T := by
    have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ T ≤ exp 1 ^ T := by gcongr
      _ = exp T := by rw [← Real.exp_nat_mul]; ring_nf
  have hQ : 0 ≤ l / 25 + (l / 25 + T + l) + 2 * (2 * (l / 50) + 150 * l * (l ^ 7) ^ 2) := by
    have : 0 ≤ l := by linarith
    positivity
  unfold stripSupBound
  calc (p : ℝ) ^ 4 * (N * 2 ^ T * exp l) * ((p / w) ^ 2 * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 + 1
      ≤ exp (l / 25) * (exp (l / 25) * exp T * exp l) *
          (exp (l / 50) ^ 2 * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 + 1 := by gcongr
    _ = exp (l / 25 + (l / 25 + T + l) + 2 * (2 * (l / 50) + 150 * l * (l ^ 7) ^ 2)) + 1 := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        congr 2
    _ ≤ exp (l / 25 + (l / 25 + T + l) + 2 * (2 * (l / 50) + 150 * l * (l ^ 7) ^ 2) + 1) :=
        exp_add_one_le hQ
    _ ≤ exp (302 * T) := by
        apply Real.exp_le_exp.mpr
        have e : 150 * l * (l ^ 7) ^ 2 = 150 * l ^ 15 := by ring
        rw [e]
        nlinarith

private lemma parameter_bounds2 {l : ℝ} {T : ℕ} (hl : 1 ≤ l) (hT : 3 ≤ (T : ℝ)) :
    (gridSize l T : ℝ) ≤ 3 * T ∧ 2 * (l ^ 2 * T) ≤ gridSize l T * l ^ 7 := by
  have hLowerBound : 0 < l := by linarith
  have hx0 : 0 ≤ l ^ 2 * T / l ^ 7 := by positivity
  have hxScale : l ^ 2 * T / l ^ 7 ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    have : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ hl (by norm_num)
    have hT0 : (0 : ℝ) ≤ T := by linarith
    nlinarith
  have hc := Nat.ceil_lt_add_one hx0
  have hc' := Nat.le_ceil (l ^ 2 * T / l ^ 7)
  unfold gridSize
  push_cast
  refine ⟨by linarith, ?_⟩
  have e : l ^ 2 * T / l ^ 7 * l ^ 7 = l ^ 2 * T := div_mul_cancel₀ _ (by positivity)
  have h7 : 0 ≤ l ^ 7 := by positivity
  nlinarith

private lemma ratio_le_exp_neg {p N T : ℕ} {l w : ℝ} (hl : 10 ^ 8 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (hLabelBound : (p : ℝ) ≤ exp (l / 100)) (hpBound : N ≤ p ^ 4)
    (hT : l ^ 15 ≤ T) : interpolationError2 p N T l w ≤ exp (-(3 / 2 * (l ^ 2 * T))) := by
  obtain ⟨-, hLogT⟩ := power_bounds_of_large_l hl hT
  have hTCube : (3 : ℝ) ≤ T := by nlinarith
  obtain ⟨hn3, hnl⟩ := parameter_bounds2 (by linarith : (1 : ℝ) ≤ l) hTCube
  have hM := auxiliary_le_exp hl hw hwl hLabelBound hpBound hT
  have hMBound : 0 ≤ stripSupBound p N T l w := by unfold stripSupBound; positivity
  have hETBound : (T : ℝ) ≤ exp T := by linarith [Real.add_one_le_exp (T : ℝ)]
  have hExpT2 : (1800 : ℝ) ≤ exp T := by linarith [Real.add_one_le_exp (T : ℝ)]
  have hLogTwo3 : (610 : ℝ) ≤ l ^ 2 := by nlinarith
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hpi : 3 * (2 * (l ^ 2 * T)) ≤ π * gridSize l T * l ^ 7 := by
    have := Real.pi_gt_three
    have h0 : 0 ≤ 2 * (l ^ 2 * T) := by positivity
    nlinarith
  have hnNonneg : (0 : ℝ) ≤ gridSize l T := by positivity
  have t1 : 5 * ((2 * T : ℕ) : ℝ) * (60 * gridSize l T * exp (-(3 * l ^ 2 * T))) ≤
      exp (3 * T - 3 * (l ^ 2 * T)) := by
    push_cast
    calc 5 * (2 * (T : ℝ)) * (60 * gridSize l T * exp (-(3 * l ^ 2 * T)))
        ≤ 5 * (2 * T) * (60 * (3 * T) * exp (-(3 * l ^ 2 * T))) := by gcongr
      _ = 1800 * T * T * exp (-(3 * l ^ 2 * T)) := by ring
      _ ≤ exp T * exp T * exp T * exp (-(3 * l ^ 2 * T)) := by gcongr
      _ = exp (3 * T - 3 * (l ^ 2 * T)) := by simp only [← Real.exp_add]; ring_nf
  have t2 : 5 * ((2 * T : ℕ) : ℝ) * (30 * stripSupBound p N T l w *
      exp (-π * gridSize l T * l ^ 7)) ≤ exp (304 * T - 6 * (l ^ 2 * T)) := by
    push_cast
    have hPowThreeHundred : (300 : ℝ) ≤ exp T := by linarith
    have he : exp (-π * gridSize l T * l ^ 7) ≤ exp (-(6 * (l ^ 2 * T))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc 5 * (2 * (T : ℝ)) * (30 * stripSupBound p N T l w * exp (-π * gridSize l T * l ^ 7))
        = 300 * T * stripSupBound p N T l w * exp (-π * gridSize l T * l ^ 7) := by ring
      _ ≤ exp T * exp T * exp (302 * T) * exp (-(6 * (l ^ 2 * T))) := by gcongr
      _ = exp (304 * T - 6 * (l ^ 2 * T)) := by simp only [← Real.exp_add]; ring_nf
  have hEstimate13 : 4 * stripSupBound p N T l w * exp (-l ^ 2) ^ (2 * T) ≤
      exp (303 * T - 2 * (l ^ 2 * T)) := by
    have h4 : (4 : ℝ) ≤ exp T := by linarith
    calc 4 * stripSupBound p N T l w * exp (-l ^ 2) ^ (2 * T)
        ≤ exp T * exp (302 * T) * exp (-l ^ 2) ^ (2 * T) := by gcongr
      _ = exp (303 * T - 2 * (l ^ 2 * T)) := by
        rw [← Real.exp_nat_mul]; simp only [← Real.exp_add]; push_cast; ring_nf
  have e1 : exp (3 * T - 3 * (l ^ 2 * T)) ≤ exp (304 * T - 2 * (l ^ 2 * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e2 : exp (304 * T - 6 * (l ^ 2 * T)) ≤ exp (304 * T - 2 * (l ^ 2 * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e3 : exp (303 * T - 2 * (l ^ 2 * T)) ≤ exp (304 * T - 2 * (l ^ 2 * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : (3 : ℝ) ≤ exp T := by linarith
  unfold interpolationError2
  calc 5 * ((2 * T : ℕ) : ℝ) * (60 * gridSize l T * exp (-(3 * l ^ 2 * T)) +
        30 * stripSupBound p N T l w * exp (-π * gridSize l T * l ^ 7)) +
        4 * stripSupBound p N T l w * exp (-l ^ 2) ^ (2 * T)
      ≤ 3 * exp (304 * T - 2 * (l ^ 2 * T)) := by rw [mul_add]; linarith
    _ ≤ exp T * exp (304 * T - 2 * (l ^ 2 * T)) := by gcongr
    _ = exp (305 * T - 2 * (l ^ 2 * T)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ exp (-(3 / 2 * (l ^ 2 * T))) := Real.exp_le_exp.mpr (by nlinarith)

private theorem transcendence_inequalities : ParameterChoiceInequalities := by
  intro p N T l w hp hl hw hwl hLabelBound hLogT hTPow5 hpBound
  obtain ⟨hOneNinetyTwo, hlMem3⟩ := power_bounds_of_large_l hl hLogT
  have hETBound := T_le_exp hLabelBound hTPow5
  have hLowerBound : 0 < l := by linarith
  have hTCube : (3 : ℝ) ≤ T := by nlinarith
  have hT0 : (0 : ℝ) < T := by linarith
  obtain ⟨hn3, -⟩ := parameter_bounds2 (by linarith : (1 : ℝ) ≤ l) hTCube
  have hExp : 3 * exp (l / 50) ≤ exp (l ^ 2) := by
    have h3 : (3 : ℝ) ≤ exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc 3 * exp (l / 50) ≤ exp 2 * exp (l / 50) := by gcongr
      _ = exp (2 + l / 50) := (Real.exp_add _ _).symm
      _ ≤ exp (l ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · have hn : (0 : ℝ) < gridSize l T := by unfold gridSize; positivity
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hn (by linarith)
  · rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.add_one_le_exp (l ^ 2)])
  · intro k hk
    have hE := ratio_le_exp_neg hl hw hwl hLabelBound hpBound hLogT
    have hENonneg : 0 ≤ interpolationError2 p N T l w := by
      unfold interpolationError2 stripSupBound; positivity
    have hkLeT : k ≤ T := hk.le
    have hfac : (k.factorial : ℝ) ≤ exp (T * (l / 50)) := by
      have h1 : k.factorial ≤ T ^ T := le_trans (Nat.factorial_le_pow k)
        (le_trans (Nat.pow_le_pow_left hkLeT k) (Nat.pow_le_pow_right (by omega) hkLeT))
      calc (k.factorial : ℝ) ≤ (T : ℝ) ^ T := by exact_mod_cast h1
        _ ≤ exp (l / 50) ^ T := by gcongr
        _ = exp (T * (l / 50)) := by rw [← Real.exp_nat_mul]
    have hEightLPos : (0 : ℝ) < 8 * l := by positivity
    have hσ : exp (-(T : ℝ)) ≤ ((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 := by
      rw [Real.rpow_def_of_pos hEightLPos, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (8 * l) ≤ 8 * l := by
        linarith [Real.log_le_sub_one_of_pos hEightLPos]
      have hAuxBound : 0 ≤ 12 * l * l ^ 7 := by positivity
      have hm : Real.log (8 * l) * (12 * l * l ^ 7) ≤ 8 * l * (12 * l * l ^ 7) := by gcongr
      have e : 8 * l * (12 * l * l ^ 7) = 96 * l ^ 9 := by ring
      push_cast
      nlinarith
    have hR : exp (-(l ^ 2 + l)) ≤ cauchyRadius p T l := by
      unfold cauchyRadius
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      rw [le_div_iff₀ (by positivity)]
      have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hT1 : (T : ℝ) + 1 ≤ exp 1 * exp (l / 50) := by
        nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ l / 50)]
      calc exp (-(l ^ 2 + l)) * (p * (T + 1) * exp (l / 100))
          ≤ exp (-(l ^ 2 + l)) * (exp (l / 100) * (exp 1 * exp (l / 50)) * exp (l / 100)) := by
            gcongr
        _ = exp (-l ^ 2 + (1 + l / 25 - l)) := by simp only [← Real.exp_add]; ring_nf
        _ ≤ exp (-l ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    have hRBound2 : exp (-((l ^ 2 + l) * T)) ≤ cauchyRadius p T l ^ k := by
      have hqLower : exp (-(l ^ 2 + l)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc exp (-((l ^ 2 + l) * T)) = exp (-(l ^ 2 + l)) ^ T := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ exp (-(l ^ 2 + l)) ^ k := pow_le_pow_of_le_one (by positivity) hqLower hkLeT
        _ ≤ cauchyRadius p T l ^ k := by gcongr
    have hpos : 0 < ((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 * cauchyRadius p T l ^ k :=
      lt_of_lt_of_le (by positivity) (mul_le_mul hσ hRBound2 (by positivity) (by positivity))
    rw [div_lt_iff₀ hpos]
    have key : T * (l / 50) - 3 / 2 * (l ^ 2 * T) < -(l ^ 2 * T / 10) - T - (l ^ 2 + l) * T := by
      have h : 0 < 2 / 5 * l ^ 2 - 51 / 50 * l - 1 := by nlinarith
      nlinarith [mul_pos h hT0]
    calc (k.factorial : ℝ) * interpolationError2 p N T l w
        ≤ exp (T * (l / 50)) * exp (-(3 / 2 * (l ^ 2 * T))) :=
          mul_le_mul hfac hE hENonneg (by positivity)
      _ = exp (T * (l / 50) - 3 / 2 * (l ^ 2 * T)) := by rw [← Real.exp_add]; ring_nf
      _ < exp (-(l ^ 2 * T / 10) - T - (l ^ 2 + l) * T) := Real.exp_lt_exp.mpr key
      _ = exp (-(l ^ 2 * T / 10)) * (exp (-(T : ℝ)) * exp (-((l ^ 2 + l) * T))) := by
          simp only [← Real.exp_add]; ring_nf
      _ ≤ exp (-(l ^ 2 * T / 10)) * (((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 * cauchyRadius p T l ^ k) := by
          gcongr

end TranscendenceParameterChoice

theorem parameter_choice_assembly : TranscendenceParameterChoice :=
  transcendence_parameter_choice_holds polarization_directional_vanish aux_function_analyticAt
    shifted_halfPeriod_not_mem_lattice cauchy_derivative_estimate strip_interpolation_assembly translate_shifts_torsion_index
    bilinear_bounds_of_shift factorization_from_lattice_avoidance taylor_coefficient_bound_assembly counting_inequality_holds
    TranscendenceParameterChoice.transcendence_inequalities taylor_smallness_assembly vanishing_combination_assembly

end ArithmeticResults.EllipticTorsionTheory
