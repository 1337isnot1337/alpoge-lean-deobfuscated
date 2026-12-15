/- Reading edition
Combines logarithmic and exponential estimates to choose approximation parameters and
bound the accumulated error by one quarter.
-/

import P.NumberFields.B.BoundedPresentationDuplicateExcerpt

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module ArithmeticCore.NumberFields.TraceDualApproximation

private theorem approximation_scale_bounds (F : Type) [Field F] [NumberField F] :
    (2 : ℝ) ≤ dual_core_variant F ∧ 1 ≤ logApproximationScale F ∧ (finrank ℚ F : ℝ) ≤ Real.exp (logApproximationScale F) ∧
      idealApproximationConstant F ≤ Real.exp (logApproximationScale F) ∧ (1 : ℝ) ≤
          ⌈8 * dual_core_variant F * finrank ℚ F * idealApproximationConstant F⌉₊ ∧
      2 * (⌈8 * dual_core_variant F * finrank ℚ F * idealApproximationConstant F⌉₊ : ℝ) ≤ Real.exp (3 * logApproximationScale F) := by
  have hBasicBound : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hEAux5 : (dual_core_variant F : ℝ) = Nat.clog 2 (finrank ℚ F) + 2 := by simp [dual_core_variant]
  have hCLogBound : (Nat.clog 2 (finrank ℚ F) : ℝ) ≤ finrank ℚ F := by
    exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hLogTwo3 : (2 : ℝ) ≤ dual_core_variant F := by rw [hEAux5]; linarith
                                                        [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F))]
  have hLogBound9 : (dual_core_variant F : ℝ) ≤ 3 * finrank ℚ F := by rw [hEAux5]; linarith
  have hdisc : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have h := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h
  have hFieldConstantLe : 0 ≤ logRootDiscriminant F := by
    unfold logRootDiscriminant
    exact div_nonneg (Real.log_nonneg hdisc) (Nat.cast_nonneg _)
  have hμ : idealApproximationConstant F = 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) := rfl
  have heAux : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hFieldConstantLe
  have hLogEq9 : 2 * (finrank ℚ F : ℝ) ^ 2 ≤ idealApproximationConstant F := by
    rw [hμ]; nlinarith [sq_nonneg (finrank ℚ F : ℝ)]
  have hMuUpper : 2 ≤ idealApproximationConstant F := by nlinarith
  have hExpBound21 : Real.exp (logApproximationScale F) = 3 * idealApproximationConstant F * Real.exp (logRootDiscriminant F) := by
    unfold logApproximationScale
    rw [Real.exp_add, Real.exp_log (by linarith)]
  have h3μ : 3 * idealApproximationConstant F ≤ Real.exp (logApproximationScale F) := by
    rw [hExpBound21]; nlinarith
  have hX1 : 1 ≤ logApproximationScale F := by
    unfold logApproximationScale
    have h6 : 1 ≤ Real.log (3 * idealApproximationConstant F) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      norm_num at this
      linarith
    linarith
  have hFieldAux : (finrank ℚ F : ℝ) ≤ Real.exp (logApproximationScale F) := by nlinarith
  set x : ℝ := 8 * dual_core_variant F * finrank ℚ F * idealApproximationConstant F with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have hg1 : (1 : ℝ) ≤ ⌈x⌉₊ := by
    have : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx0
    exact_mod_cast this
  have hgx : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  refine ⟨hLogTwo3, hX1, hFieldAux, by linarith, hg1, ?_⟩
  have hIneq2 : (3 * idealApproximationConstant F) ^ 3 ≤ Real.exp (3 * logApproximationScale F) := by
    rw [show 3 * logApproximationScale F = (3 : ℕ) * logApproximationScale F by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) h3μ 3
  have hxb : x ≤ 24 * (finrank ℚ F : ℝ) ^ 2 * idealApproximationConstant F := by
    rw [hx]
    have hμ0 : 0 ≤ idealApproximationConstant F := by linarith
    have h1 : (dual_core_variant F : ℝ) * finrank ℚ F ≤ 3 * (finrank ℚ F : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hxUpper3 : x ≤ 12 * idealApproximationConstant F ^ 2 := by nlinarith
  nlinarith

private theorem log_parameter_bounds (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hBasicBound : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 * Real.log (2 * d * ((2 * g) ^ l * g)) + 2 * X + 5 ≤ 16 * l * X ∧
      X + Real.log (2 * ((2 * g) ^ l * g)) ≤ 4 * (16 * l * X) := by
  have hg0 : 0 < g := by linarith
  have hdNonneg : 0 < d := by linarith
  have h2g : Real.log (2 * g) ≤ 3 * X := (Real.log_le_iff_le_exp (by linarith)).2 hg
  have hlg : Real.log g ≤ 3 * X := (Real.log_le_iff_le_exp hg0).2 (by linarith)
  have hLogD : Real.log d ≤ X := (Real.log_le_iff_le_exp hdNonneg).2 hd
  have hLogTwo3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlr : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hPowBound8 : Real.log ((2 * g) ^ l) ≤ l * (3 * X) := by
    rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left h2g (Nat.cast_nonneg _)
  have hG : Real.log ((2 * g) ^ l * g) ≤ l * (3 * X) + 3 * X := by
    rw [Real.log_mul (by positivity) hg0.ne']; linarith
  have h1 : Real.log (2 * d * ((2 * g) ^ l * g)) ≤ 1 + X + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hdNonneg.ne']
    linarith
  have h2 : Real.log (2 * ((2 * g) ^ l * g)) ≤ 1 + (l * (3 * X) + 3 * X) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hLogX2 : 2 * X ≤ l * X := mul_le_mul_of_nonneg_right hlr (by linarith)
  constructor <;> nlinarith

private theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

private theorem exponential_parameter_bounds (l : ℕ) (X d : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hBasicBound : 1 ≤ d)
    (hd : d ≤ Real.exp X) :
    Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) ≤ Real.exp (-9 * (16 * l * X)) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) < 1 ∧
      ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2 / Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) ≤
        Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      8 * d ^ 2 ≤ Real.exp (10 ^ 5 * l ^ 2 * X) ∧
      Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (7 * (16 * l * X)))) ≤
        Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) / (5 * d * (16 * l * X) + 1) := by
  have hL : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hXZero : 0 < X := by linarith
  have hLogBound4 : (4 : ℝ) ≤ l ^ 2 := by nlinarith
  have hXLocal : (l : ℝ) * X ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by positivity : (0 : ℝ) ≤ l * X)]
  have hXLe3 : X ≤ l ^ 2 * X / 4 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) hXZero.le]
  have hRankMul2 : (l : ℝ) ≤ l ^ 2 * X / 2 := by
    nlinarith [mul_nonneg (sq_nonneg (l : ℝ)) (by linarith : (0 : ℝ) ≤ X - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ l - 2) (by linarith : (0 : ℝ) ≤ l)]
  have hQFourth : (4 : ℝ) ≤ l ^ 2 * X := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l ^ 2 - 4) (by linarith : (0 : ℝ) ≤ X - 1)]
  have hdNonneg : 0 ≤ d := by linarith
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * l + 3 := by push_cast; ring
  have hDistLe5 : d ^ 2 ≤ Real.exp (2 * X) := by
    calc d ^ 2 ≤ Real.exp X ^ 2 := pow_le_pow_left₀ hdNonneg hd 2
      _ = Real.exp (2 * X) := by rw [← Real.exp_nat_mul]; norm_num
  have hTwoPow4 : (2 : ℝ) ^ (l + 1) ≤ Real.exp (l + 1) := by exact_mod_cast two_pow_le_exp (l + 1)
  have hAuxBound : (8 : ℝ) ≤ Real.exp 3 := by
    have := two_pow_le_exp 3
    norm_num at this ⊢; exact this
  have hC : d ^ 2 * 2 ^ (l + 1) * 8 ≤ Real.exp (2 * X + (l + 1) + 3) := by
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul hDistLe5 hTwoPow4 (by positivity) (Real.exp_pos _).le) hAuxBound (by norm_num)
      (by positivity)
  have hCardAux : Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp ((5 * l + 3) * (200 * l * X)) := by
    rw [← Real.exp_nat_mul, hr]
  have hExpSumBound : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))
      ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) := by
    rw [hCardAux]
    have h1 : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp ((5 * l + 3) * (200 * l * X)) ≤
        Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) := by
      rw [Real.exp_add (2 * X + (l + 1) + 3)]
      exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    have h2 : (1 : ℝ) ≤ Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X)) :=
      Real.one_le_exp (by positivity)
    rw [Real.exp_add _ 1]
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans h2)
    linarith
  refine ⟨Real.exp_le_exp.2 (by nlinarith), ?_, ?_, ?_, ?_⟩
  · calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (2 * X + (l + 1) + 3 + (5 * l + 3) * (200 * l * X) + 1) :=
          mul_le_mul_of_nonneg_left hExpSumBound (Real.exp_pos _).le
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) + (2 * X + (l + 1) + 3 +
          (5 * l + 3) * (200 * l * X) + 1)) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
      _ = 1 := Real.exp_zero
  · rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have h := two_pow_le_exp (l + 1 + 1 + 3 * l + (l + 1))
    calc ((2 : ℝ) ^ (l + 1 + 1 + 3 * l + (l + 1))) ^ 2
        ≤ Real.exp ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h 2
      _ = Real.exp (2 * (5 * l + 3)) := by rw [← Real.exp_nat_mul, hr]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · calc 8 * d ^ 2 ≤ Real.exp 3 * Real.exp (2 * X) :=
          mul_le_mul hAuxBound hDistLe5 (by positivity) (by positivity)
      _ = Real.exp (3 + 2 * X) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · have hD : 5 * d * (16 * l * X) + 1 ≤ Real.exp (6 + X + l * X) := by
      have h1 : (l : ℝ) * X + 1 ≤ Real.exp (l * X) := Real.add_one_le_exp _
      have h5 : (80 : ℝ) ≤ Real.exp 5 := by
        have he := Real.exp_one_gt_d9
        have hFiveAux : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hFiveAux]
        calc (80 : ℝ) ≤ 2.7 ^ 5 := by norm_num
          _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have hE : Real.exp (6 + X + l * X) =
          Real.exp 1 * (Real.exp 5 * Real.exp X * Real.exp (l * X)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hProdBound : 80 * d * (l * X) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        have hLogX : (l : ℝ) * X ≤ Real.exp (l * X) := by linarith
        exact mul_le_mul (mul_le_mul h5 hd (by positivity) (by positivity)) hLogX (by positivity)
          (by positivity)
      have hBase4 : (1 : ℝ) ≤ Real.exp 5 * Real.exp X * Real.exp (l * X) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.one_le_exp (by positivity)
      rw [hE]
      nlinarith
    have hnum : 8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X))) ≤
        Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) := by
      have h1 : 2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
          Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1) := by
        have ha : (2 : ℝ) ^ (l + 1) ≤ Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) :=
          hTwoPow4.trans (Real.exp_le_exp.2 (by nlinarith))
        have hb : d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (7 * (16 * l * X)) ≤
            Real.exp (2 * X + (l + 1) + 3 + 7 * (16 * l * X)) := by
          rw [Real.exp_add (2 * X + (l + 1) + 3)]
          exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
        rw [Real.exp_add _ 1]
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 := mul_le_mul_of_nonneg_left h3
            (Real.exp_pos (2 * X + (l + 1) + 3 + 7 * (16 * l * X))).le
        linarith
      rw [Real.exp_add (3 + X), Real.exp_add 3 X]
      exact mul_le_mul (mul_le_mul hAuxBound hd hdNonneg (by positivity)) h1 (by positivity) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (8 * d * (2 ^ (l + 1) + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (7 * (16 * l * X)))) * (5 * d * (16 * l * X) + 1)
        ≤ Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
          Real.exp (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) * Real.exp
              (6 + X + l * X) := by
          gcongr
      _ = Real.exp (-(10 ^ 5 * l ^ 2 * X / 2) +
          (3 + X + (2 * X + (l + 1) + 3 + 7 * (16 * l * X) + 1)) +
          (6 + X + l * X)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

private theorem one_add_le_exp_of_le_exp {y E : ℝ} (hy : y ≤ Real.exp E) (hE : 0 ≤ E) :
    1 + y ≤ Real.exp (1 + E) := by
  have h1 : 1 ≤ Real.exp E := Real.one_le_exp hE
  have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith

private theorem total_error_le_quarter (l : ℕ) (X d g : ℝ) (hl : 2 ≤ l) (hX : 1 ≤ X) (hBasicBound : 1 ≤ d)
    (hd : d ≤ Real.exp X) (hg1 : 1 ≤ g) (hg : 2 * g ≤ Real.exp (3 * X)) :
    2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
        (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * 2 ^ (l + 1) * (Real.exp (10 * l * (4 * (16 * l * X))) *
          (1 + (d * (2 * ((2 * g) ^ l * g)) +
        2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * l * X)) + 2)) *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
        (2 * ((2 * g) ^ l * g)) * (Real.exp (-(10 ^ 5 * l ^ 2 * X / 2)) *
            (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
          Real.exp (200 * l * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) +
      d * Real.exp (-(10 ^ 5 * l ^ 2 * X / 4)) * Real.exp (10 * l * (4 * (16 * l * X))) ≤
          1 / 4 := by
  set L : ℝ := (l : ℝ) with hLDef
  have hL : (2 : ℝ) ≤ L := by rw [hLDef]; exact_mod_cast hl
  set Q : ℝ := L ^ 2 * X with hQ
  have hLBound : (0 : ℝ) ≤ L := by linarith
  have hXZero : (0 : ℝ) ≤ X := by linarith
  have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have hXLocal : L * X ≤ Q / 2 := by
    have := mul_nonneg (mul_nonneg hLBound hXZero) (by linarith : (0 : ℝ) ≤ L - 2)
    rw [hQ]; nlinarith
  have hXLe3 : X ≤ Q / 4 := by
    have := mul_nonneg hXZero (by linarith : (0 : ℝ) ≤ L ^ 2 - 4)
    rw [hQ]; nlinarith
  have hRankMul2 : L ≤ L * X := by nlinarith
  have hQFourth : 4 ≤ Q := by rw [hQ]; nlinarith
  have hTwoLeExpOne : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hr : ((l + 1 + 1 + 3 * l + (l + 1) : ℕ) : ℝ) = 5 * L + 3 := by push_cast; ring
  have hCardAux : Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) =
      Real.exp (1000 * Q + 600 * (L * X)) := by
    rw [← Real.exp_nat_mul, hr]; congr 1; ring
  have h2p : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Real.exp n := two_pow_le_exp
  have hDistLe5 : d ^ 2 ≤ Real.exp (2 * X) := by
    rw [show 2 * X = X + X by ring, Real.exp_add, sq]
    exact mul_le_mul hd hd (by linarith) (Real.exp_pos _).le
  have hAuxBound : (8 : ℝ) ≤ Real.exp 3 := by
    have := h2p 3; norm_num at this; exact this
  have hB1 : 1 + d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤
      Real.exp (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))) := by
    refine one_add_le_exp_of_le_exp ?_ (by positivity)
    rw [hCardAux]
    have h3 := h2p (l + 1)
    push_cast at h3
    calc d ^ 2 * 2 ^ (l + 1) * 8 * Real.exp (1000 * Q + 600 * (L * X))
        ≤ Real.exp (2 * X) * Real.exp (L + 1) * Real.exp 3 * Real.exp
            (1000 * Q + 600 * (L * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]
  have hA2 : Real.exp (4 * (16 * L * X)) + 2 ≤ Real.exp (2 + 64 * (L * X)) := by
    have h1 : 1 ≤ Real.exp (64 * (L * X)) := Real.one_le_exp (by positivity)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (64 * (L * X))).le
    rw [Real.exp_add, show 4 * (16 * L * X) = 64 * (L * X) by ring]
    linarith
  have hg' : g ≤ Real.exp (3 * X) := by linarith
  have hG : 2 * ((2 * g) ^ l * g) ≤ Real.exp (1 + 3 * X * (L + 1)) := by
    have h1 : (2 * g) ^ l ≤ Real.exp (3 * X) ^ l := by gcongr
    rw [← Real.exp_nat_mul] at h1
    calc 2 * ((2 * g) ^ l * g) ≤ Real.exp 1 * (Real.exp (L * (3 * X)) * Real.exp (3 * X)) := by
          gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have hThreeBound2 : (2 : ℝ) ^ (3 * l) ≤ Real.exp (3 * L) := by
    have := h2p (3 * l); push_cast at this; exact this
  have hll : (2 : ℝ) ^ l ≤ Real.exp L := h2p l
  have hLamBound2 : (2 : ℝ) ^ (l + 1) ≤ Real.exp (L + 1) := by
    have := h2p (l + 1); push_cast at this; exact this
  have hExpEq4 : Real.exp (10 * L * (4 * (16 * L * X))) = Real.exp (640 * Q) := by congr 1; ring
  have hBounds2 : 1 + (d * (2 * ((2 * g) ^ l * g)) + 2 ^ (3 * l) *
      (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))) ≤ Real.exp (2 + 2000 * Q) := by
    have hE : Real.exp (1335 * Q + 2) ≤ Real.exp (2000 * Q) := Real.exp_le_exp.2 (by linarith)
    have hu : d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp (2000 * Q) := by
      calc d * (2 * ((2 * g) ^ l * g)) ≤ Real.exp X * Real.exp (1 + 3 * X * (L + 1)) := by gcongr
        _ = Real.exp (X + (1 + 3 * X * (L + 1))) := by simp only [Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have hWitness : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)) ≤ Real.exp (2000 * Q) := by
      rw [hCardAux]
      calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
            Real.exp (1000 * Q + 600 * (L * X)) := by gcongr
        _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) + (1000 * Q + 600 * (L * X))) := by
            simp only [← Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have h1 : 1 ≤ Real.exp (2000 * Q) := Real.one_le_exp (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2000 * Q)).le
    rw [Real.exp_add]
    linarith
  have hExpNeg : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, show (1 : ℝ) / 16 = (16)⁻¹ by norm_num]
    gcongr
    have := h2p 4; norm_num at this; linarith
  have hQBound : Real.exp (-(10 ^ 5 * L ^ 2 * X / 2)) = Real.exp (-(50000 * Q)) := by congr 1; ring
  have hQLe16 : Real.exp (-(10 ^ 5 * L ^ 2 * X / 4)) = Real.exp (-(25000 * Q)) := by congr 1; ring
  rw [hQBound, hQLe16, hExpEq4]
  have hT1 : 2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
      (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp (3 * L) * (Real.exp L * Real.exp (2 + 64 * (L * X))) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (3 * L + (L + (2 + 64 * (L * X))) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := hExpNeg
  have hUpperBound : d * 2 ^ (l + 1) * (Real.exp (640 * Q) * (1 + (d * (2 * ((2 * g) ^ l * g)) +
      2 ^ (3 * l) * (2 ^ l * (Real.exp (4 * (16 * L * X)) + 2)) *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1))))) * 2 ^ (l + 1) *
      (2 * ((2 * g) ^ l * g)) * (Real.exp (-(50000 * Q)) * (1 + d ^ 2 * 2 ^ (l + 1) * 8 *
        Real.exp (200 * L * X) ^ (l + 1 + 1 + 3 * l + (l + 1)))) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (L + 1) * (Real.exp (640 * Q) * Real.exp (2 + 2000 * Q)) *
          Real.exp (L + 1) * Real.exp (1 + 3 * X * (L + 1)) *
          (Real.exp (-(50000 * Q)) * Real.exp
              (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X))))) := by
          gcongr
      _ = Real.exp (X + (L + 1) + (640 * Q + (2 + 2000 * Q)) + (L + 1) + (1 + 3 * X * (L + 1)) +
          (-(50000 * Q) + (1 + (2 * X + (L + 1) + 3 + (1000 * Q + 600 * (L * X)))))) := by
          simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := hExpNeg
  have hTCube : d * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) ≤ 1 / 16 := by
    calc _ ≤ Real.exp X * Real.exp (-(25000 * Q)) * Real.exp (640 * Q) := by gcongr
      _ = Real.exp (X + -(25000 * Q) + 640 * Q) := by simp only [← Real.exp_add]
      _ ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := hExpNeg
  linarith

theorem parameter_choice_assembly2 : boundedPresentationReduction := by
  intro exists_weighted_scale hSqrtBound2 hCD truncatedSupportFiber supportFiberLimit hKC F _ _
  classical
  obtain ⟨hLogTwo3, hX1, hFieldAux, hMuX, hg1, hg3⟩ := approximation_scale_bounds F
  set l := dual_core_variant F with hl
  set X := logApproximationScale F with hX
  set d := finrank ℚ F with hd
  set g : ℕ := ⌈8 * dual_core_variant F * finrank ℚ F * idealApproximationConstant F⌉₊ with hg
  obtain ⟨sc, c, hFourK, hfr, hwt⟩ := exists_weighted_scale F g (Nat.le_ceil _)
  set G : ℝ := (2 * (g : ℝ)) ^ l * g with hG
  have hGOne : 1 ≤ G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hg1
  have hGNonneg : 0 < G := by linarith
  obtain ⟨hBridge, b', hb, hb'⟩ := hfr
  have hc : ∀ i J, |(c i J : ℝ)| ≤ 2 * G := by
    intro i J
    have h1 := hwt i J
    have h2 : 1 ≤ Real.exp (Real.log (2 * g) * J.card) :=
      Real.one_le_exp (mul_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _))
    nlinarith [abs_nonneg (c i J : ℝ)]
  set D : ℝ := 16 * l * X with hD
  set A : ℝ := 4 * D with hA
  set Λ : ℝ := 10 ^ 5 * l ^ 2 * X with hΛ
  set errorBound3 : ℝ := Real.exp (-(Λ / 2)) with hEpsSmall4
  set hEpsC : ℝ := Real.exp (-(Λ / 4)) with hEvalC
  set epsAux2 : ℝ := hEpsC / (5 * d * D + 1) with hEpsSpec3
  have hD0 : 0 < D := by positivity
  have hlAux4 : 2 ≤ l := by exact_mod_cast hLogTwo3
  have hBasicBound : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  obtain ⟨hAXSpec, hAXNondeg2⟩ := log_parameter_bounds l X d g hlAux4 hX1 hBasicBound hFieldAux hg1 hg3
  obtain ⟨hLambdaBase2, hUpper, hLambdaLower, hPowLeLambda, hLambdaSpec⟩ := exponential_parameter_bounds l X d hlAux4 hX1 hBasicBound hFieldAux
  have hDiffBound2 := total_error_le_quarter l X d g hlAux4 hX1 hBasicBound hFieldAux hg1 hg3
  obtain ⟨s', hsHeightBound, hs'⟩ := hSqrtBound2 F (fun i => value2 sc (c i)) G D hEpsC hGOne ⟨hBridge, b', hb, hb'⟩ hAXSpec
    (Real.exp_pos _) hLambdaBase2
  let S : Set F := {h | hasIntegralTracePairings (fun i => value2 sc (c i)) h ∧
    nearTraceDual (fun i => value2 sc (c i)) ((s' : F) * h) epsAux2}
  have hEpsAuxPos : 0 < epsAux2 := by positivity
  obtain ⟨a, ha0, hDegAux, haS⟩ := hCD F S D hEpsC
      (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * d * G by
      nlinarith [show (1 : ℝ) ≤ d by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)])])
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ Λ from by positivity])) (by
    intro t ht hcard
    obtain ⟨h1, h2⟩ := approx_finset_sum (s' : F) epsAux2 t fun x hx => ht hx
    refine hs' _ h1 (approx_mono3 h2 ?_)
    rw [hEpsSpec3, mul_div_assoc']
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le)
  have hHouseLeExp : house ((a : 𝓞 F) : F) ≤ Real.exp A := hDegAux.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨atomEval, htf, hSupportSpec⟩ := truncatedSupportFiber F a A ha0 hHouseLeExp
  have hAX : logApproximationScale F + Real.log (2 * G) ≤ A := hAXNondeg2
  obtain ⟨invLambdaPow, hti, hTAux15⟩ := supportFiberLimit F (fun i => value2 sc (c i)) G a A hGOne
      ⟨hBridge, b', hb, hb'⟩ ha0 hHouseLeExp hAX
  let s : Fin (l + 1 + 1 + 3 * l + (l + 1)) → 𝓞 F :=
    Fin.append (Fin.append (Fin.append sc (fun _ : Fin 1 => s')) atomEval) invLambdaPow
  let e₁ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    ((Fin.castAddEmb 1).trans (Fin.castAddEmb (3 * l))).trans (Fin.castAddEmb (l + 1))
  let k₂ : Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    Fin.castAdd (l + 1) (Fin.castAdd (3 * l) (Fin.natAdd (l + 1) (0 : Fin 1)))
  let e₃ : Fin (3 * l) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) :=
    (Fin.natAddEmb (l + 1 + 1) (m := 3 * l)).trans (Fin.castAddEmb (l + 1))
  let e₄ : Fin (l + 1) ↪ Fin (l + 1 + 1 + 3 * l + (l + 1)) := Fin.natAddEmb (l + 1 + 1 + 3 * l)
  have hScaleRestrict : ∀ j, s (e₁ j) = sc j := fun j => by simp [s, e₁]
  have hsk : s k₂ = s' := by simp [s, k₂]
  have hSupportRestrict : ∀ j, s (e₃ j) = atomEval j := fun j => by simp [s, e₃]
  have hInvPowRestrict : ∀ j, s (e₄ j) = invLambdaPow j := fun j => by simp [s, e₄]
  have hk₂ : ∀ j, e₁ j ≠ k₂ := fun j h => by
    have := congrArg Fin.val h; simp [e₁, k₂] at this; omega
  have hdisj : ∀ i j, e₁ i ≠ e₄ j := fun i j h => by
    have := congrArg Fin.val h; simp [e₁, e₄] at this; omega
  set ResidueBox : ℝ := Real.exp (200 * l * X) with hEntropyB
  have hOneLeScale7 : 1 ≤ ResidueBox := Real.one_le_exp (by positivity)
  have hFormula : ∀ i, house ((s i : 𝓞 F) : F) ≤ ResidueBox := by
    have hLogX2 : 0 ≤ (l : ℝ) * X := by positivity
    have hTwoLe5 : 2 * X ≤ (l : ℝ) * X := mul_le_mul_of_nonneg_right hLogTwo3 (by linarith only [hX1])
    have hFactorEq2 : 3 * X ≤ 200 * (l : ℝ) * X :=
      mul_le_mul_of_nonneg_right (by linarith only [hLogTwo3]) (by linarith only [hX1])
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp only [s, Fin.append_left]
          exact (hFourK i).1.trans (hg3.trans (Real.exp_le_exp.2 hFactorEq2))
        · simp only [s, Fin.append_left, Fin.append_right]
          exact hsHeightBound.trans (Real.exp_le_exp.2 (by simp only [hD]; linarith only [hLogX2]))
      · simp only [s, Fin.append_left, Fin.append_right]
        refine (htf j).trans ?_
        calc idealApproximationConstant F * Real.exp A ≤ Real.exp X * Real.exp A :=
              mul_le_mul_of_nonneg_right hMuX (Real.exp_pos _).le
          _ = Real.exp (X + A) := by rw [Real.exp_add]
          _ ≤ ResidueBox := Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [hTwoLe5, hX1])
    · simp only [s, Fin.append_right]
      exact (hti j).trans (Real.exp_le_exp.2 (by simp only [hA, hD]; linarith only [hLogX2]))
  set C : ℝ := (d : ℝ) ^ 2 * 2 ^ (l + 1) * 8 with hC
  set matrixTracedHeight : ℝ := ResidueBox ^ (l + 1 + 1 + 3 * l + (l + 1)) with hCardAux
  refine ⟨l + 1 + 1 + 3 * l + (l + 1), s, by omega, hFormula, ?_⟩
  have hCNonneg : 0 ≤ C := by positivity
  refine bounded_presentation_of_approx s sc e₁ hScaleRestrict c G hGNonneg hc b' hb hb' errorBound3 C matrixTracedHeight Λ (Real.exp_pos _) hCNonneg
    (house_monomial_le_pow s ResidueBox hOneLeScale7 hFormula) ?_ hUpper hKC hLambdaLower hPowLeLambda
  intro Y ξ η hEta hEtaMem5 hξ
  obtain ⟨h, hBoundAux5, hhUpper2⟩ := exists_trace_approx_of_linear s sc e₁ hScaleRestrict c G hGNonneg hc b' hb hb' Y ξ η hEta hξ
  have hnd := approx_mul_omitted_generator s sc e₁ hScaleRestrict k₂ hk₂ c G hGNonneg hc b' hb hb' hBridge Y ξ η C hEta hCNonneg hξ h hhUpper2
  rw [hsk] at hnd
  have hS : h ∈ S := ⟨hBoundAux5, approx_mono3 hnd (by
    refine le_trans ?_ hLambdaSpec
    have hs0 := house_nonneg ((s' : 𝓞 F) : F)
    exact mul_le_mul hEtaMem5 (by gcongr)
      (mul_nonneg (by positivity) (add_nonneg (by positivity) (mul_nonneg hCNonneg hs0)))
      (Real.exp_pos _).le)⟩
  have hδ := haS h hS
  have hXi : ∀ J, |((Algebra.trace ℚ F (h * (squarefreeMonomialDerivative s ∅ J : 𝓞 F)) : ℚ) : ℝ) - ξ J| ≤
      η * (1 + C * matrixTracedHeight) := by
    intro J
    have h1 := hhUpper2 ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F)
    have h2 := hξ J
    have h3 := house_monomial_le_pow s ResidueBox hOneLeScale7 hFormula J
    calc _ ≤ |((Algebra.trace ℚ F (h * (squarefreeMonomialDerivative s ∅ J : 𝓞 F)) : ℚ) : ℝ) - Y
          ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F)| +
          |Y ((squarefreeMonomialDerivative s ∅ J : 𝓞 F) : F) - ξ J| := abs_sub_le _ _ _
      _ ≤ η * C * matrixTracedHeight + η := by
          exact add_le_add ((abs_sub_comm _ _).le.trans
            (h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hEta hCNonneg))))
                ((abs_sub_comm _ _).le.trans h2)
      _ = η * (1 + C * matrixTracedHeight) := by ring
  refine ⟨h, dual_of_near_integral_trace h fun x => ?_, hhUpper2⟩
  obtain ⟨m, hm⟩ := near_integral_trace_of_bounds s sc e₁ hScaleRestrict atomEval e₃ hSupportRestrict invLambdaPow e₄ hInvPowRestrict hdisj c G hGNonneg hc b'
    hb hBridge h hBoundAux5 ξ (η * (1 + C * matrixTracedHeight)) hXi a hEpsC hδ (2 ^ l * (Real.exp A + 2)) matrixTracedHeight
    (Real.exp (10 * l * A)) hSupportSpec (fun J =>
        (house_monomial_le_pow atomEval ResidueBox hOneLeScale7 (fun j => hSupportRestrict j ▸ hFormula (e₃ j)) J).trans
      (pow_le_pow_right₀ hOneLeScale7 (by omega)))
    hTAux15 x
  refine ⟨m, hm.trans (le_trans ?_ hDiffBound2)⟩
  have hEtaMulLe2 : η * (1 + C * matrixTracedHeight) ≤ errorBound3 * (1 + C * matrixTracedHeight) :=
    mul_le_mul_of_nonneg_right hEtaMem5 (by positivity)
  have hNonneg : 0 ≤ Real.exp A := (Real.exp_pos _).le
  gcongr

end ArithmeticCore.NumberFields
