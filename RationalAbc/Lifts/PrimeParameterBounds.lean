import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.NNReal.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Prime parameter bounds for the lift family

Reading edition of Alpöge–Anonymous–Claude, MIT Project 11,
`P.M30647`, lines 9–110.

The scale parameters are real numbers, and the order, accuracy and prime
parameter are natural numbers. The four scale estimates from lines 40–47
appear as explicit hypotheses, and the combined theorem states the concrete
numerical estimates directly so this module stands independently of the
ambient prime-selection predicates.
-/

open scoped NNReal

noncomputable section

namespace RationalAbcReading.Lifts

/-! ## Elementary entropy estimates -/

/-- The logarithm of four is at most two. -/
private theorem log_four_le_two : Real.log 4 ≤ 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
  linarith

/-- A logarithmic estimate obtained from the tangent bound at one. -/
private theorem neg_two_mul_log_le {x : ℝ} (hx : 0 < x) :
    -2 * x * Real.log x ≤ 2 * x + 1 / 2 := by
  have hpos : 0 < 4 * x := by positivity
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hx.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
  rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hmul
  nlinarith only [hmul, mul_le_mul_of_nonneg_left log_four_le_two hx.le]

/-- The complementary entropy term is at most the original probability. -/
private theorem complementary_entropy_le {q : ℝ} (hq : q < 1) :
    -(1 - q) * Real.log (1 - q) ≤ q := by
  have hpos : 0 < 1 - q := sub_pos.mpr hq
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
  rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hmul
  nlinarith only [hmul]

/-- The binary entropy is at most the square root of the probability
on the small-probability interval used in the scale estimate.

The proof uses `log y ≤ y - 1` twice. The first application controls
the logarithm of the square root. The second controls the complementary
entropy term. -/
theorem binEntropy_le_sqrt {q : ℝ} (hq₀ : 0 ≤ q) (hq : q ≤ 1 / 64) :
    Real.binEntropy q ≤ Real.sqrt q := by
  rcases hq₀.eq_or_lt with hzero | hpos
  · subst q
    simp [Real.binEntropy, Real.negMulLog]
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hpos
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hpos.le
  have hs' : Real.sqrt q ≤ 1 / 8 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hlog : Real.log q = 2 * Real.log (Real.sqrt q) := by
    calc
      Real.log q = Real.log (Real.sqrt q ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt q) := by
        rw [Real.log_pow]
        norm_num
  have hfirst : -q * Real.log q ≤ 2 * q + Real.sqrt q / 2 := by
    have hmul :=
      mul_le_mul_of_nonneg_left (neg_two_mul_log_le hs) hs.le
    calc
      -q * Real.log q =
          -q * (2 * Real.log (Real.sqrt q)) := by rw [hlog]
      _ = -(Real.sqrt q ^ 2) * (2 * Real.log (Real.sqrt q)) := by
        rw [hsq]
      _ = Real.sqrt q * (-2 * Real.sqrt q * Real.log (Real.sqrt q)) := by
        ring
      _ ≤ Real.sqrt q * (2 * Real.sqrt q + 1 / 2) := hmul
      _ = 2 * Real.sqrt q ^ 2 + Real.sqrt q / 2 := by ring
      _ = 2 * q + Real.sqrt q / 2 := by rw [hsq]
  have hsecond := complementary_entropy_le (q := q) (by linarith)
  have hsmall : 3 * q ≤ Real.sqrt q / 2 := by
    nlinarith only [hsq, hs.le, mul_le_mul_of_nonneg_left hs' hs.le]
  have hexpand :
      Real.binEntropy q =
        -q * Real.log q + -(1 - q) * Real.log (1 - q) := by
    simp [Real.binEntropy, Real.negMulLog, one_div, Real.log_inv] <;> ring
  rw [hexpand]
  linarith only [hfirst, hsecond, hsmall]

/-! ## Scale and prime estimates -/

-- MIT Project 11 · P.M30647 · lines 9–15
/-- The lower endpoint of the prime interval forces `p ≥ 7`.
The proof also retains the scale bound and the width conditions. -/
theorem prime_ge_seven_of_scale {p : ℕ} {η lam J : ℝ}
    (hη₀ : 0 < η) (hη : η < 1 / 4) (hlam : 2 ≤ lam)
    (hscale : 768 * lam ^ 2 ≤ J) (hp : J ^ 10 ≤ (p : ℝ)) :
    7 ≤ p ∧ 0 < η ∧ η < 1 / 4 ∧ 2 ≤ lam ∧
      768 * lam ^ 2 ≤ (p : ℝ) := by
  have hJ : 1 ≤ J := by nlinarith
  have hJp : J ≤ (p : ℝ) :=
    (le_self_pow₀ hJ (by norm_num : (10 : ℕ) ≠ 0)).trans hp
  refine ⟨?_, hη₀, hη, hlam, hscale.trans hJp⟩
  exact_mod_cast (show (7 : ℝ) ≤ (p : ℝ) by nlinarith)

/-- The scale hypotheses place the entropy argument in the interval
where `binEntropy_le_sqrt` applies. -/
private theorem entropy_argument_le {J : ℝ} (hJ : 8 ≤ J) :
    2 * J⁻¹ ^ 3 ≤ 1 / 64 := by
  have hJ₀ : 0 < J := by linarith
  have hx₀ : 0 ≤ J⁻¹ := inv_nonneg.mpr hJ₀.le
  have hx : J⁻¹ ≤ 1 / 8 := by
    rw [← one_div, div_le_div_iff₀ hJ₀ (by norm_num : (0 : ℝ) < 8)]
    linarith
  have hc := pow_le_pow_left₀ hx₀ hx 3
  linarith

-- MIT Project 11 · P.M30647 · lines 16–35
/-- The entropy contribution at scale `J` is small enough to absorb
the factor `16 * lam`. -/
theorem entropy_scale_bound {lam J : ℝ}
    (hlam : 2 ≤ lam) (hscale : 768 * lam ^ 2 ≤ J) :
    16 * lam *
      Real.sqrt (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) ≤ 1 := by
  have hJ₀ : 0 < J := by nlinarith
  have hJ₈ : 8 ≤ J := by nlinarith
  have hx₀ : 0 ≤ J⁻¹ := inv_nonneg.mpr hJ₀.le
  have hx : 2 * J⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hJ₀]
    linarith
  have hq₀ : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hq := entropy_argument_le hJ₈
  have hH := binEntropy_le_sqrt hq₀ hq
  have hsq : Real.sqrt (2 * J⁻¹ ^ 3) ≤ J⁻¹ := by
    refine Real.sqrt_le_iff.2 ⟨hx₀, ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg J⁻¹)]
  have hxJ : J⁻¹ * J = 1 := inv_mul_cancel₀ hJ₀.ne'
  have hterm : 2 * J⁻¹ ^ 3 * J = 2 * J⁻¹ ^ 2 := by
    calc
      2 * J⁻¹ ^ 3 * J = 2 * J⁻¹ ^ 2 * (J⁻¹ * J) := by ring
      _ = 2 * J⁻¹ ^ 2 := by rw [hxJ, mul_one]
  have hy :
      Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J ≤ 3 * J⁻¹ := by
    rw [hterm]
    nlinarith only [hH, hsq, hx₀, mul_le_mul_of_nonneg_right hx hx₀]
  have hy₀ :
      0 ≤ Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J := by
    exact add_nonneg
      (Real.binEntropy_nonneg hq₀ (by linarith)) (by positivity)
  have hscaled : 768 * lam ^ 2 * J⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hJ₀]
    exact hscale
  have hlam₀ : 0 ≤ lam := by linarith
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy₀]
  nlinarith only [hscaled, mul_le_mul_of_nonneg_left hy (sq_nonneg lam)]

/-! ## Step parameters -/

-- MIT Project 11 · P.M30647 · lines 53–54
/-- The nonnegative amplitude used to define the step width. -/
def stepAmplitude (n a : ℕ) (t : ℝ) : ℝ≥0 :=
  (8 * (n : ℝ) * t ^ (2 * a)).toNNReal

-- MIT Project 11 · P.M30647 · lines 59–62
/-- The basic error is the inverse square of the scale. -/
def primeStepError (t : ℝ) : ℝ :=
  t⁻¹ ^ 2

-- MIT Project 11 · P.M30647 · lines 49–62
/-- The step width adds the amplitude correction to the basic error. -/
def primeStepWidth (n a : ℕ) (t : ℝ) : ℝ :=
  primeStepError t + 2 / (stepAmplitude n a t : ℝ)

/-- The real coercion of the amplitude preserves its defining value. -/
theorem stepAmplitude_coe {n a : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (stepAmplitude n a t : ℝ) = 8 * (n : ℝ) * t ^ (2 * a) := by
  unfold stepAmplitude
  exact Real.coe_toNNReal _ (by positivity)

/-- The basic error is positive and at most one sixteenth. -/
theorem primeStepError_bounds {t : ℝ} (ht : 4 ≤ t) :
    0 < primeStepError t ∧ primeStepError t ≤ 1 / 16 := by
  have ht₀ : 0 < t := by linarith
  have ht₂ : 16 ≤ t ^ 2 := by nlinarith
  have he : primeStepError t = (t ^ 2)⁻¹ := by
    rw [primeStepError, inv_pow]
  rw [he]
  refine ⟨by positivity, ?_⟩
  rw [← one_div, div_le_div_iff₀ (by positivity : 0 < t ^ 2)
    (by norm_num : (0 : ℝ) < 16)]
  linarith

-- MIT Project 11 · P.M30647 · lines 48–63
/-- The amplitude is at least `8 * t ^ 2`. Its contribution is at
most `1 / 64`. Together with the basic error, this gives a positive
step width strictly below `1 / 4`. -/
theorem step_width_bounds {n a : ℕ} {t : ℝ}
    (hn : 1 ≤ n) (ha : 1 ≤ a) (ht : 4 ≤ t) :
    0 < primeStepWidth n a t ∧ primeStepWidth n a t < 1 / 4 := by
  have ht₁ : 1 ≤ t := by linarith
  have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : t ^ 2 ≤ t ^ (2 * a) :=
    pow_le_pow_right₀ ht₁ (by omega)
  have hcoe := stepAmplitude_coe (n := n) (a := a)
    (show 0 ≤ t by linarith)
  have ht₂ : 16 ≤ t ^ 2 := by nlinarith
  have hA : 8 * t ^ 2 ≤ (stepAmplitude n a t : ℝ) := by
    rw [hcoe]
    have hpow₀ : 0 ≤ t ^ (2 * a) := (sq_nonneg t).trans hpow
    nlinarith only [hpow, mul_le_mul_of_nonneg_right hn₁ hpow₀]
  have hA₀ : 0 < (stepAmplitude n a t : ℝ) := by linarith
  have hq : 2 / (stepAmplitude n a t : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ hA₀]
    linarith
  obtain ⟨he₀, he⟩ := primeStepError_bounds ht
  unfold primeStepWidth
  exact ⟨add_pos he₀ (div_pos two_pos hA₀), by linarith⟩

/-! ## Radius identities and inequalities -/

-- MIT Project 11 · P.M30647 · lines 79–81
/-- The first radius associated with a width and a scale. -/
def primeTheta (η lam : ℝ) : ℝ≥0 :=
  (lam * (2 - η / 2)).toNNReal

-- MIT Project 11 · P.M30647 · lines 82–83
/-- The second radius associated with a width and a scale. -/
def primeRadius (η lam : ℝ) : ℝ≥0 :=
  (lam * (1 + η / 2)).toNNReal

-- MIT Project 11 · P.M30647 · lines 79–92
/-- The two radii sum to three times the scale. Both lie between
the scale and twice the scale, in the indicated order. -/
theorem prime_radius_bounds {η lam : ℝ}
    (hη₀ : 0 < η) (hη : η < 1 / 4) (hlam : 2 ≤ lam) :
    primeTheta η lam + primeRadius η lam = 3 * lam.toNNReal ∧
      lam.toNNReal ≤ primeRadius η lam ∧
      primeRadius η lam ≤ primeTheta η lam ∧
      primeTheta η lam ≤ 2 * lam.toNNReal := by
  have hlam₀ : 0 ≤ lam := by linarith
  have hcoe : (lam.toNNReal : ℝ) = lam :=
    Real.coe_toNNReal _ hlam₀
  have hθ : (primeTheta η lam : ℝ) = lam * (2 - η / 2) := by
    unfold primeTheta
    exact Real.coe_toNNReal _ (mul_nonneg hlam₀ (by linarith))
  have hR : (primeRadius η lam : ℝ) = lam * (1 + η / 2) := by
    unfold primeRadius
    exact Real.coe_toNNReal _ (mul_nonneg hlam₀ (by linarith))
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, hcoe]
    push_cast
    ring
  · rw [← NNReal.coe_le_coe, hcoe, hR]
    nlinarith
  · rw [← NNReal.coe_le_coe, hR, hθ]
    nlinarith
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, hθ, hcoe]
    push_cast
    nlinarith

/-! ## Logarithmic and power bounds -/

-- MIT Project 11 · P.M30647 · lines 93–100
/-- The upper endpoint of the prime interval gives the logarithmic
bound required at order `n`. -/
theorem prime_log_bound {n p : ℕ} {t J : ℝ}
    (ht : 11 * (n : ℝ) + 4 ≤ t) (hJ : 1 ≤ J)
    (hlog : Real.log J ≤ t)
    (hp₁ : J ^ 10 ≤ (p : ℝ)) (hp₂ : (p : ℝ) ≤ 2 * J ^ 10) :
    (n : ℝ) * Real.log (p : ℝ) ≤ t ^ 2 := by
  have hJ₀ : 0 < J := by linarith
  have hp₀ : 0 < (p : ℝ) := by
    linarith [one_le_pow₀ (n := 10) hJ]
  have hlog₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlogp : Real.log (p : ℝ) ≤ 1 + 10 * t := by
    calc
      Real.log (p : ℝ) ≤ Real.log (2 * J ^ 10) :=
        Real.log_le_log hp₀ hp₂
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
      _ ≤ 1 + 10 * t := by linarith
  have hn₀ : 0 ≤ (n : ℝ) := by positivity
  have ht₀ : 0 ≤ t := by linarith
  calc
    (n : ℝ) * Real.log (p : ℝ) ≤ (n : ℝ) * (1 + 10 * t) :=
      mul_le_mul_of_nonneg_left hlogp hn₀
    _ ≤ t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right ht ht₀,
        mul_nonneg hn₀ ht₀]

-- MIT Project 11 · P.M30647 · lines 102–109
/-- The prime power fits below the prescribed base with the additive
allowance of two. -/
theorem prime_power_bound {n p : ℕ} {J base : ℝ}
    (hJ : 1 ≤ J) (hp₂ : (p : ℝ) ≤ 2 * J ^ 10)
    (hbase : (2 * J ^ 10) ^ (n + 3) * J ^ 20 ≤ base) :
    (p : ℝ) ^ n ≤ base + 2 := by
  have hupper : 1 ≤ 2 * J ^ 10 := by
    linarith [one_le_pow₀ (n := 10) hJ]
  calc
    (p : ℝ) ^ n ≤ (2 * J ^ 10) ^ n :=
      pow_le_pow_left₀ (by positivity) hp₂ n
    _ ≤ (2 * J ^ 10) ^ (n + 3) :=
      pow_le_pow_right₀ hupper (by omega)
    _ ≤ (2 * J ^ 10) ^ (n + 3) * J ^ 20 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ)
    _ ≤ base := hbase
    _ ≤ base + 2 := by linarith

/-! ## Combined prime parameter estimates -/

-- MIT Project 11 · P.M30647 · lines 40–47 and 65–110
/-- Concrete prime parameter bounds.

The hypotheses `ht`, `htlam`, `hscale`, and `hbase` are the four
numerical scale estimates of lines 40–47. The hypothesis `hlog`
supplies the logarithmic scale condition used at line 98.

The conclusion collects the prime lower bound, radius identity,
radius inequalities, logarithmic bounds, entropy estimate, both
width conditions, and the final prime-power estimate.

Primality is unnecessary for these numerical inequalities. They
hold for every natural number in the specified closed interval. -/
theorem prime_parameter_bounds {n a p : ℕ} {t lam J base : ℝ}
    (hn : 1 ≤ n) (ha : 1 ≤ a)
    (ht : 11 * (n : ℝ) + 4 ≤ t)
    (htlam : t ^ 2 ≤ lam)
    (hscale : 768 * lam ^ 2 ≤ J)
    (hbase : (2 * J ^ 10) ^ (n + 3) * J ^ 20 ≤ base)
    (hlog : Real.log J ≤ t)
    (hp₁ : J ^ 10 ≤ (p : ℝ))
    (hp₂ : (p : ℝ) ≤ 2 * J ^ 10) :
    let η := primeStepWidth n a t
    let ε := primeStepError t
    let θ := primeTheta η lam
    let R := primeRadius η lam
    (7 ≤ p ∧
      θ + R = 3 * lam.toNNReal ∧
      (lam.toNNReal ≤ R ∧ R ≤ θ ∧ θ ≤ 2 * lam.toNNReal) ∧
      ((n : ℝ) * Real.log (p : ℝ) ≤ t ^ 2 ∧
        4 ≤ t ∧ t ^ 2 ≤ lam) ∧
      16 * lam *
        Real.sqrt (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) ≤ 1) ∧
    (7 ≤ p ∧ 0 < ε ∧ ε < 1 / 4 ∧ 2 ≤ lam ∧
      768 * lam ^ 2 ≤ (p : ℝ)) ∧
    (7 ≤ p ∧ 0 < η ∧ η < 1 / 4 ∧ 2 ≤ lam ∧
      768 * lam ^ 2 ≤ (p : ℝ)) ∧
    (p : ℝ) ^ n ≤ base + 2 := by
  dsimp only
  have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht₄ : 4 ≤ t := by linarith
  have hlam : 2 ≤ lam := by nlinarith
  have hJ : 1 ≤ J := by nlinarith
  obtain ⟨hη₀, hη⟩ := step_width_bounds hn ha ht₄
  obtain ⟨hε₀, hε₁⟩ := primeStepError_bounds ht₄
  have hε : primeStepError t < 1 / 4 := by linarith
  have hwidth :=
    prime_ge_seven_of_scale hη₀ hη hlam hscale hp₁
  have herror :=
    prime_ge_seven_of_scale hε₀ hε hlam hscale hp₁
  obtain ⟨hsum, hR, hRθ, hθ⟩ :=
    prime_radius_bounds hη₀ hη hlam
  exact
    ⟨⟨hwidth.1,
      hsum,
      ⟨hR, hRθ, hθ⟩,
      ⟨prime_log_bound ht hJ hlog hp₁ hp₂, ht₄, htlam⟩,
      entropy_scale_bound hlam hscale⟩,
      herror,
      hwidth,
      prime_power_bound hJ hp₂ hbase⟩

end RationalAbcReading.Lifts

end
