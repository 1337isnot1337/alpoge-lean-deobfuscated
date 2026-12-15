/- Reading edition
Uses Gaussian tail estimates to prove nonvanishing and normalized pairwise inner product
bounds of 1/p for unary theta components at sufficiently large primes and imaginary parts.
-/

module
public import P.Consequences.U.UnaryThetaCorrelationHypotheses

@[expose] public section

namespace ArithmeticResults

open Real UpperHalfPlane

private lemma norm_exp_quadratic_eq (p : ℕ) (τ : ℍ) (m : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ =
      rexp (-(π * τ.im / (24 * p) * (m : ℝ) ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  have h : 2 * π * Complex.I * τ * m ^ 2 / (48 * p) =
      ((π * (m : ℝ) ^ 2 / (24 * p) : ℝ) : ℂ) * (Complex.I * τ) := by
    push_cast; ring
  rw [h, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
  ring

private lemma has_sum_exp_neg_mul_abs_int {b : ℝ} (hb : 0 < b) :
    HasSum (fun m : ℤ => rexp (-(b * |(m : ℝ)|)))
      ((1 - rexp (-b))⁻¹ + rexp (-b) * (1 - rexp (-b))⁻¹) := by
  have hr0 : 0 ≤ rexp (-b) := (exp_pos _).le
  have hr1 : rexp (-b) < 1 := (exp_lt_exp.2 (by linarith : -b < 0)).trans_eq exp_zero
  apply HasSum.of_nat_of_neg_add_one
  · convert hasSum_geometric_of_lt_one hr0 hr1 using 1
    funext n
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [Int.cast_natCast, Nat.abs_cast]
    ring
  · convert (hasSum_geometric_of_lt_one hr0 hr1).mul_left (rexp (-b)) using 1
    funext n
    rw [← pow_succ', ← Real.exp_nat_mul]
    congr 1
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    ring

private lemma bilateral_geometric_sum_le {b : ℝ} (hb : 0 < b) :
    (1 - rexp (-b))⁻¹ + rexp (-b) * (1 - rexp (-b))⁻¹ ≤ 2 + 2 / b := by
  set r := rexp (-b) with hr
  have hr1 : r < 1 := (exp_lt_exp.2 (by linarith : -b < 0)).trans_eq exp_zero
  have hRadiusBound : r * (1 + b) ≤ 1 := by
    calc r * (1 + b) ≤ r * rexp b := by
          gcongr; linarith [add_one_le_exp b]
      _ = 1 := by rw [hr, ← exp_add]; simp
  have h1 : r * b ≤ 1 - r := by linarith
  have h2 : 2 * r ≤ 2 * (1 - r) / b := by rw [le_div_iff₀ hb]; linarith
  have hsum : (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) := by ring
  rw [hsum, div_le_iff₀ (by linarith)]
  have h3 : (2 + 2 / b) * (1 - r) = 2 * (1 - r) + 2 * (1 - r) / b := by ring
  rw [h3]
  linarith

private lemma int_abs_le_sq (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have h : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    nlinarith [sq_abs (m : ℝ)]

private lemma summable_gaussian_tail_and_bound {a K : ℝ} (ha : 0 < a) (P : ℤ → Prop) [DecidablePred P]
    (hK : ∀ m, P m → K ≤ (m : ℝ) ^ 2) :
    Summable (fun m : ℤ => if P m then rexp (-(a * (m : ℝ) ^ 2)) else 0) ∧
      ∑' m : ℤ, (if P m then rexp (-(a * (m : ℝ) ^ 2)) else 0) ≤
        rexp (-(a / 2 * K)) * (2 + 4 / a) := by
  have hg := (has_sum_exp_neg_mul_abs_int (half_pos ha)).mul_left (rexp (-(a / 2 * K)))
  have hle : ∀ m : ℤ, (if P m then rexp (-(a * (m : ℝ) ^ 2)) else 0) ≤
      rexp (-(a / 2 * K)) * rexp (-(a / 2 * |(m : ℝ)|)) := by
    intro m
    split_ifs with h
    · rw [← exp_add]
      apply exp_le_exp.2
      have := hK m h
      have := int_abs_le_sq m
      nlinarith
    · positivity
  have hnn : ∀ m : ℤ, 0 ≤ (if P m then rexp (-(a * (m : ℝ) ^ 2)) else 0) := by
    intro m; split_ifs <;> positivity
  have hs := Summable.of_nonneg_of_le hnn hle hg.summable
  refine ⟨hs, ?_⟩
  calc ∑' m : ℤ, (if P m then rexp (-(a * (m : ℝ) ^ 2)) else 0)
      ≤ ∑' m : ℤ, rexp (-(a / 2 * K)) * rexp (-(a / 2 * |(m : ℝ)|)) :=
        Summable.tsum_le_tsum hle hs hg.summable
    _ = rexp (-(a / 2 * K)) * ((1 - rexp (-(a / 2)))⁻¹ +
          rexp (-(a / 2)) * (1 - rexp (-(a / 2)))⁻¹) := hg.tsum_eq
    _ ≤ rexp (-(a / 2 * K)) * (2 + 4 / a) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        calc _ ≤ 2 + 2 / (a / 2) := bilateral_geometric_sum_le (half_pos ha)
          _ = 2 + 4 / a := by field_simp; ring

private lemma summable_theta_tail_and_norm_bound (p : ℕ) (hp : 0 < p) (τ : ℍ) (P : ℤ → Prop) [DecidablePred P]
    (K : ℝ) (hK : ∀ m, P m → K ≤ (m : ℝ) ^ 2) :
    Summable (fun m : ℤ => if P m then
        Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0) ∧
      ‖∑' m : ℤ, if P m then Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0‖ ≤
        rexp (-(π * τ.im / (24 * p) / 2 * K)) * (2 + 4 / (π * τ.im / (24 * p))) := by
  have ha : 0 < π * τ.im / (24 * p) := by have := τ.im_pos; positivity
  obtain ⟨hs, hle⟩ := summable_gaussian_tail_and_bound ha P hK
  have hn : (fun m : ℤ => ‖if P m then
      Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0‖) =
      fun m : ℤ => if P m then rexp (-(π * τ.im / (24 * p) * (m : ℝ) ^ 2)) else 0 := by
    funext m; split_ifs <;> simp [norm_exp_quadratic_eq]
  have hs' : Summable fun m : ℤ => ‖if P m then
      Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0‖ := hn ▸ hs
  refine ⟨hs'.of_norm, ?_⟩
  calc _ ≤ _ := norm_tsum_le_tsum_norm hs'
    _ = _ := by rw [hn]
    _ ≤ _ := hle

private lemma modulus_le_abs_sub_of_congruent {p : ℕ} {m m' : ℤ} (h : (m : ZMod p) = m') (hNonzero : m ≠ m') :
    (p : ℤ) ≤ |m' - m| := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub m m' p).1 h
  by_contra hlt
  exact hNonzero (by linarith [Int.eq_zero_of_abs_lt_dvd hd (not_le.1 hlt)])

private lemma sq_ge_quarter_of_congruent_small {p : ℕ} (hp : 94 ≤ p) {m m' : ℤ} (h : (m : ZMod p) = m')
    (hNonzero : m ≠ m') (hm' : |m'| ≤ 47) : (p : ℝ) ^ 2 / 4 ≤ (m : ℝ) ^ 2 := by
  have h1 := modulus_le_abs_sub_of_congruent h hNonzero
  have h2 : |m' - m| ≤ |m'| + |m| := abs_sub _ _
  have h3 : (p : ℤ) ≤ 2 * |m| := by omega
  have h4 : (p : ℤ) ^ 2 ≤ 4 * m ^ 2 := by
    have := abs_nonneg m
    have h0 : (0 : ℤ) ≤ p := by positivity
    nlinarith [sq_abs m]
  have h5 : ((p : ℤ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by exact_mod_cast h4
  push_cast at h5
  linarith

private lemma unary_theta_main_term_lower_bound (p : ℕ) [Fact p.Prime] (hp : 94 ≤ p) (c : ZMod 48) (τ : ℍ) :
    rexp (-(π * τ.im / (24 * p) * 2209)) -
        rexp (-(π * τ.im / (24 * p) / 2 * ((p : ℝ) ^ 2 / 4))) *
          (2 + 4 / (π * τ.im / (24 * p))) ≤
      ‖unaryThetaComponent c τ (((c.val : ℤ)) : ZMod p)‖ := by
  have hp0 : 0 < p := by omega
  set c0 : ℤ := (c.val : ℤ) with hc0
  have hC0Lt : c0 < 48 := by have := ZMod.val_lt c; omega
  have hcZeroNonneg : 0 ≤ c0 := by positivity
  have hcast : (c0 : ZMod 48) = c := by simp [hc0]
  set T : ℤ → ℂ := fun m => Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) with hT
  obtain ⟨hsum, -⟩ := summable_theta_tail_and_norm_bound p hp0 τ
    (fun m : ℤ => (m : ZMod 48) = c ∧ (m : ZMod p) = (c0 : ZMod p)) 0 (fun m _ => by positivity)
  obtain ⟨-, hTailBound⟩ := summable_theta_tail_and_norm_bound p hp0 τ
    (fun m : ℤ => m ≠ c0 ∧ (m : ZMod 48) = c ∧ (m : ZMod p) = (c0 : ZMod p)) ((p : ℝ) ^ 2 / 4)
    (fun m hm => sq_ge_quarter_of_congruent_small hp hm.2.2 hm.1 (by rw [abs_of_nonneg hcZeroNonneg]; omega))
  have hsplit : unaryThetaComponent c τ (c0 : ZMod p) = T c0 + ∑' m : ℤ, if m ≠ c0 ∧ (m : ZMod 48) = c ∧
      (m : ZMod p) = (c0 : ZMod p) then T m else 0 := by
    unfold unaryThetaComponent
    rw [hsum.tsum_eq_add_tsum_ite c0]
    congr 1
    · simp [hcast, hT]
    · apply tsum_congr
      intro m
      by_cases hm : m = c0 <;> simp [hm, hT]
  rw [hsplit]
  have hNormTerm : ‖T c0‖ = rexp (-(π * τ.im / (24 * p) * (c0 : ℝ) ^ 2)) := norm_exp_quadratic_eq p τ c0
  have hNormTermLower : rexp (-(π * τ.im / (24 * p) * 2209)) ≤ ‖T c0‖ := by
    rw [hNormTerm]
    apply exp_le_exp.2
    have ha : 0 ≤ π * τ.im / (24 * p) := by have := τ.im_pos; positivity
    have hc : (c0 : ℝ) ^ 2 ≤ 2209 := by
      have h1 : (c0 : ℝ) ≤ 47 := by exact_mod_cast (by omega : c0 ≤ 47)
      have h2 : (0 : ℝ) ≤ c0 := by exact_mod_cast hcZeroNonneg
      nlinarith
    nlinarith
  have hNormSubLe := norm_sub_le (T c0 + ∑' m : ℤ, if m ≠ c0 ∧ (m : ZMod 48) = c ∧
      (m : ZMod p) = (c0 : ZMod p) then T m else 0) (∑' m : ℤ, if m ≠ c0 ∧
      (m : ZMod 48) = c ∧ (m : ZMod p) = (c0 : ZMod p) then T m else 0)
  rw [add_sub_cancel_right] at hNormSubLe
  linarith

private lemma norm_unaryThetaComponent_le (p : ℕ) (hp : 0 < p) (c : ZMod 48) (τ : ℍ) (x : ZMod p) (K : ℝ)
    (hK : ∀ m : ℤ, (m : ZMod 48) = c ∧ (m : ZMod p) = x → K ≤ (m : ℝ) ^ 2) :
    ‖unaryThetaComponent c τ x‖ ≤
      rexp (-(π * τ.im / (24 * p) / 2 * K)) * (2 + 4 / (π * τ.im / (24 * p))) :=
  (summable_theta_tail_and_norm_bound p hp τ _ K hK).2

private lemma gaussian_tail_bounds_of_large_p {p a : ℝ} (hp : 2 ^ 64 ≤ p) (ha : 1 / (8 * p) ≤ a) :
    rexp (-(a / 2 * (p ^ 2 / 4))) * (2 + 4 / a) ≤ rexp (-(a * 2209)) / 2 ∧
      4 * p ^ 2 * (rexp (-(a / 2 * (p ^ 2 / 4))) * (2 + 4 / a) * (2 + 4 / a)) ≤
        rexp (-(a * 2209)) ^ 2 := by
  have hp0 : 0 < p := by linarith [show (0 : ℝ) < 2 ^ 64 by norm_num]
  have hap : 1 ≤ 8 * p * a := by
    rw [div_le_iff₀ (by positivity)] at ha; linarith
  have ha0 : 0 < a := by nlinarith
  have hB : 2 + 4 / a ≤ 34 * p := by
    have : 4 / a ≤ 32 * p := by rw [div_le_iff₀ ha0]; linarith
    linarith
  have hB0 : 0 ≤ 2 + 4 / a := by positivity
  have hE : rexp (-(a / 2 * (p ^ 2 / 4))) ≤ rexp (-(p / 128)) * rexp (-(a * 4418)) := by
    rw [← exp_add]
    apply exp_le_exp.2
    have h1 : 4418 * 16 ≤ p ^ 2 := by nlinarith
    have h2 : p / 8 ≤ a * p ^ 2 := by nlinarith
    nlinarith
  have hPrimeSizeBound : 4624 * p ^ 4 ≤ rexp (p / 128) := by
    have h := pow_div_factorial_le_exp (x := p / 128) (by positivity) 5
    have h5 : (p / 128) ^ 5 / (Nat.factorial 5 : ℝ) = p ^ 4 * (p / (120 * 128 ^ 5)) := by
      norm_num [Nat.factorial]; ring
    have hRatioLower : 4624 ≤ p / (120 * 128 ^ 5) := by
      rw [le_div_iff₀ (by norm_num)]; norm_num at hp ⊢; linarith
    have h7 : 4624 * p ^ 4 ≤ p ^ 4 * (p / (120 * 128 ^ 5)) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hRatioLower (by positivity)
    linarith
  have hinv : rexp (p / 128) * rexp (-(p / 128)) = 1 := by rw [← exp_add]; simp
  have hsq : rexp (-(a * 2209)) ^ 2 = rexp (-(a * 4418)) := by
    rw [sq, ← exp_add]; ring_nf
  have hmono : rexp (-(a * 4418)) ≤ rexp (-(a * 2209)) := exp_le_exp.2 (by nlinarith)
  have hExpPosP : 0 < rexp (-(p / 128)) := exp_pos _
  have hr0 : 0 < rexp (-(a * 4418)) := exp_pos _
  constructor
  · have hExpDominates : 68 * p ≤ rexp (p / 128) := by
      have h3 : 1 ≤ p ^ 3 := one_le_pow₀ (by linarith)
      have : 68 * p ≤ 4624 * p ^ 4 := by nlinarith
      linarith
    have h1 : 68 * p * rexp (-(p / 128)) ≤ 1 := by
      calc 68 * p * rexp (-(p / 128)) ≤ rexp (p / 128) * rexp (-(p / 128)) :=
            mul_le_mul_of_nonneg_right hExpDominates hExpPosP.le
        _ = 1 := hinv
    calc rexp (-(a / 2 * (p ^ 2 / 4))) * (2 + 4 / a)
        ≤ rexp (-(p / 128)) * rexp (-(a * 4418)) * (34 * p) :=
          mul_le_mul hE hB hB0 (by positivity)
      _ = (68 * p * rexp (-(p / 128))) * rexp (-(a * 4418)) / 2 := by ring
      _ ≤ 1 * rexp (-(a * 4418)) / 2 := by gcongr
      _ ≤ rexp (-(a * 2209)) / 2 := by linarith
  · rw [hsq]
    have hSquareBound : (2 + 4 / a) * (2 + 4 / a) ≤ (34 * p) * (34 * p) :=
      mul_le_mul hB hB hB0 (by positivity)
    have h1 : 4 * p ^ 2 * ((34 * p) * (34 * p)) * rexp (-(p / 128)) ≤ 1 := by
      calc 4 * p ^ 2 * ((34 * p) * (34 * p)) * rexp (-(p / 128))
          = 4624 * p ^ 4 * rexp (-(p / 128)) := by ring
        _ ≤ rexp (p / 128) * rexp (-(p / 128)) := mul_le_mul_of_nonneg_right hPrimeSizeBound hExpPosP.le
        _ = 1 := hinv
    calc 4 * p ^ 2 * (rexp (-(a / 2 * (p ^ 2 / 4))) * (2 + 4 / a) * (2 + 4 / a))
        = 4 * p ^ 2 * ((2 + 4 / a) * (2 + 4 / a)) * rexp (-(a / 2 * (p ^ 2 / 4))) := by ring
      _ ≤ 4 * p ^ 2 * ((34 * p) * (34 * p)) * (rexp (-(p / 128)) * rexp (-(a * 4418))) := by
          gcongr
      _ = (4 * p ^ 2 * ((34 * p) * (34 * p)) * rexp (-(p / 128))) * rexp (-(a * 4418)) := by ring
      _ ≤ 1 * rexp (-(a * 4418)) := by gcongr
      _ = rexp (-(a * 4418)) := one_mul _

private lemma distinct_theta_component_product_le (p : ℕ) [Fact p.Prime] (τ : ℍ) {c c' : ZMod 48} (hcc : c ≠ c')
    (x : ZMod p) :
    ‖unaryThetaComponent c τ x‖ * ‖unaryThetaComponent c' τ x‖ ≤
      rexp (-(π * τ.im / (24 * p) / 2 * ((p : ℝ) ^ 2 / 4))) * (2 + 4 / (π * τ.im / (24 * p))) *
        (2 + 4 / (π * τ.im / (24 * p))) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hB : ∀ c : ZMod 48, ‖unaryThetaComponent c τ x‖ ≤ 2 + 4 / (π * τ.im / (24 * p)) := by
    intro c
    have := norm_unaryThetaComponent_le p hp c τ x 0 (fun m _ => by positivity)
    simpa using this
  have hProductNonneg : 0 ≤ rexp (-(π * τ.im / (24 * p) / 2 * ((p : ℝ) ^ 2 / 4))) *
      (2 + 4 / (π * τ.im / (24 * p))) := by
    have := τ.im_pos; positivity
  by_cases h : ∀ m : ℤ, (m : ZMod 48) = c ∧ (m : ZMod p) = x → (p : ℝ) ^ 2 / 4 ≤ (m : ℝ) ^ 2
  · exact mul_le_mul (norm_unaryThetaComponent_le p hp c τ x _ h) (hB c') (norm_nonneg _) hProductNonneg
  · obtain ⟨m, hm'⟩ := not_forall.1 h
    obtain ⟨hm, hlt⟩ := not_imp.1 hm'
    have hlt' : (m : ℝ) ^ 2 < (p : ℝ) ^ 2 / 4 := not_le.1 hlt
    have h' : ∀ m' : ℤ, (m' : ZMod 48) = c' ∧ (m' : ZMod p) = x →
        (p : ℝ) ^ 2 / 4 ≤ (m' : ℝ) ^ 2 := by
      intro m' hm'
      by_contra hControl4
      have hNonzero : m ≠ m' := by
        rintro rfl; exact hcc (hm.1.symm.trans hm'.1)
      have hd := modulus_le_abs_sub_of_congruent (hm.2.trans hm'.2.symm) hNonzero
      have hd' : (p : ℝ) ≤ |(m' : ℝ) - m| := by exact_mod_cast hd
      have hq : ((p : ℝ) / 2) ^ 2 = (p : ℝ) ^ 2 / 4 := by ring
      have h1 : |(m : ℝ)| < p / 2 := abs_lt_of_sq_lt_sq (by rw [hq]; exact hlt') (by positivity)
      have h2 : |(m' : ℝ)| < p / 2 :=
        abs_lt_of_sq_lt_sq (by rw [hq]; exact not_le.1 hControl4) (by positivity)
      have h3 := abs_sub (m' : ℝ) m
      linarith
    calc ‖unaryThetaComponent c τ x‖ * ‖unaryThetaComponent c' τ x‖
        ≤ (2 + 4 / (π * τ.im / (24 * p))) * (rexp (-(π * τ.im / (24 * p) / 2 *
            ((p : ℝ) ^ 2 / 4))) * (2 + 4 / (π * τ.im / (24 * p)))) :=
          mul_le_mul (hB c) (norm_unaryThetaComponent_le p hp c' τ x _ h') (norm_nonneg _)
            (by have := τ.im_pos; positivity)
      _ = _ := by ring

private def doubleExponential (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma two_pow_sixty_four_le_double_exp (k : ℕ) (hk : 6 ≤ k) : 2 ^ 64 ≤ doubleExponential k :=
  Nat.pow_le_pow_right (by norm_num)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

private lemma hugePrimeThreshold_eq_doubleExponential2 : hugePrimeThreshold = doubleExponential 160 := rfl

private lemma two_pow_le_hugePrimeThreshold : 2 ^ 64 ≤ hugePrimeThreshold :=
  hugePrimeThreshold_eq_doubleExponential2 ▸ two_pow_sixty_four_le_double_exp 160 (by norm_num)

theorem unary_theta_near_orthogonality : UnaryThetaNearOrthogonality := by
  intro p _ τ hp _ hτ
  have hPrimeSizeBound : (2 : ℝ) ^ 64 ≤ p := by
    exact_mod_cast two_pow_le_hugePrimeThreshold.trans hp
  have hpGeNinetyFour : 94 ≤ p := by
    have : (94 : ℝ) ≤ p := le_trans (by norm_num) hPrimeSizeBound
    exact_mod_cast this
  have hp0 : (0 : ℝ) < p := by linarith [show (0 : ℝ) < 2 ^ 64 by norm_num]
  have hLogPOneLe : 1 ≤ log p := by
    rw [Real.le_log_iff_exp_le hp0]; linarith [exp_one_lt_d9]
  have ht : 1 ≤ τ.im := le_trans (one_le_pow₀ hLogPOneLe) hτ
  have ha : 1 / (8 * (p : ℝ)) ≤ π * τ.im / (24 * p) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 3 ≤ π * τ.im := by nlinarith [pi_gt_three]
    nlinarith [mul_nonneg (sub_nonneg.2 h3) hp0.le]
  obtain ⟨h1, h2⟩ := gaussian_tail_bounds_of_large_p hPrimeSizeBound ha
  have hnorm : ∀ c : ZMod 48, rexp (-(π * τ.im / (24 * p) * 2209)) / 2 ≤
      √(∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2) := by
    intro c
    apply Real.le_sqrt_of_sq_le
    have hl := unary_theta_main_term_lower_bound p hpGeNinetyFour c τ
    calc (rexp (-(π * τ.im / (24 * p) * 2209)) / 2) ^ 2
        ≤ ‖unaryThetaComponent c τ (((c.val : ℤ)) : ZMod p)‖ ^ 2 := by
          gcongr; linarith
      _ ≤ ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2 :=
          Finset.single_le_sum (f := fun x => ‖unaryThetaComponent c τ x‖ ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ _)
  refine ⟨fun c => ?_, fun c c' hcc => ?_⟩
  · have := hnorm c
    have hpos : 0 < rexp (-(π * τ.im / (24 * p) * 2209)) / 2 := by positivity
    have h3 : 0 < √(∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ^ 2) := lt_of_lt_of_le hpos this
    exact Real.sqrt_pos.1 h3
  · have hsum : ‖∑ x : ZMod p, unaryThetaComponent c τ x * (starRingEnd ℂ) (unaryThetaComponent c' τ x)‖ ≤
        ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ * ‖unaryThetaComponent c' τ x‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp
    have hcard : ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ * ‖unaryThetaComponent c' τ x‖ ≤
        (p : ℝ) * (rexp (-(π * τ.im / (24 * p) / 2 * ((p : ℝ) ^ 2 / 4))) *
          (2 + 4 / (π * τ.im / (24 * p))) * (2 + 4 / (π * τ.im / (24 * p)))) := by
      calc _ ≤ ∑ _x : ZMod p, rexp (-(π * τ.im / (24 * p) / 2 * ((p : ℝ) ^ 2 / 4))) *
            (2 + 4 / (π * τ.im / (24 * p))) * (2 + 4 / (π * τ.im / (24 * p))) :=
            Finset.sum_le_sum fun x _ => distinct_theta_component_product_le p τ hcc x
        _ = _ := by simp [ZMod.card]
    have hfin : (p : ℝ) * (rexp (-(π * τ.im / (24 * p) / 2 * ((p : ℝ) ^ 2 / 4))) *
          (2 + 4 / (π * τ.im / (24 * p))) * (2 + 4 / (π * τ.im / (24 * p)))) ≤
        (p : ℝ)⁻¹ * (rexp (-(π * τ.im / (24 * p) * 2209)) / 2) *
          (rexp (-(π * τ.im / (24 * p) * 2209)) / 2) := by
      calc _ = (4 * (p : ℝ) ^ 2 * (rexp (-(π * τ.im / (24 * p) / 2 * ((p : ℝ) ^ 2 / 4))) *
            (2 + 4 / (π * τ.im / (24 * p))) * (2 + 4 / (π * τ.im / (24 * p))))) /
            (4 * p) := by rw [eq_div_iff (by positivity)]; ring
        _ ≤ rexp (-(π * τ.im / (24 * p) * 2209)) ^ 2 / (4 * p) :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ = _ := by field_simp; ring
    calc _ ≤ _ := hsum
      _ ≤ _ := hcard
      _ ≤ _ := hfin
      _ ≤ _ := by
        gcongr
        · exact hnorm c
        · exact hnorm c'

end ArithmeticResults
