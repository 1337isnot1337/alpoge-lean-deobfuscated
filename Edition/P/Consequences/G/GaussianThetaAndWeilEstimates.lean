/- Reading edition
Bounds unary theta components using Gaussian sums, estimates Weil representation matrix
coefficients, and decomposes ternary theta components and tensor products into unary
factors.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticResults

open Matrix Real UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace CuspNonvanishingOfThetaEstimates

namespace CenteredGaussianCombinations

variable {p : ℕ} [Fact p.Prime]

noncomputable def squaredL2Norm {ι : Type*} [Fintype ι] (φ : ι → ℂ) : ℝ := ∑ x, ‖φ x‖ ^ 2

noncomputable def gaussianWeight (p : ℕ) (τ : ℍ) (m : ℤ) : ℝ := Real.exp (-(π * τ.im * m ^ 2 / (48 * p)))

noncomputable def gaussianSum (p : ℕ) (τ : ℍ) : ℝ := ∑' m : ℤ, gaussianWeight p τ m

def detVectorAndImage (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p) : ZMod p :=
  v 0 * (J *ᵥ v) 1 - v 1 * (J *ᵥ v) 0

noncomputable def scaledSwappedResidueBox (p : ℕ) (A B : ℕ) : Finset (Fin 2 → ZMod p) :=
  (Finset.Icc (-A : ℤ) A ×ˢ Finset.Icc (-B : ℤ) B).image fun z => ![(2 : ZMod p)⁻¹ * (z.2 : ZMod p), 48 * (z.1 : ZMod p)]

omit [Fact p.Prime] in
theorem norm_theta_term_eq_gaussian_sq (τ : ℍ) (m : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ = gaussianWeight p τ m ^ 2 := by
  rw [Complex.norm_exp, gaussianWeight, ← Real.exp_nat_mul]
  congr 1
  have : (2 * π * Complex.I * τ * m ^ 2 / (48 * p) : ℂ) =
      ((2 * π * m ^ 2 / (48 * p) : ℝ) : ℂ) * (Complex.I * τ) := by
    push_cast; ring
  rw [this, Complex.re_ofReal_mul]
  simp [Complex.mul_re]
  ring

omit [Fact p.Prime] in
theorem gaussian_weight_pos (τ : ℍ) (m : ℤ) : 0 < gaussianWeight p τ m := Real.exp_pos _

omit [Fact p.Prime] in
theorem gaussian_weight_le_one (τ : ℍ) (m : ℤ) : gaussianWeight p τ m ≤ 1 := by
  rw [gaussianWeight, Real.exp_le_one_iff, neg_nonpos]
  have := τ.im_pos
  positivity

omit [Fact p.Prime] in
theorem gaussian_weight_le_geometric (τ : ℍ) (m : ℤ) :
    gaussianWeight p τ m ≤ Real.exp (-(π * τ.im / (48 * p))) ^ m.natAbs := by
  rw [gaussianWeight, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hm : (m.natAbs : ℝ) ≤ (m : ℝ) ^ 2 := by
    have h : ((m.natAbs : ℤ) : ℝ) ≤ ((m ^ 2 : ℤ) : ℝ) := Int.cast_le.mpr (Int.natAbs_le_self_sq m)
    simpa using h
  have hc : 0 ≤ π * τ.im / (48 * p) := by have := τ.im_pos; positivity
  have : π * τ.im * (m : ℝ) ^ 2 / (48 * p) = π * τ.im / (48 * p) * (m : ℝ) ^ 2 := by ring
  rw [this]
  nlinarith

omit [Fact p.Prime] in
theorem summable_and_tsum_geometric_natAbs {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable (fun m : ℤ => r ^ m.natAbs) ∧ ∑' m : ℤ, r ^ m.natAbs = (1 - r)⁻¹ + r * (1 - r)⁻¹ := by
  set f : ℤ → ℝ := fun m => r ^ m.natAbs with hf
  have hg := summable_geometric_of_lt_one h0 h1
  have hpos : Summable fun n : ℕ => f n := by simp only [hf, Int.natAbs_natCast]; exact hg
  have hsucc : ∀ n : ℕ, f (-((n : ℤ) + 1)) = r * r ^ n := by
    intro n
    have : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [hf]; dsimp only; rw [this, pow_succ, mul_comm]
  have hneg : Summable fun n : ℕ => f (-((n : ℤ) + 1)) := by
    simp only [hsucc]; exact hg.mul_left r
  refine ⟨Summable.of_nat_of_neg_add_one hpos hneg, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos hneg, tsum_congr hsucc]
  simp only [hf, Int.natAbs_natCast]
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1]

omit [Fact p.Prime] in
theorem summable_gaussian_weight (τ : ℍ) (hp : 0 < p) : Summable (gaussianWeight p τ) := by
  have hc : 0 < π * τ.im / (48 * p) := by have := τ.im_pos; positivity
  refine Summable.of_nonneg_of_le (fun m => (gaussian_weight_pos τ m).le) (gaussian_weight_le_geometric τ)
    (summable_and_tsum_geometric_natAbs (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).1

theorem gaussian_sum_le_forty_mul_prime (τ : ℍ) (hy : 1 ≤ τ.im) : gaussianSum p τ ≤ 40 * p := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set α := π * τ.im / (48 * p) with hα
  have hα0 : 0 < α := by positivity
  set r := Real.exp (-α) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨hs, he⟩ := summable_and_tsum_geometric_natAbs hr0 hr1
  have hle : gaussianSum p τ ≤ ∑' m : ℤ, r ^ m.natAbs :=
    Summable.tsum_le_tsum (gaussian_weight_le_geometric τ) (summable_gaussian_weight τ (by exact_mod_cast (Fact.out : p.Prime).pos)) hs
  refine hle.trans ?_
  rw [he]
  have hra : r * (1 + α) ≤ 1 := by
    rw [hr]
    calc Real.exp (-α) * (1 + α) ≤ Real.exp (-α) * Real.exp α := by
          gcongr; linarith [Real.add_one_le_exp α]
      _ = 1 := by rw [← Real.exp_add]; simp
  have hAlphaP : 1 ≤ α * (16 * p) := by
    rw [hα]
    have : π * τ.im / (48 * p) * (16 * p) = π * τ.im / 3 := by field_simp; ring
    rw [this]
    have := Real.pi_gt_three
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have h1r : 0 < 1 - r := by linarith
  have key : α ≤ (1 - r) * (1 + α) := by nlinarith
  rw [show (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) by field_simp, div_le_iff₀ h1r]
  nlinarith

theorem summable_restricted_gaussian_sq (τ : ℍ) (P : ℤ → Prop) [DecidablePred P] :
    Summable fun m : ℤ => if P m then gaussianWeight p τ m ^ 2 else 0 := by
  refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_)
    (summable_gaussian_weight τ (Fact.out : p.Prime).pos)
  split_ifs
  · have h1 := gaussian_weight_le_one (p := p) τ m
    have h0 := (gaussian_weight_pos (p := p) τ m).le
    nlinarith
  · exact (gaussian_weight_pos τ m).le

theorem unary_theta_norm_le_gaussian_sum (c : ZMod 48) (τ : ℍ) (x : ZMod p) :
    ‖unaryThetaComponent c τ x‖ ≤ ∑' m : ℤ, if (m : ZMod 48) = c ∧ (m : ZMod p) = x then gaussianWeight p τ m ^ 2 else 0 := by
  have heq : (fun m : ℤ => ‖if (m : ZMod 48) = c ∧ (m : ZMod p) = x then
      Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0‖) =
      fun m : ℤ => if (m : ZMod 48) = c ∧ (m : ZMod p) = x then gaussianWeight p τ m ^ 2 else 0 := by
    funext m; split_ifs <;> simp [norm_theta_term_eq_gaussian_sq]
  unfold unaryThetaComponent
  convert norm_tsum_le_tsum_norm ?_ using 1
  · exact (congrArg tsum heq).symm
  · rw [heq]; exact summable_restricted_gaussian_sq τ _

theorem sum_unary_theta_norm_products_le (τ : ℍ) (a : ZMod p) (d d' : ZMod 48) (K : ℝ)
    (hK : ∀ m m' : ℤ, (m : ZMod 48) = d → (m' : ZMod 48) = d' → (m : ZMod p) = a * m' → K ≤ m ^ 2 + m' ^ 2) :
    ∑ x, ‖unaryThetaComponent d τ (a * x)‖ * ‖unaryThetaComponent d' τ x‖ ≤
      Real.exp (-(π * τ.im * K / (48 * p))) * gaussianSum p τ ^ 2 := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set E := Real.exp (-(π * τ.im * K / (48 * p))) with hE
  set F : ZMod 48 → ZMod p → ℤ → ℝ := fun c x m =>
    if (m : ZMod 48) = c ∧ (m : ZMod p) = x then gaussianWeight p τ m ^ 2 else 0 with hF
  have hFs : ∀ c x, Summable (F c x) := fun c x => summable_restricted_gaussian_sq τ _
  have hF0 : ∀ c x m, 0 ≤ F c x m := fun c x m => by simp only [hF]; split_ifs <;> positivity
  have hFn : ∀ c x, Summable fun m => ‖F c x m‖ := fun c x => by
    simpa only [Real.norm_eq_abs] using (hFs c x).abs
  have hG := summable_gaussian_weight (p := p) τ hp0
  have hGStep : Summable fun m => ‖gaussianWeight p τ m‖ := by simpa only [Real.norm_eq_abs] using hG.abs
  have pathRayCut : ∑ x, ‖unaryThetaComponent d τ (a * x)‖ * ‖unaryThetaComponent d' τ x‖ ≤
      ∑ x, (∑' m, F d (a * x) m) * (∑' m, F d' x m) := by
    apply Finset.sum_le_sum
    intro x _
    exact mul_le_mul (unary_theta_norm_le_gaussian_sum _ _ _) (unary_theta_norm_le_gaussian_sum _ _ _) (norm_nonneg _)
      (tsum_nonneg (hF0 _ _))
  have hEstimate21 : ∀ x, (∑' m, F d (a * x) m) * (∑' m, F d' x m) =
      ∑' z : ℤ × ℤ, F d (a * x) z.1 * F d' x z.2 := fun x =>
    tsum_mul_tsum_of_summable_norm (hFn _ _) (hFn _ _)
  have hzs : ∀ x, Summable fun z : ℤ × ℤ => F d (a * x) z.1 * F d' x z.2 := fun x =>
    summable_mul_of_summable_norm (hFn _ _) (hFn _ _)
  have step3 : ∑ x, ∑' z : ℤ × ℤ, F d (a * x) z.1 * F d' x z.2 =
      ∑' z : ℤ × ℤ, ∑ x, F d (a * x) z.1 * F d' x z.2 :=
    (Summable.tsum_finsetSum fun x _ => hzs x).symm
  have hScale4 : ∀ z : ℤ × ℤ, ∑ x, F d (a * x) z.1 * F d' x z.2 ≤
      E * (gaussianWeight p τ z.1 * gaussianWeight p τ z.2) := by
    rintro ⟨m, m'⟩
    rw [Finset.sum_eq_single (m' : ZMod p)]
    · simp only [hF]
      split_ifs with h1 h2
      · have hk := hK m m' h1.1 h2.1 h1.2
        have hProdBound : gaussianWeight p τ m * gaussianWeight p τ m' ≤ E := by
          rw [gaussianWeight, gaussianWeight, ← Real.exp_add, hE, Real.exp_le_exp]
          have hc : 0 ≤ π * τ.im := (mul_pos Real.pi_pos τ.im_pos).le
          have := mul_le_mul_of_nonneg_left hk hc
          have hLarge2 : (0 : ℝ) < 48 * p := by positivity
          have key : π * τ.im * K / (48 * p) ≤ π * τ.im * m ^ 2 / (48 * p) + π * τ.im * m' ^ 2 / (48 * p) := by
            rw [← add_div, ← mul_add]; exact div_le_div_of_nonneg_right this hLarge2.le
          linarith
        have h0 : 0 ≤ gaussianWeight p τ m * gaussianWeight p τ m' :=
          mul_nonneg (gaussian_weight_pos τ m).le (gaussian_weight_pos τ m').le
        nlinarith
      all_goals
        simp only [mul_zero, zero_mul]
        exact mul_nonneg (by rw [hE]; exact (Real.exp_pos _).le)
          (mul_nonneg (gaussian_weight_pos τ m).le (gaussian_weight_pos τ m').le)
    · intro x _ hx
      have hn : ¬ ((m' : ZMod 48) = d' ∧ (m' : ZMod p) = x) := fun h => hx h.2.symm
      simp only [hF, hn, ite_false, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc ∑ x, ‖unaryThetaComponent d τ (a * x)‖ * ‖unaryThetaComponent d' τ x‖
      ≤ ∑ x, (∑' m, F d (a * x) m) * (∑' m, F d' x m) := pathRayCut
    _ = ∑' z : ℤ × ℤ, ∑ x, F d (a * x) z.1 * F d' x z.2 := by simp only [hEstimate21]; exact step3
    _ ≤ ∑' z : ℤ × ℤ, E * (gaussianWeight p τ z.1 * gaussianWeight p τ z.2) :=
        Summable.tsum_le_tsum hScale4 (summable_sum fun x _ => hzs x)
          ((summable_mul_of_summable_norm hGStep hGStep).mul_left E)
    _ = E * gaussianSum p τ ^ 2 := by
        rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hGStep hGStep, gaussianSum, sq]

omit [Fact p.Prime] in
theorem gaussian_tail_exponential_bound (y P : ℝ) (hy : 1 ≤ y) (hP : 10 ^ 4 ≤ P) :
    80 * P * Real.exp (-(π * y * P / 192)) ≤ Real.exp (-(100 * π * y / P)) := by
  have hP0 : 0 < P := by linarith
  have hHundredLe : 100 / P ≤ 1 / 100 := by rw [div_le_iff₀ hP0]; nlinarith
  have hb : 0 ≤ P / 192 - 100 / P := by linarith
  set v := P / 64 - 1 with hWitness
  have hVLower : 155 ≤ v := by rw [hWitness]; linarith
  have hExp : v ≤ π * y * P / 192 - 100 * π * y / P := by
    have e1 : π * y * P / 192 - 100 * π * y / P = π * y * (P / 192 - 100 / P) := by ring
    rw [e1]
    have hpy : 3 ≤ π * y := by nlinarith [Real.pi_gt_three]
    have : 3 * (P / 192 - 100 / P) ≤ π * y * (P / 192 - 100 / P) := mul_le_mul_of_nonneg_right hpy hb
    rw [hWitness]; linarith
  have hFourth2 : v ^ 4 / 24 ≤ Real.exp v := by
    have := Real.pow_div_factorial_le_exp v (by linarith) 4
    simpa [Nat.factorial] using this
  have h3 : (155 : ℝ) ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ (by norm_num) hVLower 3
  have hP' : P = 64 * (v + 1) := by rw [hWitness]; ring
  have hAux : 80 * P ≤ Real.exp (π * y * P / 192 - 100 * π * y / P) := by
    refine le_trans ?_ (hFourth2.trans (Real.exp_le_exp.mpr hExp))
    rw [hP']
    nlinarith
  calc 80 * P * Real.exp (-(π * y * P / 192))
      ≤ Real.exp (π * y * P / 192 - 100 * π * y / P) * Real.exp (-(π * y * P / 192)) := by
        gcongr
    _ = Real.exp (-(100 * π * y / P)) := by rw [← Real.exp_add]; ring_nf

theorem unary_theta_squared_norm_lower_bound (d : ZMod 48) (τ : ℍ) (hy : 1 ≤ τ.im) (hp : 10 ^ 4 ≤ p) :
    Real.exp (-(200 * π * τ.im / p)) / 4 ≤ squaredL2Norm (fun x : ZMod p => unaryThetaComponent d τ x) := by
  have hP : (10 : ℝ) ^ 4 ≤ p := by exact_mod_cast hp
  have hP0 : (0 : ℝ) < p := by linarith
  set m0 : ℤ := (d.val : ℤ) with hm0
  have hM0Nonneg : 0 ≤ m0 := by positivity
  have hM0Le : m0 ≤ 47 := by have := ZMod.val_lt d; omega
  set x0 : ZMod p := (m0 : ZMod p) with hx0
  set f : ℤ → ℂ := fun m => if (m : ZMod 48) = d ∧ (m : ZMod p) = x0 then
    Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0 with hf
  have hermitian_pairing_neg_left : ∀ m, ‖f m‖ = if (m : ZMod 48) = d ∧ (m : ZMod p) = x0 then gaussianWeight p τ m ^ 2 else 0 := by
    intro m; simp only [hf]; split_ifs <;> simp [norm_theta_term_eq_gaussian_sq]
  have hFrameEstimate : Summable f := by
    apply Summable.of_norm; simp only [hermitian_pairing_neg_left]; exact summable_restricted_gaussian_sq τ _
  have hT : unaryThetaComponent d τ x0 = ∑' m, f m := by
    unfold unaryThetaComponent; exact tsum_congr fun m => by simp only [hf]
  have ht := hFrameEstimate.tsum_eq_add_tsum_ite m0
  have hM0Eval : ‖f m0‖ = gaussianWeight p τ m0 ^ 2 := by
    rw [hermitian_pairing_neg_left, ite_eq_left_iff.mpr (fun h => absurd ⟨by simp [hm0], rfl⟩ h)]
  set q := Real.exp (-(π * τ.im * p / 192)) with hq
  have hG := gaussian_sum_le_forty_mul_prime (p := p) τ hy
  have hGProperty := summable_gaussian_weight (p := p) τ (Fact.out : p.Prime).pos
  have hRest : ‖∑' m, if m = m0 then 0 else f m‖ ≤ q * gaussianSum p τ := by
    have hs : Summable fun m => ‖if m = m0 then 0 else f m‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun m => by split_ifs <;> simp) hFrameEstimate.norm
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    rw [gaussianSum, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun m => ?_) hs (hGProperty.mul_left _)
    have hqPos2 : 0 ≤ q * gaussianWeight p τ m := mul_nonneg (Real.exp_pos _).le (gaussian_weight_pos τ m).le
    split_ifs with h
    · simpa using hqPos2
    rw [hermitian_pairing_neg_left]
    split_ifs with hc
    swap; · exact hqPos2
    have hdvd : (p : ℤ) ∣ m - m0 := (ZMod.intCast_eq_intCast_iff_dvd_sub m0 m p).mp hc.2.symm
    have hNonzero : m - m0 ≠ 0 := sub_ne_zero.mpr h
    have hab : (p : ℤ) ≤ |m - m0| := Int.le_of_dvd (abs_pos.mpr hNonzero) ((dvd_abs _ _).mpr hdvd)
    have hab' : (p : ℝ) ≤ |(m : ℝ) - m0| := by exact_mod_cast hab
    have hM0LeReal : (m0 : ℝ) ≤ 47 := by exact_mod_cast hM0Le
    have hM0NonnegReal : (0 : ℝ) ≤ m0 := by exact_mod_cast hM0Nonneg
    have habs : (p : ℝ) / 2 ≤ |(m : ℝ)| := by
      have := abs_sub (m : ℝ) m0
      rw [abs_of_nonneg hM0NonnegReal] at this
      linarith
    have hsq : (p : ℝ) ^ 2 / 4 ≤ (m : ℝ) ^ 2 := by
      rw [← sq_abs (m : ℝ)]; nlinarith
    have hle : gaussianWeight p τ m ≤ q := by
      rw [gaussianWeight, hq, Real.exp_le_exp, neg_le_neg_iff]
      have hc0 : 0 ≤ π * τ.im := (mul_pos Real.pi_pos τ.im_pos).le
      have : π * τ.im * p / 192 = π * τ.im * ((p : ℝ) ^ 2 / 4) / (48 * p) := by field_simp; ring
      rw [this]
      gcongr
    have h0 := (gaussian_weight_pos (p := p) τ m).le
    nlinarith
  have hMainBound : Real.exp (-(100 * π * τ.im / p)) ≤ gaussianWeight p τ m0 ^ 2 := by
    rw [gaussianWeight, ← Real.exp_nat_mul, Real.exp_le_exp]
    have hM0LeReal : (m0 : ℝ) ≤ 47 := by exact_mod_cast hM0Le
    have hM0NonnegReal : (0 : ℝ) ≤ m0 := by exact_mod_cast hM0Nonneg
    have hsq : (m0 : ℝ) ^ 2 ≤ 2400 := by nlinarith
    have hc0 : 0 ≤ π * τ.im := (mul_pos Real.pi_pos τ.im_pos).le
    have : ((2 : ℕ) : ℝ) * -(π * τ.im * (m0 : ℝ) ^ 2 / (48 * p)) = -(π * τ.im * (m0 : ℝ) ^ 2 / (24 * p)) := by
      push_cast; field_simp; ring
    rw [this, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hP0]
    nlinarith [mul_nonneg (mul_nonneg hc0 hP0.le) (sub_nonneg.mpr hsq)]
  have htail : 40 * p * q ≤ Real.exp (-(100 * π * τ.im / p)) / 2 := by
    have := gaussian_tail_exponential_bound τ.im p hy hP
    rw [hq]; linarith
  have hQBound26 : q * gaussianSum p τ ≤ q * (40 * p) := mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le
  have hnorm : Real.exp (-(100 * π * τ.im / p)) / 2 ≤ ‖unaryThetaComponent d τ x0‖ := by
    rw [hT, ht]
    have := norm_sub_norm_le (f m0) (-(∑' m, if m = m0 then 0 else f m))
    rw [norm_neg, sub_neg_eq_add, hM0Eval] at this
    linarith
  have hsq : Real.exp (-(200 * π * τ.im / p)) / 4 = (Real.exp (-(100 * π * τ.im / p)) / 2) ^ 2 := by
    have e : Real.exp (-(200 * π * τ.im / p)) = Real.exp (-(100 * π * τ.im / p)) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [e]; ring
  rw [hsq, squaredL2Norm]
  calc (Real.exp (-(100 * π * τ.im / p)) / 2) ^ 2 ≤ ‖unaryThetaComponent d τ x0‖ ^ 2 := by
        gcongr
    _ ≤ ∑ x, ‖unaryThetaComponent d τ x‖ ^ 2 :=
        Finset.single_le_sum (f := fun x => ‖unaryThetaComponent d τ x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x0)


theorem norm_scaled_add_char (t : ZMod p) : ‖scaledAddChar t‖ = 1 := by
  unfold scaledAddChar
  exact AddChar.norm_apply _ _

private theorem weil_row_squared_norm_eq_one {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : IsWeilRepresentation ρ)
    (g : SL(2, ZMod p)) (x : ZMod p) : ∑ y, ‖ρ g x y‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (hρ.1 g) x) x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have hPointwise : ∀ y, ρ g x y * star (ρ g x y) = ((‖ρ g x y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [RCLike.star_def, Complex.mul_conj']
    push_cast
    ring
  simp_rw [hPointwise] at h
  exact_mod_cast h

theorem norm_weil_mulVec_upper_triangular {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : IsWeilRepresentation ρ) {g : SL(2, ZMod p)}
    (h : g 1 0 = 0) (φ : ZMod p → ℂ) (x : ZMod p) : ‖(ρ g *ᵥ φ) x‖ = ‖φ (g 0 0 * x)‖ := by
  obtain ⟨c, -, hc⟩ := hρ.2.2.2 g h
  have hAction4 := weil_row_squared_norm_eq_one hρ g x
  have hsum : ∀ y, ‖ρ g x y‖ ^ 2 = if y = g 0 0 * x then ‖c‖ ^ 2 else 0 := fun y => by
    rw [hc]
    split_ifs <;> simp [norm_scaled_add_char]
  simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hAction4
  have hc1 : ‖c‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 hAction4
  simp only [Matrix.mulVec, dotProduct, hc, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [norm_mul, norm_mul, hc1, norm_scaled_add_char]
  ring

theorem weil_pairing_bound_of_nonzero_entry {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hρ : IsWeilRepresentation ρ) {g : SL(2, ZMod p)}
    (h : g 1 0 ≠ 0) (φ φ' : ZMod p → ℂ) :
    ‖star φ' ⬝ᵥ (ρ g *ᵥ φ)‖ ≤ (∑ x, ‖φ x‖) * (∑ x, ‖φ' x‖) / √p := by
  obtain ⟨c, hc⟩ := hρ.2.2.1 g h
  have hEntryBound : ∀ x y, ‖ρ g x y‖ = ‖c‖ := fun x y => by rw [hc, norm_mul, norm_scaled_add_char, mul_one]
  have hAction4 := weil_row_squared_norm_eq_one hρ g 0
  simp only [hEntryBound, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hAction4
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have homogeneous_eq_span_variable_pow : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp
  have hc' : ‖c‖ * √p = 1 := by
    refine (pow_eq_one_iff_of_nonneg (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
    rw [mul_pow, Real.sq_sqrt hp.le, mul_comm]
    exact hAction4
  have hcAux2 : ‖c‖ = 1 / √p := by field_simp; linarith
  calc ‖star φ' ⬝ᵥ (ρ g *ᵥ φ)‖ ≤ ∑ x, ‖φ' x‖ * ∑ y, ‖c‖ * ‖φ y‖ := by
        simp only [Matrix.mulVec, dotProduct]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [norm_mul, Pi.star_apply, norm_star]
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [norm_mul, hEntryBound]
    _ = (∑ x, ‖φ x‖) * (∑ x, ‖φ' x‖) / √p := by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, hcAux2]
        ring



private theorem summable_and_tsum_coordinate_product : ∀ (n : ℕ) (f : Fin n → ℤ → ℂ), (∀ i, Summable fun m => ‖f i m‖) →
    (Summable fun v : Fin n → ℤ => ‖∏ i, f i (v i)‖) ∧
      ∑' v : Fin n → ℤ, ∏ i, f i (v i) = ∏ i, ∑' m, f i m
  | 0, f, _ => by
    refine ⟨Summable.of_finite, ?_⟩
    simp [tsum_fintype]
  | n + 1, f, hf => by
    obtain ⟨hs, ht⟩ := summable_and_tsum_coordinate_product n (fun i => f i.succ) (fun i => hf i.succ)
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
    have he : ∀ x : ℤ × (Fin n → ℤ), ∏ i, f i (e x i) = f 0 x.1 * ∏ i, f i.succ (x.2 i) := by
      intro x
      rw [Fin.prod_univ_succ]
      simp [e, Fin.consEquiv]
    refine ⟨?_, ?_⟩
    · rw [← e.summable_iff]
      have := Summable.mul_of_nonneg (hf 0) hs (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      refine this.congr fun x => ?_
      simp only [Function.comp_apply, he, norm_mul]
    · rw [← e.tsum_eq, Fin.prod_univ_succ, ← ht, tsum_mul_tsum_of_summable_norm (hf 0) hs]
      exact tsum_congr fun x => he x

private theorem summable_norm_theta_term (τ : ℍ) :
    Summable fun m : ℤ => ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hMapAux4 : 0 < ((τ : ℂ) / (24 * p)).im := by
    have h : ((τ : ℂ) / (24 * p)) = (τ : ℂ) / ((24 * p : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.div_ofReal_im, UpperHalfPlane.coe_im]
    exact div_pos τ.im_pos (by positivity)
  refine (summable_norm_iff.mpr (hasSum_jacobiTheta₂_term 0 hMapAux4).summable).congr fun m => ?_
  simp only [jacobiTheta₂_term]
  congr 2
  field_simp
  ring

private noncomputable def unaryThetaTerm (p : ℕ) (τ : ℍ) (m : ℤ) : ℂ :=
  Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))

private noncomputable def restrictedUnaryThetaTerm (p : ℕ) (τ : ℍ) (d : ZMod 48) (y : ZMod p) (m : ℤ) : ℂ :=
  if (m : ZMod 48) = d ∧ (m : ZMod p) = y then unaryThetaTerm p τ m else 0

omit [Fact p.Prime] in
private theorem unary_theta_eq_tsum_restricted_terms (d : ZMod 48) (τ : ℍ) (y : ZMod p) :
    unaryThetaComponent d τ y = ∑' m, restrictedUnaryThetaTerm p τ d y m := rfl

private theorem summable_norm_restricted_theta_term (τ : ℍ) (d : ZMod 48) (y : ZMod p) : Summable fun m => ‖restrictedUnaryThetaTerm p τ d y m‖ :=
  (summable_norm_theta_term (p := p) τ).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
    unfold restrictedUnaryThetaTerm unaryThetaTerm; split_ifs <;> simp

private theorem ternary_kernel_mod_forty_eight {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsTernaryThetaKernel n κ) (v : Fin 3 → ℤ) :
    κ (fun i => (((v i : ZMod 48)).val : ℤ)) = κ v := by
  rw [← hκ.2.1 _ (fun i => 2 * (v i / 48))]
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, ZMod.val_intCast]
  simp only [nsmul_eq_mul]
  push_cast
  omega

private theorem sum_residue_products_eq_theta_term {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsTernaryThetaKernel n κ) (τ : ℍ)
    (x : Fin 3 → ZMod p) (v : Fin 3 → ℤ) :
    ∑ c : Fin 3 → ZMod 48, (κ (fun i => ((c i).val : ℤ)) : ℂ) * ∏ i, restrictedUnaryThetaTerm p τ (c i) (x i) (v i) =
      if (fun i => (v i : ZMod p)) = x then
        κ v * Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) else 0 := by
  rw [Finset.sum_eq_single (fun i => (v i : ZMod 48))]
  · rw [ternary_kernel_mod_forty_eight hκ]
    have hProdBound : ∏ i, restrictedUnaryThetaTerm p τ ((v i : ZMod 48)) (x i) (v i) =
        ∏ i, if (v i : ZMod p) = x i then unaryThetaTerm p τ (v i) else 0 := by
      simp [restrictedUnaryThetaTerm]
    rw [hProdBound]
    split_ifs with h
    · rw [Finset.prod_congr rfl (g := fun i => unaryThetaTerm p τ (v i)) fun i _ => by simp [congrFun h i]]
      simp only [unaryThetaTerm, Fin.prod_univ_three, ← Complex.exp_add]
      congr 2
      simp only [dotProduct, Fin.sum_univ_three]
      push_cast
      ring
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · intro c _ hc
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [restrictedUnaryThetaTerm, Ne.symm hi]), mul_zero]
  · simp

theorem theta_component_eq_sum_prod_unary {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsTernaryThetaKernel n κ) (τ : ℍ) (x : Fin 3 → ZMod p) :
    thetaComponent κ τ x = ∑ c : Fin 3 → ZMod 48,
      (κ (fun i => ((c i).val : ℤ)) : ℂ) * ∏ i, unaryThetaComponent (c i) τ (x i) := by
  have key : ∀ c : Fin 3 → ZMod 48, ∏ i, unaryThetaComponent (c i) τ (x i) =
      ∑' v : Fin 3 → ℤ, ∏ i, restrictedUnaryThetaTerm p τ (c i) (x i) (v i) := fun c => by
    simp only [unary_theta_eq_tsum_restricted_terms]
    exact ((summable_and_tsum_coordinate_product 3 (fun i => restrictedUnaryThetaTerm p τ (c i) (x i)) fun i => summable_norm_restricted_theta_term _ _ _).2).symm
  have hsum : ∀ c : Fin 3 → ZMod 48, Summable fun v : Fin 3 → ℤ =>
      (κ (fun i => ((c i).val : ℤ)) : ℂ) * ∏ i, restrictedUnaryThetaTerm p τ (c i) (x i) (v i) := fun c =>
    ((summable_and_tsum_coordinate_product 3 (fun i => restrictedUnaryThetaTerm p τ (c i) (x i)) fun i => summable_norm_restricted_theta_term _ _ _).1.of_norm).mul_left _
  have hswap : ∑ c : Fin 3 → ZMod 48, ∑' v : Fin 3 → ℤ,
      (κ (fun i => ((c i).val : ℤ)) : ℂ) * ∏ i, restrictedUnaryThetaTerm p τ (c i) (x i) (v i) =
      ∑' v : Fin 3 → ℤ, ∑ c : Fin 3 → ZMod 48,
        (κ (fun i => ((c i).val : ℤ)) : ℂ) * ∏ i, restrictedUnaryThetaTerm p τ (c i) (x i) (v i) :=
    (Summable.tsum_finsetSum fun c _ => hsum c).symm
  simp only [key, ← tsum_mul_left]
  rw [hswap]
  unfold thetaComponent
  exact tsum_congr fun v => (sum_residue_products_eq_theta_term hκ τ x v).symm

theorem tensor_action_coordinate_product (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p))
    (f : Fin 3 → ZMod p → ℂ) (x : Fin 3 → ZMod p) :
    tensorAction ρ g (fun y => ∏ i, f i (y i)) x = ∏ i, (ρ g *ᵥ f i) (x i) := by
  simp only [tensorAction, mulVec, dotProduct, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i z => ρ g (x i) z * f i z).symm

theorem star_dotProduct_coordinate_products (f f' : Fin 3 → ZMod p → ℂ) :
    star (fun y : Fin 3 → ZMod p => ∏ i, f' i (y i)) ⬝ᵥ (fun y => ∏ i, f i (y i)) =
      ∏ i, star (f' i) ⬝ᵥ f i := by
  simp only [dotProduct, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i z => star (f' i z) * f i z).symm


end CenteredGaussianCombinations

end CuspNonvanishingOfThetaEstimates

end ArithmeticResults
