/- Reading edition
Proves directional derivatives of theta series are complex differentiable when the
imaginary period part is positive definite, using Gaussian summability bounds from
coercivity of the quadratic form.
-/

module
public import P.AbelianHeights.T.ThetaModelArchimedeanAndLocalInputs

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ThetaDifferentiability

variable {g M : ℕ}

section SummabilityLemmas

open Complex Matrix Real

private lemma summable_prod_of_nonneg3 :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have hTail := summable_prod_of_nonneg3 g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) hTail (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

private lemma summable_shifted_gaussian_with_linear_term {lam C : ℝ} (hLamPos16 : 0 < lam) (hC : 0 ≤ C) (a : ℝ) :
    Summable fun n : ℤ => Real.exp (-lam * ((n : ℝ) + a) ^ 2 + C * |(n : ℝ) + a|) := by
  have hs := (summable_pow_mul_jacobiTheta₂_term_bound ((2 * lam * |a| + C) / (2 * π))
    (div_pos hLamPos16 pi_pos) 0).mul_left (Real.exp (C * |a|))
  refine hs.of_nonneg_of_le (fun n => (Real.exp_pos _).le) fun n => ?_
  rw [pow_zero, one_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(|a| * |(n : ℝ)|) ≤ a * n := by rw [← abs_mul]; exact neg_abs_le _
  have h2 := mul_le_mul_of_nonneg_left (abs_add_le (n : ℝ) a) hC
  have h3 := mul_le_mul_of_nonneg_left h1 hLamPos16.le
  have hpi : π ≠ 0 := pi_pos.ne'
  have h4 : -π * (lam / π * (n : ℝ) ^ 2 - 2 * ((2 * lam * |a| + C) / (2 * π)) * |(n : ℝ)|) =
      -lam * (n : ℝ) ^ 2 + (2 * lam * |a| + C) * |(n : ℝ)| := by
    field_simp
    ring
  rw [Int.cast_abs, h4]
  nlinarith [mul_nonneg hLamPos16.le (sq_nonneg a)]

private lemma exists_pos_lower_bound_of_pos_def3 (A : Matrix (Fin g) (Fin g) ℝ) (hA : A.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x => by simp⟩
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have hq : Continuous fun x : Fin g → ℝ => x ⬝ᵥ A *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨y, hyS, hMinOnSphere⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn
    ((NormedSpace.sphere_nonempty).2 zero_le_one) hq.continuousOn
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyS
  have hm : 0 < y ⬝ᵥ A *ᵥ y := by simpa using hA.dotProduct_mulVec_pos hy0
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨(y ⬝ᵥ A *ᵥ y) / g, div_pos hm hg', fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set r := ‖x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr hx
  have hxS : r⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, ← hr, hr0.ne', abs_of_pos hr0]
  have hle : y ⬝ᵥ A *ᵥ y ≤ (r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x) := hMinOnSphere hxS
  have hQuadRescale : x ⬝ᵥ A *ᵥ x = r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hsum : ∑ j, x j ^ 2 ≤ g * r ^ 2 := by
    calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin g, r ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x j) 2
      _ = g * r ^ 2 := by simp
  calc (y ⬝ᵥ A *ᵥ y) / g * ∑ j, x j ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) / g * (g * r ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (div_pos hm hg').le
    _ = r ^ 2 * (y ⬝ᵥ A *ᵥ y) := by field_simp
    _ ≤ r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
    _ = x ⬝ᵥ A *ᵥ x := hQuadRescale.symm

private def dotProductCLM2 (u : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, u j • ContinuousLinearMap.proj j

private lemma dot_product_clm_apply2 (u v : Fin g → ℂ) : dotProductCLM2 u v = u ⬝ᵥ v := by
  simp [dotProductCLM2, dotProduct]

private lemma norm_dot_product_clm_le_sum (u : Fin g → ℂ) : ‖dotProductCLM2 u‖ ≤ ∑ j, ‖u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  rw [dot_product_clm_apply2, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)

private def thetaTerm5 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  cexp (π * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j))

private lemma theta_exponent_re3 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ) (z : Fin g → ℂ) :
    (π * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
      2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j)).re =
      -π * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * π * ∑ j, u j * (z j).im := by
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma norm_theta_term_le_prod_exp (τ : Matrix (Fin g) (Fin g) ℂ) {lam R C : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (hEvalAlgebraMap : 2 * π * R ≤ C) (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖thetaTerm5 τ u b z‖ ≤ ∏ j, Real.exp (-(π * lam) * u j ^ 2 + C * |u j|) := by
  rw [thetaTerm5, Complex.norm_exp, theta_exponent_re3, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hNegMulImLe : ∀ j, -(u j * (z j).im) ≤ R * |u j| := fun j => by
    calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
      _ = |u j| * |(z j).im| := abs_mul _ _
      _ ≤ |u j| * R := mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = R * |u j| := mul_comm _ _
  have h1 : -∑ j, u j * (z j).im ≤ R * ∑ j, |u j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hNegMulImLe j
  have h2 : (2 * π * R) * ∑ j, |u j| ≤ C * ∑ j, |u j| :=
    mul_le_mul_of_nonneg_right hEvalAlgebraMap (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left (hq u) pi_pos.le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [pi_pos]

private lemma has_fderiv_at_theta_term3 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) :
    HasFDerivAt (thetaTerm5 τ u b)
      (thetaTerm5 τ u b z • ((2 * π * I) • dotProductCLM2 fun j => (u j : ℂ))) z := by
  have he : thetaTerm5 τ u b = fun x => cexp ((π * I * ((fun j => (u j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (u j : ℂ)) + 2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (b j : ℂ))) +
      ((2 * π * I) • dotProductCLM2 fun j => (u j : ℂ)) x) := by
    funext x
    simp only [thetaTerm5, _root_.smul_apply, dot_product_clm_apply2, smul_eq_mul,
      dotProduct, mul_add, Finset.sum_add_distrib]
    ring_nf
  rw [he]
  exact (((2 * π * I) • dotProductCLM2 fun j => (u j : ℂ)).hasFDerivAt.const_add _).cexp

private lemma norm_theta_term_derivative_le3 (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖thetaTerm5 τ u b z • ((2 * π * I) • dotProductCLM2 fun j => (u j : ℂ))‖ ≤
      2 * π * ∏ j, Real.exp (-(π * lam) * u j ^ 2 + (2 * π * R + 1) * |u j|) := by
  have hT := norm_theta_term_le_prod_exp τ hq le_rfl u b z hz
  have hL : ‖dotProductCLM2 fun j => (u j : ℂ)‖ ≤ ∏ j, Real.exp |u j| := by
    refine (norm_dot_product_clm_le_sum _).trans ?_
    rw [← Real.exp_sum]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (∑ j, |u j|)]
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos pi_pos]
  rw [norm_smul, norm_smul, h2π]
  calc ‖thetaTerm5 τ u b z‖ * (2 * π * ‖dotProductCLM2 fun j => (u j : ℂ)‖)
      ≤ (∏ j, Real.exp (-(π * lam) * u j ^ 2 + 2 * π * R * |u j|)) *
          (2 * π * ∏ j, Real.exp |u j|) := by
        gcongr
    _ = 2 * π * ∏ j, Real.exp (-(π * lam) * u j ^ 2 + (2 * π * R + 1) * |u j|) := by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Real.exp_add]
        ring_nf


private def shiftedIndex2 (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M

private def secondCharacteristic (c : ThetaCharacteristic g M) : Fin g → ℝ :=
  fun j => ((c.2 j : ℕ) : ℝ) / M

private lemma theta_series_eq_tsum3 (τ : Matrix (Fin g) (Fin g) ℂ) (c : ThetaCharacteristic g M) :
    (fun z => thetaSeries M τ z c) =
      fun z => ∑' n, thetaTerm5 τ (shiftedIndex2 c n) (secondCharacteristic c) z := by
  funext z
  simp only [thetaSeries, thetaTerm5, shiftedIndex2, secondCharacteristic]
  push_cast
  rfl

private lemma norm_linear_term_le (u : Fin g → ℝ) (v : Fin g → ℂ) :
    ‖(2 * π * I) * dotProductCLM2 (fun j => (u j : ℂ)) v‖ ≤ 2 * π * ‖v‖ * ∏ j, Real.exp |u j| := by
  have hL : ‖dotProductCLM2 fun j => (u j : ℂ)‖ ≤ ∏ j, Real.exp |u j| := by
    refine (norm_dot_product_clm_le_sum _).trans ?_
    rw [← Real.exp_sum]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (∑ j, |u j|)]
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos pi_pos]
  rw [norm_mul, h2π]
  have h1 := (dotProductCLM2 fun j => (u j : ℂ)).le_opNorm v
  calc 2 * π * ‖dotProductCLM2 (fun j => (u j : ℂ)) v‖
      ≤ 2 * π * (‖dotProductCLM2 fun j => (u j : ℂ)‖ * ‖v‖) := by gcongr
    _ ≤ 2 * π * ((∏ j, Real.exp |u j|) * ‖v‖) := by gcongr
    _ = 2 * π * ‖v‖ * ∏ j, Real.exp |u j| := by ring

theorem thetaSeries_fderiv_differentiable {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : (τ.map Complex.im).PosDef) (c : ThetaCharacteristic g M) (v : Fin g → ℂ) :
    Differentiable ℂ fun z => fderiv ℂ (fun w => thetaSeries M τ w c) z v := by
  obtain ⟨lam, hLamPos16, hq⟩ := exists_pos_lower_bound_of_pos_def3 _ hτ
  set T : (Fin g → ℤ) → (Fin g → ℂ) → ℂ :=
    fun n z => thetaTerm5 τ (shiftedIndex2 c n) (secondCharacteristic c) z with hTDef
  set D : (Fin g → ℤ) → (Fin g → ℂ) → ((Fin g → ℂ) →L[ℂ] ℂ) :=
    fun n z => T n z • ((2 * π * I) • dotProductCLM2 fun j => (shiftedIndex2 c n j : ℂ)) with hDDef
  set a : (Fin g → ℤ) → ℂ :=
    fun n => (2 * π * I) * dotProductCLM2 (fun j => (shiftedIndex2 c n j : ℂ)) v with hA6
  have hSummable : ∀ C : ℝ, 0 ≤ C → Summable fun n : Fin g → ℤ =>
      ∏ j, Real.exp (-(π * lam) * shiftedIndex2 c n j ^ 2 + C * |shiftedIndex2 c n j|) :=
    fun C hC => summable_prod_of_nonneg3 g
      (fun j k => Real.exp (-(π * lam) * ((k : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 +
        C * |(k : ℝ) + ((c.1 j : ℕ) : ℝ) / M|))
      (fun _ _ => (Real.exp_pos _).le)
      fun j => summable_shifted_gaussian_with_linear_term (mul_pos pi_pos hLamPos16) hC _
  have hball : ∀ z₀ x : Fin g → ℂ, x ∈ Metric.ball z₀ 1 → ∀ j, |(x j).im| ≤ ‖z₀‖ + 1 := by
    intro z₀ x hx j
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc |(x j).im| ≤ ‖x j‖ := abs_im_le_norm _
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ ≤ ‖z₀‖ + ‖x - z₀‖ := norm_le_norm_add_norm_sub' x z₀
      _ ≤ ‖z₀‖ + 1 := by linarith
  have hmem : ∀ z₀ : Fin g → ℂ, z₀ ∈ Metric.ball z₀ 1 := fun z₀ => Metric.mem_ball_self one_pos
  have hSummableT : ∀ z, Summable fun n => T n z := by
    intro z
    have hC : 2 * π * (‖z‖ + 1) ≤ 2 * π * (‖z‖ + 1) + 1 := by linarith
    have hnorm : Summable fun n => ‖T n z‖ :=
      (hSummable _ (by positivity)).of_nonneg_of_le (fun n => norm_nonneg _)
        fun n => norm_theta_term_le_prod_exp τ hq hC _ _ z (hball z z (hmem z))
    exact hnorm.of_norm
  have hDs : ∀ z, Summable fun n => D n z := by
    intro z
    have hnorm : Summable fun n => ‖D n z‖ :=
      ((hSummable _ (by positivity)).mul_left (2 * π)).of_nonneg_of_le (fun n => norm_nonneg _)
        fun n => norm_theta_term_derivative_le3 τ hq _ _ z (hball z z (hmem z))
    exact hnorm.of_norm
  have hD : ∀ z, HasFDerivAt (fun w => thetaSeries M τ w c) (∑' n, D n z) z := by
    intro z₀
    rw [theta_series_eq_tsum3]
    exact hasFDerivAt_tsum_of_isPreconnected
      ((hSummable _ (by positivity : (0 : ℝ) ≤ 2 * π * (‖z₀‖ + 1) + 1)).mul_left (2 * π))
      Metric.isOpen_ball (convex_ball z₀ 1).isPreconnected
      (fun n x _ => has_fderiv_at_theta_term3 τ _ _ x)
      (fun n x hx => norm_theta_term_derivative_le3 τ hq _ _ x (hball z₀ x hx)) (hmem z₀)
      (hSummableT z₀) (hmem z₀)
  have hDEq : ∀ n z, D n z v = T n z * a n := by
    intro n z
    simp only [hDDef, hA6, _root_.smul_apply, smul_eq_mul]
  have hfd : (fun z => fderiv ℂ (fun w => thetaSeries M τ w c) z v) =
      fun z => ∑' n, T n z * a n := by
    funext z
    have happ := (ContinuousLinearMap.apply ℂ ℂ v).map_tsum (hDs z)
    simp only [ContinuousLinearMap.apply_apply] at happ
    rw [(hD z).fderiv, happ]
    exact tsum_congr fun n => hDEq n z
  rw [hfd]
  intro z₀
  have hbound : ∀ n x, x ∈ Metric.ball z₀ 1 → ‖a n • D n x‖ ≤
      4 * π ^ 2 * ‖v‖ * ∏ j, Real.exp (-(π * lam) * shiftedIndex2 c n j ^ 2 +
        (2 * π * (‖z₀‖ + 1) + 2) * |shiftedIndex2 c n j|) := by
    intro n x hx
    rw [norm_smul]
    have h1 := norm_linear_term_le (shiftedIndex2 c n) v
    have h2 := norm_theta_term_derivative_le3 τ hq (shiftedIndex2 c n) (secondCharacteristic c) x
      (hball z₀ x hx)
    calc ‖a n‖ * ‖D n x‖
        ≤ (2 * π * ‖v‖ * ∏ j, Real.exp |shiftedIndex2 c n j|) *
          (2 * π * ∏ j, Real.exp (-(π * lam) * shiftedIndex2 c n j ^ 2 +
            (2 * π * (‖z₀‖ + 1) + 1) * |shiftedIndex2 c n j|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 4 * π ^ 2 * ‖v‖ * ∏ j, Real.exp (-(π * lam) * shiftedIndex2 c n j ^ 2 +
          (2 * π * (‖z₀‖ + 1) + 2) * |shiftedIndex2 c n j|) := by
          have hp : (∏ j, Real.exp |shiftedIndex2 c n j|) *
              ∏ j, Real.exp (-(π * lam) * shiftedIndex2 c n j ^ 2 +
                (2 * π * (‖z₀‖ + 1) + 1) * |shiftedIndex2 c n j|) =
              ∏ j, Real.exp (-(π * lam) * shiftedIndex2 c n j ^ 2 +
                (2 * π * (‖z₀‖ + 1) + 2) * |shiftedIndex2 c n j|) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [← Real.exp_add]
            congr 1
            ring
          rw [← hp]
          ring
  have hs0 : Summable fun n => T n z₀ * a n := by
    have := (hDs z₀).mapL (ContinuousLinearMap.apply ℂ ℂ v)
    simpa only [ContinuousLinearMap.apply_apply, hDEq] using this
  exact (hasFDerivAt_tsum_of_isPreconnected
    ((hSummable _ (by positivity : (0 : ℝ) ≤ 2 * π * (‖z₀‖ + 1) + 2)).mul_left (4 * π ^ 2 * ‖v‖))
    Metric.isOpen_ball (convex_ball z₀ 1).isPreconnected
    (fun n x _ => (has_fderiv_at_theta_term3 τ _ _ x).mul_const (a n))
    hbound (hmem z₀) hs0 (hmem z₀)).differentiableAt

end SummabilityLemmas

end ArithmeticCore.AbelianHeights2.ThetaDifferentiability
