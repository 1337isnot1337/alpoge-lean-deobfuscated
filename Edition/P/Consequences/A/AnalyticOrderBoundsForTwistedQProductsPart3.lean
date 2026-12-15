/- Reading edition
Lower bounds for the analytic vanishing order of R(τ1,·) at τ2, built from big-O estimates
on q-product factors, continuity of the discriminant and j, and local behaviour of j near
cusps.
-/

module
public import P.Consequences.M.ModularMatrixCoefficientEstimates
public import P.Consequences.B.BivariateQExpansionUniquenessAndShiftPart3
public import P.Consequences.D.DerivativesOfJAndEisensteinSeriesPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : ModMatrix p → ModMatrix p → ℍ → ℂ} {ψ : ModMatrix p}

variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p}
  {m : ModMatrix p → Fin r → Fin r → cyclotomicIntegers p} {R : ModMatrix p → ℍ → ℍ → ℂ}

theorem le_analyticOrderAt_of_isBigO {f : ℂ → ℂ} {z₀ : ℂ} {M : ℕ} (hf : AnalyticAt ℂ f z₀)
    (h : f =O[𝓝[≠] z₀] fun z => (z - z₀) ^ M) : (M : ℕ∞) ≤ analyticOrderAt f z₀ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
  have hkLtM : k < M := by rw [← hk] at hlt; exact_mod_cast hlt
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp hk.symm
  have hO : g =O[𝓝[≠] z₀] fun z => (z - z₀) ^ (M - k) := by
    refine (h.mul (isBigO_refl (fun z => ((z - z₀) ^ k)⁻¹) _)).congr' ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with z hz hNonzero
      have := pow_ne_zero k (sub_ne_zero.mpr hNonzero)
      rw [hz, smul_eq_mul]
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with z hNonzero
      exact (pow_sub₀ _ (sub_ne_zero.mpr hNonzero) hkLtM.le).symm
  have h0 : Tendsto (fun z : ℂ => (z - z₀) ^ (M - k)) (𝓝[≠] z₀) (𝓝 0) := by
    have hc : Continuous fun z : ℂ => (z - z₀) ^ (M - k) := by fun_prop
    simpa [Nat.sub_ne_zero_of_lt hkLtM] using (hc.tendsto z₀).mono_left nhdsWithin_le_nhds
  exact hg0 (tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hO.trans_tendsto h0))

private theorem exists_uniform_bound_near_cusp (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t) :
    ∃ Y B : ℝ, ∀ τ₁ τ₂ : ℍ, Y ≤ τ₁.im → Y ≤ τ₂.im → ‖logTail c ψ τ₁ τ₂‖ ≤ B := by
  obtain ⟨C, K, hc⟩ := H.coeff_abs_le_exp_sqrt
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlim : Tendsto (fun τ : ℍ => exp |K| * ‖qParam p τ‖) atImInfty (𝓝 0) := by
    simpa using (qParam_tendsto_atImInfty hp).norm.const_mul (exp |K|)
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp (hlim.eventually (ge_mem_nhds one_half_pos))
  have g₁ : Summable fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr summable_geometric_two
  have g₃ : Summable fun y : ZMod p × ℕ => (1 : ℝ) * (1 / 2) ^ (y.2 + 1) :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) (g := fun j : ℕ => (1 / 2) ^ (j + 1))
      Summable.of_finite g₁ (fun _ => zero_le_one) (fun j => by positivity)
  have g₄ := (Summable.mul_of_nonneg (f := fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1))
    (g := fun y : ZMod p × ℕ => (1 : ℝ) * (1 / 2) ^ (y.2 + 1)) g₁ g₃ (fun i => by positivity)
    (fun y => by positivity)).mul_left (3 / 2 * |C|)
  refine ⟨Y, _, fun τ₁ τ₂ h₁ h₂ => tsum_of_norm_bounded g₄.hasSum fun ⟨i, x, j⟩ => ?_⟩
  have hE : 1 ≤ exp |K| := Real.one_le_exp (abs_nonneg K)
  have k₁ : exp |K| * ‖qParam p τ₁‖ ≤ 1 / 2 := hY τ₁ h₁
  have k₂ : exp |K| * ‖qParam p τ₂‖ ≤ 1 / 2 := hY τ₂ h₂
  have l₁ : ‖qParam p τ₁‖ ≤ 1 / 2 := (le_mul_of_one_le_left (norm_nonneg _) hE).trans k₁
  have l₂ : ‖qParam p τ₂‖ ≤ 1 := by linarith [le_mul_of_one_le_left (norm_nonneg (qParam p τ₂)) hE]
  set y : ℂ := ZMod.stdAddChar x * qParam p τ₁ ^ (i + 1) * qParam p τ₂ ^ (j + 1) with hy
  have hNormY : ‖y‖ = ‖qParam p τ₁‖ ^ (i + 1) * ‖qParam p τ₂‖ ^ (j + 1) := by
    simp [hy, ZMod.stdAddChar_apply]
  have hNormNegY : ‖-y‖ ≤ 1 / 2 := by
    rw [norm_neg, hNormY]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) l₂)).trans
      ((pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)).trans l₁)
  have hLogBound := Complex.norm_log_one_add_half_le_self hNormNegY
  rw [norm_neg, ← sub_eq_add_neg, hNormY] at hLogBound
  have hsq : √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ)) ≤
      ((i + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (Nat.cast_nonneg (α := ℝ) j),
      sq_nonneg ((i : ℝ) + 1), sq_nonneg ((j : ℝ) + 1), Nat.cast_nonneg (α := ℝ) i,
      Nat.cast_nonneg (α := ℝ) j]
  have hCoeffBound : ‖(triangularCoeff c ψ (i + 1 : ℕ) x (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ ≤
      |C| * (exp |K| ^ (i + 1) * exp |K| ^ (j + 1)) := by
    rw [Complex.norm_intCast, ← pow_add, ← Real.exp_nat_mul, Nat.cast_add (i + 1), mul_comm _ |K|]
    refine (hc ψ hψ _ _).trans ?_
    gcongr
    · exact le_abs_self C
    · exact le_abs_self K
  rw [norm_mul]
  calc _ ≤ |C| * (exp |K| ^ (i + 1) * exp |K| ^ (j + 1)) *
          (3 / 2 * (‖qParam p τ₁‖ ^ (i + 1) * ‖qParam p τ₂‖ ^ (j + 1))) := by gcongr
    _ = 3 / 2 * |C| * ((exp |K| * ‖qParam p τ₁‖) ^ (i + 1) *
          (1 * (exp |K| * ‖qParam p τ₂‖) ^ (j + 1))) := by ring
    _ ≤ _ := by gcongr

private theorem jFunction_eq_imp_translate_and_isBigO : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y ≤ τ₁.im → Y ≤ τ₂.im →
    modularJ τ₁ = modularJ τ₂ → (∃ k : ℤ, (τ₂ : ℂ) = τ₁ + k) ∧
      (fun τ : ℍ => (τ : ℂ) - τ₂) =O[𝓝 τ₂] fun τ => modularJ τ₁ - modularJ τ := by
  obtain ⟨δ, hδ, hNonzero⟩ := j_separates_small_distinct_q
  have h4 : ∀ᶠ τ : ℍ in atImInfty, ModularForm.E₄ τ ≠ 0 :=
    (EisensteinSeries.tendsto_E_atImInfty).eventually_ne one_ne_zero
  have hE6NeZero : ∀ᶠ τ : ℍ in atImInfty, ModularForm.E₆ τ ≠ 0 :=
    (EisensteinSeries.tendsto_E_atImInfty).eventually_ne one_ne_zero
  have hq : ∀ᶠ τ : ℍ in atImInfty, ‖qParam 1 (τ : ℂ)‖ ≤ δ :=
    (qParam_tendsto_atImInfty one_pos).norm.eventually (ge_mem_nhds (by simpa using hδ))
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp (h4.and (hE6NeZero.and hq))
  refine ⟨Y, fun τ₁ τ₂ h₁ h₂ hj => ⟨?_, ?_⟩⟩
  · have hQParamEq : qParam 1 (τ₂ : ℂ) = qParam 1 (τ₁ : ℂ) := by
      by_contra h
      exact hNonzero τ₂ τ₁ (hY τ₂ h₂).2.2 (hY τ₁ h₁).2.2 h hj.symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hQParamEq
    refine ⟨k, mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
    push_cast at hk
    linear_combination hk
  · have hd := hasDerivAt_j τ₂
    have hDerivEq : -(2 * π * Complex.I) * ModularForm.E₄ τ₂ ^ 2 * ModularForm.E₆ τ₂ /
        ModularForm.discriminant τ₂ ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.two_pi_I_ne_zero)
        (pow_ne_zero _ (hY τ₂ h₂).1)) (hY τ₂ h₂).2.1) (ModularForm.discriminant_ne_zero τ₂)
    have := ((hd.isTheta_sub hDerivEq).symm.isBigO.comp_tendsto ((continuous_coe.tendsto τ₂).prodMk
      (tendsto_const_pure (b := (τ₂ : ℂ))))).neg_right
    refine this.congr (fun _ => rfl) fun τ => ?_
    simp [hj]

private theorem triangularCoeff_nonneg_and_support_le (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t)
    {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (x : ZMod p) : 0 ≤ triangularCoeff c ψ a x d ∧
      (triangularCoeff c ψ a x d ≠ 0 → a ≤ m₀ ∧ d ≤ m₀) := by
  obtain ⟨-, -, -, hDecay, hcong, -, hQBound, -⟩ := H.2.2 ψ hψ
  unfold triangularCoeff
  rw [show -((a : ℤ) * d) = -((a * d : ℕ) : ℤ) by push_cast; ring]
  by_cases hle : a * d ≤ m₀
  · refine ⟨?_, fun _ => ⟨by nlinarith, by nlinarith⟩⟩
    by_cases hc : ((a * d : ℕ) : ZMod p) = (upperTriangular (p := p) a x d).det
    · have h := (hQBound (a * d) (upperTriangular a x d) (Nat.mul_pos ha hd) hle hc).1
      have hw : 0 ≤ periodExponentialWeights ψ (upperTriangular (p := p) (a : ℤ) x (d : ℤ)) (a * d) := by
        unfold periodExponentialWeights; positivity
      exact_mod_cast (le_trans (by positivity) h :
        (0 : ℝ) ≤ (c ψ (-((a * d : ℕ) : ℤ)) (upperTriangular a x d) : ℝ))
    · rw [hcong _ _ (by intro h; apply hc; push_cast at h ⊢; exact neg_injective h)]
  · rw [hDecay _ _ (neg_lt_neg (by exact_mod_cast not_le.mp hle))]
    simp

private def indexBox (p : ℕ) [Fact p.Prime] (m₀ : ℕ) : Finset (ℕ × ℕ × ZMod p) :=
  Finset.Icc 1 m₀ ×ˢ Finset.Icc 1 m₀ ×ˢ Finset.univ

private def IsDiagonalMultiple (x : ℕ × ℕ × ZMod p) : Prop := x.1 = x.2.1 ∧ p ∣ x.1 ∧ x.2.2 = 0

private def factorExponent (c : CoeffFamily p) (ψ : ModMatrix p) (x : ℕ × ℕ × ZMod p) : ℕ :=
  (24 * triangularCoeff c ψ x.1 x.2.2 x.2.1).toNat

private noncomputable def qProductFactor (x : ℕ × ℕ × ZMod p) (τ₁ : ℍ) (z : ℂ) : ℂ :=
  qParam p z ^ x.2.1 - ZMod.stdAddChar x.2.2 * qParam p τ₁ ^ x.1

open Classical in
private noncomputable def normalizedQProductFactor (x : ℕ × ℕ × ZMod p) (τ₁ τ₂ : ℍ) : ℂ :=
  qProductFactor x τ₁ τ₂ / if IsDiagonalMultiple x then modularJ τ₁ - modularJ τ₂ else 1

open Classical in
private theorem j_exponent_eq_sum_diagonal_exponents (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t) :
    jExponent c ψ m₀ = (∑ x ∈ indexBox p m₀ with IsDiagonalMultiple x, factorExponent c ψ x : ℕ) := by
  have hp := (Fact.out : p.Prime).pos
  have key : ∀ k : ℕ, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0 =
      triangularCoeff c ψ (p * k : ℕ) 0 (p * k : ℕ) := by
    intro k
    rw [triangularCoeff, sq]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperTriangular]
  have hE : ∀ x ∈ (indexBox p m₀).filter IsDiagonalMultiple,
      ((factorExponent c ψ x : ℕ) : ℤ) = 24 * triangularCoeff c ψ x.1 x.2.2 x.2.1 := fun x hx => by
    simp only [indexBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    have := (triangularCoeff_nonneg_and_support_le H hψ hx.1.1.1 hx.1.2.1.1 x.2.2).1
    exact Int.toNat_of_nonneg (by omega)
  rw [Nat.cast_sum, Finset.sum_congr rfl hE, jExponent, ← Finset.mul_sum]
  simp only [key]
  congr 1
  refine Finset.sum_bij_ne_zero (fun k _ _ => (p * k, p * k, 0)) (fun k hk h0 => ?_)
    (fun k _ _ k' _ _ h => Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.fst h))
    (fun ⟨a, d, x⟩ hx h0 => ?_) fun _ _ _ => rfl
  · have h1 : 1 ≤ p * k := Nat.mul_pos hp (Finset.mem_Icc.mp hk).1
    have := ((triangularCoeff_nonneg_and_support_le H hψ h1 h1 0).2 h0).1
    simp [indexBox, IsDiagonalMultiple, h1, this]
  · simp only [indexBox, IsDiagonalMultiple, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨h1, h2⟩, -⟩, rfl, ⟨k, rfl⟩, rfl⟩ := hx
    exact ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h1, by nlinarith⟩, h0, rfl⟩

private theorem pow_div_j_difference_pow_eq_prod (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t) (τ₁ τ₂ : ℍ) :
    finiteProduct c ψ m₀ τ₁ τ₂ ^ 24 / (modularJ τ₁ - modularJ τ₂) ^ jExponent c ψ m₀ =
      ∏ x ∈ indexBox p m₀, normalizedQProductFactor x τ₁ τ₂ ^ factorExponent c ψ x := by
  classical
  simp only [normalizedQProductFactor, div_pow, Finset.prod_div_distrib, ite_pow, one_pow]
  rw [j_exponent_eq_sum_diagonal_exponents H hψ, zpow_natCast, ← Finset.prod_filter, Finset.prod_pow_eq_pow_sum,
    finiteProduct, indexBox, Finset.prod_product, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [Finset.prod_product, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun d hd => ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun x _ => ?_
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le
    (triangularCoeff_nonneg_and_support_le H hψ (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hd).1 x).1
  simp only [factorExponent, qProductFactor, hk, zpow_natCast, ← pow_mul]
  congr 1
  omega

private theorem qProductFactor_isBigO_sub {x : ℕ × ℕ × ZMod p} {τ₁ τ₂ : ℍ} {y : ℤ}
    (hy : (y : ZMod p) = x.2.2) (h : x.1 * (τ₁ : ℂ) + y = x.2.1 * τ₂) :
    (fun τ : ℍ => qProductFactor x τ₁ τ) =O[𝓝 τ₂] fun τ => (τ : ℂ) - τ₂ := by
  have h0 : qProductFactor x τ₁ τ₂ = 0 := by
    rw [qProductFactor, ← hy, ZMod.stdAddChar_coe, qParam, qParam, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add, sub_eq_zero]
    congr 1
    push_cast
    linear_combination (-2 * π * Complex.I / p) * h
  have hd : DifferentiableAt ℂ (qProductFactor x τ₁) τ₂ := by unfold qProductFactor; fun_prop
  simpa [h0, Function.comp_def] using hd.isBigO_sub.comp_tendsto (continuous_coe.tendsto τ₂)

private def IsVanishingIndex (τ₁ τ₂ : ℍ) (x : ℕ × ℕ × ZMod p) : Prop :=
  ∃ y : ℤ, (y : ZMod p) = x.2.2 ∧ x.1 * (τ₁ : ℂ) + y = x.2.1 * τ₂ ∧ ¬(IsDiagonalMultiple x ∧ (x.1 : ℤ) ∣ y)

private theorem continuous_discriminant : Continuous ModularForm.discriminant :=
  CuspForm.discriminant.holo'.continuous

private theorem continuous_jFunction : Continuous modularJ :=
  ((ModularFormClass.holo ModularForm.E₄).continuous.pow 3).div continuous_discriminant
    ModularForm.discriminant_ne_zero

private theorem continuous_discriminantTwist (k : Fin 2) : Continuous (discriminantTwist k ψ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : ∀ f : ℍ → ℂ, Continuous f → (∀ τ, 0 < (f τ).im) →
      Continuous fun τ => ModularForm.discriminant (ofComplex (f τ)) := fun f hf h => by
    simp only [fun τ => ofComplex_apply_of_im_pos (h τ)]
    exact continuous_discriminant.comp (hf.upperHalfPlaneMk h)
  unfold discriminantTwist
  split_ifs
  · exact key _ (by fun_prop) fun τ => by simpa using mul_pos hp τ.im_pos
  all_goals
    exact key _ (by fun_prop) fun τ => by
      rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
      exact div_pos τ.im_pos hp

open Classical in
private theorem normalizedQProductFactor_isBigO {τ₁ τ₂ : ℍ}
    (hIndexJ : modularJ τ₁ = modularJ τ₂ → (∃ k : ℤ, (τ₂ : ℂ) = τ₁ + k) ∧
      (fun τ : ℍ => (τ : ℂ) - τ₂) =O[𝓝 τ₂] fun τ => modularJ τ₁ - modularJ τ)
    (x : ℕ × ℕ × ZMod p) : (fun τ => normalizedQProductFactor x τ₁ τ) =O[𝓝 τ₂]
      fun τ => if IsVanishingIndex τ₁ τ₂ x then (τ : ℂ) - τ₂ else 1 := by
  have hU : (fun τ : ℍ => qProductFactor x τ₁ τ) =O[𝓝 τ₂]
      fun τ => if IsVanishingIndex τ₁ τ₂ x then (τ : ℂ) - τ₂ else 1 := by
    split_ifs with h
    · obtain ⟨y, hy, h, -⟩ := h
      exact qProductFactor_isBigO_sub hy h
    · have : Continuous fun τ : ℍ => qProductFactor x τ₁ τ := by unfold qProductFactor; fun_prop
      exact (this.tendsto τ₂).isBigO_one ℂ
  unfold normalizedQProductFactor
  by_cases hd : IsDiagonalMultiple x
  swap
  · simpa [hd] using hU
  simp only [hd, ↓reduceIte]
  by_cases hj : modularJ τ₁ = modularJ τ₂
  · obtain ⟨⟨k, hk⟩, hO⟩ := hIndexJ hj
    have hnc : ¬IsVanishingIndex τ₁ τ₂ x := by
      rintro ⟨y, -, h, hn⟩
      refine hn ⟨hd, k, Int.cast_injective (α := ℂ) ?_⟩
      rw [← hd.1, hk] at h
      push_cast
      linear_combination h
    simp only [hnc, ↓reduceIte]
    refine (isBigO_one_iff ℂ).mpr (div_isBoundedUnder_of_isBigO
      ((qProductFactor_isBigO_sub (y := x.1 * k) ?_ ?_).trans hO))
    · rw [hd.2.2, Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hd.2.1,
        zero_mul]
    · rw [← hd.1, hk]
      push_cast
      ring
  · have hc : ContinuousAt (fun τ => (modularJ τ₁ - modularJ τ)⁻¹) τ₂ :=
      (continuous_const.sub continuous_jFunction).continuousAt.inv₀ (sub_ne_zero.mpr hj)
    simpa [div_eq_mul_inv] using hU.mul (hc.tendsto.isBigO_one ℂ)

theorem AuxiliaryData.ratio_eq_sum (h : AuxiliaryData c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : R ψ τ₁ τ₂ = ∑ i', (∑ i, (n : ℂ)⁻¹ * m ψ i i' * b i τ₁) * b i' τ₂ := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.2.ne'
  rw [← inv_mul_cancel_left₀ hn (R ψ τ₁ τ₂), h.tensor ψ τ₁ τ₂ hψ, Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

theorem AuxiliaryData.analyticOn_basis (h : AuxiliaryData c m₀ N₀ t A r b β n m R) (i : Fin r) :
    AnalyticOnNhd ℂ (fun z => b i (ofComplex z)) {z | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp (h.expansion i).1).analyticOnNhd isOpen_upperHalfPlaneSet

theorem AuxiliaryData.analyticOn_ratio (h : AuxiliaryData c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    (τ₁ : ℍ) : AnalyticOnNhd ℂ (fun z => R ψ τ₁ (ofComplex z)) {z | 0 < z.im} := by
  simp only [h.ratio_eq_sum hψ]
  exact fun z hz => Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (h.analyticOn_basis i z hz)

open Classical in
private theorem exists_sum_exponents_le_order_near_cusp (h : AuxiliaryData c m₀ N₀ t A r b β n m R)
    (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t) : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      ((∑ x ∈ indexBox p m₀ with IsVanishingIndex τ₁ τ₂ x, factorExponent c ψ x : ℕ) : ℕ∞) ≤
        analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨Y₁, B, hB⟩ := exists_uniform_bound_near_cusp H hψ
  obtain ⟨Y₂, hIndexJ⟩ := jFunction_eq_imp_translate_and_isBigO
  obtain ⟨C, hC⟩ := h.agree ψ hψ
  refine ⟨max (max Y₁ Y₂) (max C 1), fun τ₁ τ₂ h₁ h₂ => ?_⟩
  simp only [max_lt_iff] at h₁ h₂
  replace hIndexJ := hIndexJ τ₁ τ₂ h₁.1.2.le h₂.1.2.le
  have hImEventually : ∀ {Y : ℝ}, Y < τ₂.im → ∀ᶠ τ in 𝓝 τ₂, Y < τ.im := fun hY =>
    continuous_im.continuousAt.eventually (lt_mem_nhds hY)
  have hNonzero : ∀ᶠ τ in 𝓝[≠] τ₂, modularJ τ₁ ≠ modularJ τ := by
    by_cases hj : modularJ τ₁ = modularJ τ₂
    · filter_upwards [nhdsWithin_le_nhds (hIndexJ hj).2.eq_zero_imp, self_mem_nhdsWithin] with τ h1 h2 h3
      exact h2 (UpperHalfPlane.ext (sub_eq_zero.mp (h1 (sub_eq_zero.mpr h3))))
    · exact nhdsWithin_le_nhds (continuous_jFunction.continuousAt.eventually_ne (Ne.symm hj)
        |>.mono fun _ => Ne.symm)
  have hExpBigO : (fun τ => Complex.exp (logTail c ψ τ₁ τ) ^ 24) =O[𝓝 τ₂] fun _ => (1 : ℂ) := by
    refine IsBigO.of_bound (exp B ^ 24) ((hImEventually h₂.1.1).mono fun τ hτ => ?_)
    rw [norm_one, mul_one, norm_pow, Complex.norm_exp]
    gcongr
    exact (Complex.re_le_norm _).trans (hB τ₁ τ h₁.1.1.le hτ.le)
  set G : ℍ → ℂ := fun τ => (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) *
    (qParam p τ₁ ^ (-exponentSum2 0 c ψ m₀) * qParam p τ ^ (-exponentSum2 1 c ψ m₀)) ^ 24 *
    (discriminantTwist 0 ψ τ₁ * discriminantTwist 1 ψ τ /
      (ModularForm.discriminant τ₁ * ModularForm.discriminant τ)) ^ N₀ with hG
  have hGCont : Continuous G :=
    (continuous_const.mul ((continuous_const.mul ((continuous_qParam.comp continuous_coe).zpow₀ _
      fun _ => Or.inl (qParam_ne_zero _))).pow _)).mul
      (((continuous_const.mul (continuous_discriminantTwist 1)).div
        (continuous_const.mul continuous_discriminant) fun τ => mul_ne_zero
          (ModularForm.discriminant_ne_zero _) (ModularForm.discriminant_ne_zero _)).pow _)
  have hP := IsBigO.finsetProd (s := indexBox p m₀) fun x _ =>
    (normalizedQProductFactor_isBigO hIndexJ x).pow (factorExponent c ψ x)
  simp only [ite_pow, one_pow, ← Finset.prod_filter, Finset.prod_pow_eq_pow_sum] at hP
  have hR : (fun τ => R ψ τ₁ τ) =O[𝓝[≠] τ₂] fun τ : ℍ =>
      ((τ : ℂ) - τ₂) ^ ∑ x ∈ indexBox p m₀ with IsVanishingIndex τ₁ τ₂ x, factorExponent c ψ x := by
    refine ((((hGCont.tendsto τ₂).isBigO_one ℂ).mul hExpBigO).mul hP).mono nhdsWithin_le_nhds
      |>.congr' ?_ (by simp)
    filter_upwards [hNonzero, nhdsWithin_le_nhds (hImEventually h₂.2.2)] with τ h1 h2
    rw [hC τ₁ τ (by nlinarith [h₁.2.1, h₁.2.2]) h1, ← pow_div_j_difference_pow_eq_prod H hψ, modularRatio, normalizedProduct]
    simp only [hG]
    ring
  refine le_analyticOrderAt_of_isBigO (h.analyticOn_ratio hψ τ₁ _ τ₂.im_pos) ?_
  rw [← isOpenEmbedding_coe.map_nhdsWithin_preimage_eq, isBigO_map]
  simpa [Function.comp_def, Set.preimage_compl, ← Set.image_singleton,
    Set.preimage_image_eq _ coe_injective] using hR

open Classical in
private theorem sum_matrix_weights_le_sum_factor_exponents (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t) {τ₁ τ₂ : ℍ}
    {s : Finset (Matrix (Fin 2) (Fin 2) ℤ)}
    (hs : ∀ X ∈ s, IsMobiusTransform X τ₁ τ₂ ∧ X 1 0 = 0 ∧ 0 < X 0 0) :
    ∑ X ∈ s, (24 * latticeCoeff c ψ X).toNat ≤
      ∑ x ∈ indexBox p m₀ with IsVanishingIndex τ₁ τ₂ x, factorExponent c ψ x := by
  set ι : Matrix (Fin 2) (Fin 2) ℤ → ℕ × ℕ × ZMod p := fun X =>
    ((X 0 0).toNat, (X 1 1).toNat, (X 0 1 : ZMod p)) with hι
  have key : ∀ X ∈ s, ∃ (a d : ℕ) (y : ℤ), X = !![(a : ℤ), y; 0, d] ∧ 1 ≤ a ∧ 1 ≤ d ∧
      a * (τ₁ : ℂ) + y = d * τ₂ := fun X hX => by
    obtain ⟨⟨hDetPos, hc⟩, hAux, hZeroAux⟩ := hs X hX
    rw [Matrix.det_fin_two, hAux, mul_zero, sub_zero] at hDetPos
    have hX11Pos : 0 < X 1 1 := (mul_pos_iff_of_pos_left hZeroAux).mp hDetPos
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hZeroAux.le
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hX11Pos.le
    refine ⟨a, d, X 0 1, ?_, by omega, by omega, by simpa [ha, hd, hAux] using hc⟩
    rw [← ha, ← hd, ← hAux]
    exact Matrix.eta_fin_two X
  have hmem : ∀ X ∈ s, (24 * latticeCoeff c ψ X).toNat ≠ 0 →
      ι X ∈ (indexBox p m₀).filter (IsVanishingIndex τ₁ τ₂) ∧
        (24 * latticeCoeff c ψ X).toNat = factorExponent c ψ (ι X) := fun X hX h0 => by
    obtain ⟨a, d, y, rfl, ha, hd, hc⟩ := key X hX
    have hIotaEq : ι !![(a : ℤ), y; 0, d] = (a, d, (y : ZMod p)) := by simp [hι]
    have hL : c ψ (-(!![(a : ℤ), y; 0, d]).det) ((!![(a : ℤ), y; 0, d]).map ((↑) : ℤ → ZMod p)) =
        triangularCoeff c ψ a y d := by
      rw [triangularCoeff, Matrix.det_fin_two_of, mul_zero, sub_zero]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [upperTriangular]
    rw [hIotaEq]
    unfold latticeCoeff at h0 ⊢
    split_ifs at h0 ⊢ with hm
    · simp at h0
    rw [hL] at h0 ⊢
    obtain ⟨h1, h2⟩ := (triangularCoeff_nonneg_and_support_le H hψ ha hd y).2 fun h => by simp [h] at h0
    refine ⟨Finset.mem_filter.mpr ⟨by simp [indexBox, *], y, rfl, hc, ?_⟩, rfl⟩
    rintro ⟨⟨haMem, ⟨k, hk⟩, -⟩, u, hu⟩
    dsimp only at haMem hk hu
    refine hm ⟨k, ⟨!![1, u; 0, 1], by simp⟩, ?_⟩
    rw [← haMem, hu, hk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun X hX =>
    (hmem X (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hX).2).2, ← Finset.sum_image]
  · refine Finset.sum_le_sum_of_subset fun x hx => ?_
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hx
    exact (hmem X (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hX).2).1
  · intro X hX X' hX' h
    obtain ⟨a, d, y, rfl, -, -, hc⟩ := key X (Finset.mem_filter.mp hX).1
    obtain ⟨a', d', y', rfl, -, -, hc'⟩ := key X' (Finset.mem_filter.mp hX').1
    simp only [hι, Prod.mk.injEq] at h
    obtain rfl : a = a' := by simpa using h.1
    obtain rfl : d = d' := by simpa using h.2.1
    rw [Int.cast_injective (α := ℂ) (add_left_cancel (hc.trans hc'.symm))]

theorem AuxiliaryData.lattice_le_analyticOrder (h : AuxiliaryData c m₀ N₀ t A r b β n m R)
    (H : IsAdmissibleData t N₀ m₀ c F) (hψ : ψ.det = t) : ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      ∀ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, IsMobiusTransform X τ₁ τ₂ ∧ X 1 0 = 0 ∧ 0 < X 0 0) →
        ((∑ X ∈ s, (24 * latticeCoeff c ψ X).toNat : ℕ) : ℕ∞) ≤
          analyticOrderAt (fun z : ℂ => R ψ τ₁ (ofComplex z)) τ₂ := by
  obtain ⟨Y, hY⟩ := exists_sum_exponents_le_order_near_cusp h H hψ
  exact ⟨Y, fun τ₁ τ₂ h₁ h₂ s hs =>
    (Nat.cast_le.mpr (sum_matrix_weights_le_sum_factor_exponents H hψ hs)).trans (hY τ₁ τ₂ h₁ h₂)⟩

end ArithmeticResults
