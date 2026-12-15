/- Reading edition
For primes p ≥ 37 under the stated coefficient and cusp bounds, constructs cyclotomic
double q-expansions of modular ratios and derives transformation laws for their
coefficient functions.
-/

module
public import P.Consequences.T.TwoVariableQExpansionProductsPart2
public import P.Consequences.M.ModularRatioCuspOrderTransformation
public import P.Consequences.P.PartialProductLogarithmicQExpansionPart2
public import P.Consequences.N.NormalizedProductAnalyticityPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold Nat

private theorem analyticAt_tsum_and_iteratedDeriv {a : ℕ → ℂ} {z₀ : ℂ} (h₀ : z₀ ≠ 0)
    (h : Summable fun n => a n * z₀ ^ n) :
    AnalyticAt ℂ (fun z => ∑' n, a n * z ^ n) 0 ∧
      ∀ n, iteratedDeriv n (fun z => ∑' k, a k * z ^ k) 0 = n ! * a n := by
  set P := FormalMultilinearSeries.ofScalars ℂ a
  have hMemRadical : (‖z₀‖₊ : ENNReal) ≤ P.radius := by
    refine P.le_radius_of_summable_norm ((summable_norm_iff.mpr h).congr fun n => ?_)
    simp [P, norm_pow]
  have hP := P.hasFPowerSeriesOnBall (lt_of_lt_of_le (by simpa using h₀) hMemRadical)
  have hsum : P.sum = fun z => ∑' n, a n * z ^ n := by
    funext z
    simp [P, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
  rw [hsum] at hP
  refine ⟨hP.analyticAt, fun n => ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hP.factorial_smul 1 n]
  simp [P, nsmul_eq_mul]

private theorem eventually_atImInfty_of_exists {P : ℍ → Prop} (h : ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → P τ) :
    ∀ᶠ τ in atImInfty, P τ := by
  obtain ⟨Y, hY⟩ := h
  exact (atImInfty_mem _).mpr ⟨Y + 1, fun τ hτ => hY τ (by linarith)⟩

private theorem exists_of_eventually_atImInfty {P : ℍ → Prop} (h : ∀ᶠ τ in atImInfty, P τ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → P τ := by
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp h
  exact ⟨Y, fun τ hτ => hY τ hτ.le⟩

private theorem qExpansion_coeff_unique2 {h : ℝ} (hh : 0 < h) {b c : ℕ → ℂ} {f : ℍ → ℂ}
    (hb : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => b n * qParam h τ ^ n) (f τ))
    (hc : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => c n * qParam h τ ^ n) (f τ)) : b = c := by
  obtain ⟨τ, hVarWeight, hTauSpec14⟩ := (hb.and hc).exists
  obtain ⟨exists_fourth_roots, hDistBound5⟩ := analyticAt_tsum_and_iteratedDeriv (qParam_ne_zero _) hVarWeight.summable
  obtain ⟨ac, coeffDerivation⟩ := analyticAt_tsum_and_iteratedDeriv (qParam_ne_zero _) hTauSpec14.summable
  have hq : Tendsto (fun τ : ℍ => qParam h τ) atImInfty (𝓝[≠] 0) :=
    (qParam_tendsto hh).comp tendsto_coe_atImInfty
  have hRealization : (fun z => ∑' n, b n * z ^ n) =ᶠ[𝓝 0] fun z => ∑' n, c n * z ^ n := by
    refine (exists_fourth_roots.frequently_eq_iff_eventually_eq ac).mp (hq.frequently ?_)
    exact ((hb.and hc).mono fun τ hτ => hτ.1.tsum_eq.trans hτ.2.tsum_eq.symm).frequently
  funext n
  have h1 := hRealization.iteratedDeriv_eq n
  rw [hDistBound5, coeffDerivation] at h1
  exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) h1

private theorem hasSum_of_eventually_periodic {h : ℝ} (hh : 0 < h) {G : ℍ → ℂ} (hG : MDiff G)
    (hper : ∀ τ : ℍ, G (h +ᵥ τ) = G τ) {a : ℕ → ℂ}
    (ha : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => a n * qParam h τ ^ n) (G τ)) (τ : ℍ) :
    HasSum (fun n => a n * qParam h τ ^ n) (G τ) := by
  obtain ⟨τ₀, h₀⟩ := ha.exists
  have han := (analyticAt_tsum_and_iteratedDeriv (qParam_ne_zero _) h₀.summable).1
  have hlim := (han.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hh)).congr'
    (ha.mono fun τ hτ => hτ.tsum_eq)
  have hq := hasSum_qExpansion hh (periodic_comp_ofComplex hper) hG (hlim.isBigO_one ℝ)
  rw [qExpansion_coeff_unique2 hh ha (.of_forall hq)]
  exact hq τ

private theorem hasSum_shift_mul_pow {a : ℕ → ℂ} {z s : ℂ} (h : HasSum (fun n => a n * z ^ n) s) (u : ℕ) :
    HasSum (fun n => (if n < u then 0 else a (n - u)) * z ^ n) (z ^ u * s) := by
  rw [← hasSum_nat_add_iff' u, Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.mp hi],
    sub_zero]
  convert h.mul_left (z ^ u) using 2 with n
  simp [pow_add]
  ring

private theorem coeff_shift_of_qPow_mul {h : ℝ} (hh : 0 < h) {a b : ℕ → ℂ} {f : ℍ → ℂ}
    {d : ℤ} (ha : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => a n * qParam h τ ^ n)
      (qParam h τ ^ d * f τ))
    (hb : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => b n * qParam h τ ^ n) (f τ)) (k : ℕ) :
    a k = if (k : ℤ) < d then 0 else b ((k : ℤ) - d).toNat := by
  obtain ⟨u, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · have h1 := qExpansion_coeff_unique2 hh ha (hb.mono fun τ hτ => by
      simpa only [zpow_natCast] using hasSum_shift_mul_pow hτ u)
    rw [h1]
    simp
  · have h1 := qExpansion_coeff_unique2 hh hb (ha.mono fun τ hτ => by
      have h2 := hasSum_shift_mul_pow hτ u
      rwa [_root_.zpow_neg, zpow_natCast, mul_inv_cancel_left₀ (pow_ne_zero _ (qParam_ne_zero _))]
        at h2)
    have h3 : ((k : ℤ) - -(u : ℤ)).toNat = k + u := by omega
    have h4 : ¬(k : ℤ) < -(u : ℤ) := by omega
    rw [h3, h1]
    simp [h4]

private def HolTaylorFamily (i : ℕ) (F : ℍ → ℂ → ℂ) : Prop :=
  (∀ w, AnalyticAt ℂ (F w) 0) ∧ ∀ j < i, MDiff fun w => iteratedDeriv j (F w) 0

section IsChartAtlas

variable {i : ℕ} {F G : ℍ → ℂ → ℂ}

private theorem HolTaylorFamily.const {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : HolTaylorFamily i fun _ => f :=
  ⟨fun _ => hf, fun _ _ => mdifferentiable_const⟩

private theorem HolTaylorFamily.const3 {s : ℍ → ℂ} (hs : MDiff s) : HolTaylorFamily i fun w _ => s w := by
  refine ⟨fun _ => analyticAt_const, fun j _ => ?_⟩
  simp only [iteratedDeriv_const]
  split_ifs
  · exact hs
  · exact mdifferentiable_const

private theorem HolTaylorFamily.congr (hF : HolTaylorFamily i F) (h : ∀ w, F w =ᶠ[𝓝 0] G w) : HolTaylorFamily i G :=
  ⟨fun w => (hF.1 w).congr (h w), fun j hj => by
    simpa only [fun w => (h w).iteratedDeriv_eq j] using hF.2 j hj⟩

private theorem HolTaylorFamily.sub2 (hF : HolTaylorFamily i F) (hG : HolTaylorFamily i G) :
    HolTaylorFamily i fun w z => F w z - G w z := by
  refine ⟨fun w => (hF.1 w).sub (hG.1 w), fun j hj => ?_⟩
  simp only [fun w => iteratedDeriv_fun_sub (n := j) (hF.1 w).contDiffAt (hG.1 w).contDiffAt]
  exact (hF.2 j hj).sub (hG.2 j hj)

private theorem HolTaylorFamily.mul (hF : HolTaylorFamily i F) (hG : HolTaylorFamily i G) :
    HolTaylorFamily i fun w z => F w z * G w z := by
  refine ⟨fun w => (hF.1 w).mul (hG.1 w), fun j hj => ?_⟩
  simp only [fun w => iteratedDeriv_fun_mul (n := j) (hF.1 w).contDiffAt (hG.1 w).contDiffAt]
  refine UpperHalfPlane.mdifferentiable_iff.mpr ?_
  refine DifferentiableOn.fun_sum (u := Finset.range (j + 1)) fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  exact UpperHalfPlane.mdifferentiable_iff.mp
    ((mdifferentiable_const.mul (hF.2 l (by omega))).mul (hG.2 (j - l) (by omega)))

private theorem HolTaylorFamily.pow (hF : HolTaylorFamily i F) (n : ℕ) : HolTaylorFamily i fun w z => F w z ^ n := by
  induction n with
  | zero => simpa using HolTaylorFamily.const (i := i) (f := fun _ => (1 : ℂ)) analyticAt_const
  | succ n ih => simpa [pow_succ] using ih.mul hF

private theorem HolTaylorFamily.deriv2 (hF : HolTaylorFamily (i + 1) F) : HolTaylorFamily i fun w => deriv (F w) :=
  ⟨fun w => (hF.1 w).deriv, fun j hj => by
    simpa only [iteratedDeriv_succ'] using hF.2 (j + 1) (by omega)⟩

private theorem HolTaylorFamily.of_deriv_induction (han : ∀ w, AnalyticAt ℂ (F w) 0) (h0 : MDiff fun w => F w 0)
    (hd : ∀ i, HolTaylorFamily i F → HolTaylorFamily i fun w => _root_.deriv (F w)) (i : ℕ) : HolTaylorFamily i F := by
  induction i with
  | zero => exact ⟨han, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ i ih =>
    refine ⟨han, fun j hj => ?_⟩
    rcases j with _ | j
    · simpa using h0
    · simpa only [iteratedDeriv_succ'] using (hd i ih).2 j (by omega)

private theorem HolTaylorFamily.exp (hF : ∀ i, HolTaylorFamily i F) (i : ℕ) :
    HolTaylorFamily i fun w z => Complex.exp (F w z) := by
  have h0 : MDiff fun w => F w 0 := by simpa using (hF 1).2 0 one_pos
  refine HolTaylorFamily.of_deriv_induction (fun w => ((hF 0).1 w).cexp) (UpperHalfPlane.mdifferentiable_iff.mpr
    (UpperHalfPlane.mdifferentiable_iff.mp h0).cexp) (fun i hi => ?_) i
  refine (hi.mul (hF (i + 1)).deriv2).congr fun w => ?_
  filter_upwards [((hF 0).1 w).eventually_analyticAt] with z hz
  exact (deriv_cexp hz.differentiableAt).symm

private theorem HolTaylorFamily.inv2 (hF : ∀ i, HolTaylorFamily i F) (hNonzero : ∀ w, F w 0 ≠ 0) (i : ℕ) :
    HolTaylorFamily i fun w z => (F w z)⁻¹ := by
  have h0 : MDiff fun w => F w 0 := by simpa using (hF 1).2 0 one_pos
  have h1 : MDiff fun w => (F w 0)⁻¹ := by
    convert (mdifferentiable_const (c := (1 : ℂ))).div h0 hNonzero using 2
    simp
  refine HolTaylorFamily.of_deriv_induction (fun w => ((hF 0).1 w).inv (hNonzero w)) h1 (fun i hi => ?_) i
  refine (((HolTaylorFamily.const (f := fun _ => (-1 : ℂ)) analyticAt_const).mul
    (hF (i + 1)).deriv2).mul (hi.pow 2)).congr fun w => ?_
  filter_upwards [((hF 0).1 w).eventually_analyticAt,
    ((hF 0).1 w).continuousAt.eventually_ne (hNonzero w)] with z hz hZero
  rw [deriv_inv'' hz.differentiableAt hZero, Pi.inv_apply]
  field_simp

private theorem HolTaylorFamily.zpow2 (hF : ∀ i, HolTaylorFamily i F) (hNonzero : ∀ w, F w 0 ≠ 0) (n : ℤ) (i : ℕ) :
    HolTaylorFamily i fun w z => F w z ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using (hF i).pow m
  · simpa using (HolTaylorFamily.inv2 hF hNonzero i).pow m

private theorem HolTaylorFamily.powerSeries {a : ℕ → ℍ → ℂ} (ha : ∀ n, MDiff (a n))
    (hs : ∀ w, ∃ z₀ : ℂ, z₀ ≠ 0 ∧ Summable fun n => a n w * z₀ ^ n) :
    HolTaylorFamily i fun w z => ∑' n, a n w * z ^ n := by
  choose z₀ h₀ hs using hs
  refine ⟨fun w => (analyticAt_tsum_and_iteratedDeriv (h₀ w) (hs w)).1, fun j _ => ?_⟩
  simp only [fun w => (analyticAt_tsum_and_iteratedDeriv (h₀ w) (hs w)).2 j]
  exact mdifferentiable_const.mul (ha j)

end IsChartAtlas

private theorem eventually_hasSum_taylor {h : ℝ} (hh : 0 < h) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n => (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * qParam h τ ^ n) (f (qParam h τ)) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  filter_upwards [(qParam_tendsto_atImInfty hh).eventually (Metric.ball_mem_nhds 0 hr)] with τ hτ
  convert Complex.hasSum_taylorSeries_on_ball
    (fun z hz => (hball z hz).differentiableAt.differentiableWithinAt) hτ using 2 with n
  simp only [sub_zero, smul_eq_mul]
  ring

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : ModMatrix p → ModMatrix p → ℍ → ℂ} {ψ : ModMatrix p}

private lemma det_map_SL_mul (g : SL(2, ℤ)) (ψ : ModMatrix p) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = ψ.det := by
  have h : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have h' := (RingHom.map_det (Int.castRingHom (ZMod p)) g.1).symm
    rw [g.2, map_one] at h'
    exact h'
  rw [Matrix.det_mul, h, one_mul]

private lemma normalizedProduct_eq (c : CoeffFamily p) (ψ : ModMatrix p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) :
    normalizedProduct c ψ m₀ τ₁ τ₂ = qParam p τ₁ ^ (-exponentSum2 0 c ψ m₀) * partialProduct c ψ m₀ τ₁ τ₂ *
      Complex.exp (-singleLogTail 0 c ψ τ₁) := by
  have he := Complex.exp_ne_zero (singleLogTail 0 c ψ τ₁)
  rw [normalizedProduct, partialProduct, Complex.exp_add, Complex.exp_neg]
  field_simp

private lemma IsAdmissibleData.modular_ratio_eq_first_cusp_factorization (H : IsAdmissibleData t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) :
    modularRatio c ψ m₀ N₀ τ₁ τ₂ = qParam p τ₁ ^ firstCuspOrder c ψ m₀ N₀ *
      (partialProduct c ψ m₀ τ₁ τ₂ ^ 24 * ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * discriminantTwist 1 ψ τ₂ /
        ModularForm.discriminant τ₂) ^ N₀ / (ModularForm.discriminant τ₁ ^ 2) ^ N₀ /
        (modularJ τ₁ - modularJ τ₂) ^ jExponent c ψ m₀ /
        (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀)) := by
  have hU := H.exp_logTail_eq ht hψ 0 τ₁
  have hT : qParam p τ₁ ≠ 0 := Complex.exp_ne_zero _
  have hΔ₁ := ModularForm.discriminant_ne_zero τ₁
  have hDisc := ModularForm.discriminant_ne_zero τ₂
  have hE : (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) ≠ 0 :=
    zpow_ne_zero _ (div_ne_zero hΔ₁ (pow_ne_zero _ hT))
  generalize (ModularForm.discriminant τ₁ / qParam p τ₁ ^ p) ^ (c ψ 0 0 - 2 * N₀) = E at hU hE ⊢
  have he := Complex.exp_ne_zero (singleLogTail 0 c ψ τ₁)
  have hP : (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) =
      ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0)) ^ N₀ := by
    split_ifs <;> simp [pow_mul]
  have hTwentyFour : Complex.exp (24 * singleLogTail 0 c ψ τ₁) = Complex.exp (singleLogTail 0 c ψ τ₁) ^ 24 := by
    rw [← Complex.exp_nat_mul]
    norm_num
  have hM : qParam p τ₁ ^ firstCuspOrder c ψ m₀ N₀ =
      qParam p τ₁ ^ (N₀ * (levelFactor ψ + p)) / (qParam p τ₁ ^ exponentSum2 0 c ψ m₀) ^ 24 := by
    have hn : (N₀ : ℤ) * ((levelFactor ψ : ℤ) + p) = ((N₀ * (levelFactor ψ + p) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [firstCuspOrder, zpow_sub₀ hT, hn, zpow_natCast,
      show (24 : ℤ) * exponentSum2 0 c ψ m₀ = exponentSum2 0 c ψ m₀ * ((24 : ℕ) : ℤ) by
        push_cast
        ring,
      _root_.zpow_mul, zpow_natCast]
  have hn : qParam p τ₁ ^ (N₀ * (levelFactor ψ + p)) =
      (discriminantTwist 0 ψ τ₁ * ModularForm.discriminant τ₁) ^ N₀ * E /
        Complex.exp (singleLogTail 0 c ψ τ₁) ^ 24 := by
    rw [← hU, hTwentyFour]
    field_simp
  have hA : qParam p τ₁ ^ exponentSum2 0 c ψ m₀ ≠ 0 := zpow_ne_zero _ hT
  rw [modularRatio, normalizedProduct_eq, hP, hM, hn, _root_.zpow_neg, Complex.exp_neg]
  generalize (modularJ τ₁ - modularJ τ₂) ^ jExponent c ψ m₀ = J
  generalize qParam p τ₁ ^ exponentSum2 0 c ψ m₀ = A at hA ⊢
  simp only [div_eq_mul_inv _ J]
  generalize J⁻¹ = K
  have key : ModularForm.discriminant τ₁ ^ (N₀ * 2) * (ModularForm.discriminant τ₁)⁻¹ ^ N₀ =
      ModularForm.discriminant τ₁ ^ N₀ := by
    rw [pow_mul', ← mul_pow, sq, mul_assoc, mul_inv_cancel₀ hΔ₁, mul_one]
  field_simp
  linear_combination ((p : ℂ) ^ ((if ψ 1 0 = 0 then 12 else 0) * N₀) * partialProduct c ψ m₀ τ₁ τ₂ ^ 24 *
    discriminantTwist 0 ψ τ₁ ^ N₀ * discriminantTwist 1 ψ τ₂ ^ N₀ * (ModularForm.discriminant τ₂)⁻¹ ^ N₀ * K) * key

private theorem q_param_one_eq_pow (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem mdiff_jInvariant : MDiff modularJ :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

private theorem mdiff_discriminant_comp {m : ℂ → ℂ} (hm : Differentiable ℂ m)
    (hMapAux4 : ∀ z : ℂ, 0 < z.im → 0 < (m z).im) :
    MDiff fun τ : ℍ => ModularForm.discriminant (ofComplex (m τ)) := by
  have hΔ : DifferentiableOn ℂ (ModularForm.discriminant ∘ ofComplex) {z | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
  refine UpperHalfPlane.mdifferentiable_iff.mpr
    ((hΔ.comp hm.differentiableOn hMapAux4).congr fun z hz => ?_)
  simp [ofComplex_apply_of_im_pos hz]

private theorem mdiff_discriminantTwist (k : Fin 2) (ψ : ModMatrix p) : MDiff (discriminantTwist k ψ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  unfold discriminantTwist
  split_ifs with h
  · exact mdiff_discriminant_comp (m := fun z => (p : ℂ) * z) (by fun_prop)
      fun z hz => by simpa using mul_pos hp hz
  all_goals
    refine mdiff_discriminant_comp (m := fun z => (z + _) / (p : ℂ)) (by fun_prop)
      fun z hz => ?_
    rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
    exact div_pos hz hp

private theorem exists_j_qExpansion : ∃ J : ℂ → ℂ, AnalyticAt ℂ J 0 ∧ J 0 = 1 ∧
    ∀ τ : ℍ, J (qParam p τ) = qParam p τ ^ p * modularJ τ := by
  obtain ⟨a, ha0, -, ha⟩ := ModularForm.exists_integral_q_times_j_expansion
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨han, hd⟩ := analyticAt_tsum_and_iteratedDeriv (qParam_ne_zero _) (ha I).summable
  refine ⟨fun z => ∑' n, (a n : ℂ) * (z ^ p) ^ n,
    han.comp_of_eq (analyticAt_id.pow p) (zero_pow hp), ?_, fun τ => ?_⟩
  · simpa [zero_pow hp, ha0] using hd 0
  · simp only [← q_param_one_eq_pow]
    exact (ha τ).tsum_eq

private theorem exists_discriminant_qExpansion : ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0 = 1 ∧
    ∀ τ : ℍ, ModularForm.discriminant τ = qParam p τ ^ p * D (qParam p τ) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have han := (ModularForm.differentiableOn_tprod_one_sub_pow_pow 24).analyticAt
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  refine ⟨fun z => ∏' n, (1 - (z ^ p) ^ (n + 1)) ^ 24,
    han.comp_of_eq (analyticAt_id.pow p) (zero_pow hp), by simp [zero_pow hp], fun τ => ?_⟩
  simp only [← q_param_one_eq_pow]
  exact ModularForm.discriminant_eq_q_prod τ

private theorem eventually_jFunction_ne (τ₂ : ℍ) : ∀ᶠ τ₁ in atImInfty, modularJ τ₁ ≠ modularJ τ₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨J, hIndexJ, hJNonneg, hSpanLe⟩ := exists_j_qExpansion (p := 2)
  have hc : ContinuousAt (fun z => J z - z ^ 2 * modularJ τ₂) 0 := hIndexJ.continuousAt.sub (by fun_prop)
  filter_upwards [(qParam_tendsto_atImInfty (h := (2 : ℕ)) (by norm_num)).eventually
    (hc.eventually_ne (y := 0) (by simp [hJNonneg]))] with τ₁ h₁ h
  exact h₁ (by rw [hSpanLe, h, sub_self])

private theorem IsAdmissibleData.exists_taylor_family (H : IsAdmissibleData t N₀ m₀ c F) (ht : t ≠ 0)
    (hψ : ψ.det = t) {A : ℕ} (hA : secondCuspOrder 0 c ψ m₀ N₀ ≤ A) :
    ∃ Φ : ℍ → ℂ → ℂ, (∀ i, HolTaylorFamily i Φ) ∧ ∀ τ₂ : ℍ, ∀ᶠ τ₁ : ℍ in atImInfty,
      Φ τ₂ (qParam p τ₁) = qParam p τ₁ ^ A * modularRatio c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨h, hRegular7, -, hlog⟩ := H.exists_partial_product_expansion
  obtain ⟨J, hIndexJ, hJNonneg, hSpanLe⟩ := exists_j_qExpansion (p := p)
  obtain ⟨D, hD, hD0, hDerivAux2⟩ := exists_discriminant_qExpansion (p := p)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hA)
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hRealization := fun τ₂ => eventually_atImInfty_of_exists (hlog ψ hψ τ₂)
  have hs : MDiff fun w : ℍ => ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * discriminantTwist 1 ψ w /
      ModularForm.discriminant w) ^ N₀ :=
    ((mdifferentiable_const.mul (mdiff_discriminantTwist 1 ψ)).div
      (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero).pow N₀
  have hSeriesSpec : ∀ i, HolTaylorFamily i fun w z => ∑' M, h ψ M w * z ^ M := fun i =>
    HolTaylorFamily.powerSeries (hRegular7 ψ) fun w => (hRealization w).exists.elim fun τ hτ => ⟨_, qParam_ne_zero _, hτ.1⟩
  have hj : ∀ i, HolTaylorFamily i fun w z => J z - z ^ p * modularJ w := fun i =>
    (HolTaylorFamily.const hIndexJ).sub2 ((HolTaylorFamily.const (analyticAt_id.pow p)).mul
      (HolTaylorFamily.const3 mdiff_jInvariant))
  have hD' : AnalyticAt ℂ
      (fun z => z ^ a * ((D z ^ 2) ^ N₀)⁻¹ * (D z ^ (c ψ 0 0 - 2 * N₀))⁻¹) 0 :=
    ((analyticAt_id.pow a).mul (((hD.pow 2).pow N₀).inv (by simp [hD0]))).mul
      ((hD.zpow (by simp [hD0])).inv (by simp [hD0]))
  refine ⟨_, fun i => (((HolTaylorFamily.const hD').mul ((HolTaylorFamily.exp hSeriesSpec i).pow 24)).mul
    (HolTaylorFamily.const3 hs)).mul (HolTaylorFamily.zpow2 hj (fun w => by simp [hJNonneg, hp])
      (-jExponent c ψ m₀) i), fun τ₂ => (hRealization τ₂).mono fun τ₁ h₁ => ?_⟩
  have hT : qParam p τ₁ ≠ 0 := qParam_ne_zero _
  have hExp : qParam p τ₁ ^ a * ((qParam p τ₁ ^ p) ^ 2) ^ N₀ = qParam p τ₁ ^ A *
      qParam p τ₁ ^ firstCuspOrder c ψ m₀ N₀ * (qParam p τ₁ ^ p) ^ jExponent c ψ m₀ := by
    simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hT]
    congr 1
    rw [← ha, secondCuspOrder, firstCuspOrder]
    push_cast
    ring
  have hE : (qParam p τ₁ ^ p) ^ jExponent c ψ m₀ ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ hT)
  have hDNe2 : D (qParam p τ₁) ≠ 0 := fun h0 =>
    ModularForm.discriminant_ne_zero τ₁ (by rw [hDerivAux2, h0, mul_zero])
  have hK : D (qParam p τ₁) ^ (c ψ 0 0 - 2 * N₀) ≠ 0 := zpow_ne_zero _ hDNe2
  rw [H.modular_ratio_eq_first_cusp_factorization ht hψ, (div_eq_iff (pow_ne_zero p hT)).2 ((hDerivAux2 τ₁).trans (mul_comm _ _))]
  generalize D (qParam p τ₁) ^ (c ψ 0 0 - 2 * N₀) = k at hK ⊢
  rw [← h₁.2, hSpanLe, ← mul_sub, _root_.zpow_neg, mul_zpow, hDerivAux2 τ₁,
    (eq_div_iff (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hT)))).mpr hExp, mul_pow, mul_pow,
    mul_inv, div_eq_mul_inv _ ((modularJ τ₁ - modularJ τ₂) ^ jExponent c ψ m₀)]
  generalize ((modularJ τ₁ - modularJ τ₂) ^ jExponent c ψ m₀)⁻¹ = K
  generalize ((p : ℂ) ^ (if ψ 1 0 = 0 then 12 else 0) * discriminantTwist 1 ψ τ₂ /
      ModularForm.discriminant τ₂) ^ N₀ = s
  generalize (qParam p τ₁ ^ p) ^ jExponent c ψ m₀ = E at hE ⊢
  field_simp

private theorem hasSum_iterated_split {s : (Fin 2 →₀ ℕ) → ℂ} {x y v : ℂ} (hx : x ≠ 0)
    (h : HasSum (fun e : Fin 2 →₀ ℕ => s e * x ^ e 0 * y ^ e 1) v) :
    (∀ k, Summable fun j => s (Finsupp.single 0 k + Finsupp.single 1 j) * y ^ j) ∧
      HasSum (fun k => (∑' j, s (Finsupp.single 0 k + Finsupp.single 1 j) * y ^ j) * x ^ k) v := by
  have h1 : HasSum (fun e : ℕ × ℕ =>
      s (Finsupp.single 0 e.1 + Finsupp.single 1 e.2) * y ^ e.2 * x ^ e.1) v := by
    convert (finTwoArrowEquiv' ℕ).symm.hasSum_iff.mpr h using 2 with e
    have he : (finTwoArrowEquiv' ℕ).symm e = Finsupp.single 0 e.1 + Finsupp.single 1 e.2 := by
      ext l
      fin_cases l <;> simp
    simp only [Function.comp_apply, he]
    simp
    ring
  have h2 : ∀ k, Summable fun j => s (Finsupp.single 0 k + Finsupp.single 1 j) * y ^ j := fun k =>
    (summable_mul_right_iff (pow_ne_zero k hx)).mp (h1.summable.prod_factor k)
  exact ⟨h2, h1.prod_fiberwise fun k => (h2 k).hasSum.mul_right (x ^ k)⟩

theorem IsAdmissibleData.modularRatio_hasSum_qExpansion (H : IsAdmissibleData t N₀ m₀ c F) (hp : 37 ≤ p)
    (ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : ModMatrix p, ψ.det = t → ∀ k, secondCuspOrder k c ψ m₀ N₀ ≤ A) :
    ∃ (degreeBound3 : ModMatrix p → ℕ → ℍ → ℂ) (S : ModMatrix p → MvPowerSeries (Fin 2) (cyclotomicIntegers p)),
      ∀ ψ : ModMatrix p, ψ.det = t → HasDoubleQExpansion A (modularRatio c ψ m₀ N₀) (S ψ) ∧
        (∀ k, HasShiftedQExpansion p A (degreeBound3 ψ k) fun j =>
          ((MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 j) (S ψ) :
            cyclotomicIntegers p) : ℂ)) ∧
        (∀ (g : SL(2, ℤ)) (k : ℕ) τ, degreeBound3 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
          if (k : ℤ) <
              firstCuspOrder c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ - firstCuspOrder c ψ m₀ N₀
            then 0
          else degreeBound3 ψ ((k : ℤ) - (firstCuspOrder c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
            firstCuspOrder c ψ m₀ N₀)).toNat τ) ∧
        ∀ τ₂ : ℍ, ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im → modularJ τ₁ ≠ modularJ τ₂ →
          HasSum (fun k => degreeBound3 ψ k τ₂ * qParam p τ₁ ^ k)
            (qParam p τ₁ ^ A * modularRatio c ψ m₀ N₀ τ₁ τ₂) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  obtain ⟨G, hG, -⟩ := H.exists_equivariant_double_q_expansion ht hA
  choose! Φ hΦ hQAux16 using fun (ψ : ModMatrix p) (hψ : ψ.det = t) =>
    H.exists_taylor_family ht hψ (hA ψ hψ 0)
  obtain ⟨degreeBound3, hrf⟩ : ∃ degreeBound3 : ModMatrix p → ℕ → ℍ → ℂ,
      ∀ ψ k τ, degreeBound3 ψ k τ = (k ! : ℂ)⁻¹ * iteratedDeriv k (Φ ψ τ) 0 := ⟨_, fun _ _ _ => rfl⟩
  have hsum : ∀ ψ : ModMatrix p, ψ.det = t → ∀ τ₂ : ℍ, ∀ᶠ τ₁ : ℍ in atImInfty,
      HasSum (fun k => degreeBound3 ψ k τ₂ * qParam p τ₁ ^ k)
        (qParam p τ₁ ^ A * modularRatio c ψ m₀ N₀ τ₁ τ₂) := fun ψ hψ τ₂ => by
    filter_upwards [eventually_hasSum_taylor hp0 ((hΦ ψ hψ 0).1 τ₂), hQAux16 ψ hψ τ₂] with τ₁ h₁ h₂
    simpa only [hrf, h₂] using h₁
  have hDistEq : ∀ ψ : ModMatrix p, ψ.det = t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      degreeBound3 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
        if (k : ℤ) < firstCuspOrder c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          firstCuspOrder c ψ m₀ N₀ then 0
        else degreeBound3 ψ ((k : ℤ) - (firstCuspOrder c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          firstCuspOrder c ψ m₀ N₀)).toNat τ := fun ψ hψ g k τ => by
    refine coeff_shift_of_qPow_mul hp0
      (a := fun k => degreeBound3 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ)) ?_ (hsum ψ hψ τ) k
    filter_upwards [hsum _ ((det_map_SL_mul g ψ).trans hψ) (g • τ),
      eventually_atImInfty_of_exists (H.modular_ratio_smul_second_near_cusp ht hψ g τ)] with τ₁ h₁ h₂
    rwa [h₂, mul_left_comm] at h₁
  refine ⟨degreeBound3, fun ψ => truncatedSeries c ψ m₀ * G ψ, fun ψ hψ => ⟨hG ψ hψ, fun k => ?_, hDistEq ψ hψ,
    fun τ₂ => exists_of_eventually_atImInfty ((hsum ψ hψ τ₂).mono fun τ₁ h₁ _ => h₁)⟩⟩
  have hRegular7 : MDiff (degreeBound3 ψ k) := by
    rw [funext (hrf ψ k)]
    exact mdifferentiable_const.mul ((hΦ ψ hψ (k + 1)).2 k k.lt_succ_self)
  have hq : MDiff fun τ : ℍ => qParam p τ :=
    UpperHalfPlane.mdifferentiable_iff.mpr
      ((differentiable_qParam (h := p)).differentiableOn.congr fun z hz => by
        simp [ofComplex_apply_of_im_pos hz])
  refine ⟨hRegular7, hasSum_of_eventually_periodic hp0 ((hq.pow A).mul hRegular7) (fun τ => ?_) ?_⟩
  · have hT : (ModularGroup.T ^ (p : ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by
      rw [ModularGroup.coe_T_zpow]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have h1 := hDistEq ψ hψ (ModularGroup.T ^ (p : ℤ)) k τ
    rw [hT, one_mul, modular_T_zpow_smul, sub_self, Int.cast_natCast] at h1
    have h2 : qParam p (((p : ℝ) +ᵥ τ : ℍ) : ℂ) = qParam p τ := by
      have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
      rw [coe_vadd, qParam, qParam, ← Complex.exp_periodic (2 * π * Complex.I * τ / (p : ℝ))]
      congr 1
      push_cast
      field_simp
      ring
    have h3 : ¬(k : ℤ) < 0 := by omega
    simp only [Pi.mul_apply, Pi.pow_apply, h1, h2, h3, ↓reduceIte, sub_zero, Int.toNat_natCast]
  · obtain ⟨Y, hY⟩ := hG ψ hψ
    refine eventually_atImInfty_of_exists ⟨Y, fun τ₂ h₂ => ?_⟩
    have hrows := ((eventually_atImInfty_of_exists ⟨Y, fun τ₁ h₁ => hY τ₁ τ₂ h₁ h₂⟩).and
      (eventually_jFunction_ne τ₂)).mono fun τ₁ h₁ => hasSum_iterated_split (qParam_ne_zero _) (h₁.1 h₁.2)
    have heq := qExpansion_coeff_unique2 hp0 (hrows.mono fun τ₁ h₁ => h₁.2)
      (c := fun k => qParam p τ₂ ^ A * degreeBound3 ψ k τ₂) ((hsum ψ hψ τ₂).mono fun τ₁ h₁ => by
        convert h₁.mul_left (qParam p τ₂ ^ A) using 1
        · funext n
          ring
        · ring)
    obtain ⟨τ₁, h₁⟩ := hrows.exists
    have h₃ := (h₁.1 k).hasSum
    rwa [congrFun heq k] at h₃

end ArithmeticResults
