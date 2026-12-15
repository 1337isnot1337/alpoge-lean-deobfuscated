/- Reading edition
Proves uniqueness and shifting of q-expansions near the cusp, builds families of analytic
germs with holomorphically varying Taylor coefficients, and derives double q-expansions
for modular ratios involving the j-invariant.
-/

module

public import P.AdditionalResults.E.EquivariantDoubleQExpansion
public import P.AdditionalResults.M.ModularRatioTransformationLaws
public import P.AdditionalResults.I.InvariantPartialProductExpansion
public import P.AdditionalResults.L.LogarithmicSeriesConvergenceNearCusp

@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold Nat

private theorem analyticAt_tsum_iteratedDeriv {a : ℕ → ℂ} {z₀ : ℂ} (h₀ : z₀ ≠ 0)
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

private theorem exists_im_bound_of_eventually {P : ℍ → Prop} (h : ∀ᶠ τ in atImInfty, P τ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → P τ := by
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp h
  exact ⟨Y, fun τ hτ => hY τ hτ.le⟩

private theorem qExpansion_coeff_unique2 {h : ℝ} (hh : 0 < h) {b c : ℕ → ℂ} {f : ℍ → ℂ}
    (hb : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => b n * qParam h τ ^ n) (f τ))
    (hc : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => c n * qParam h τ ^ n) (f τ)) : b = c := by
  obtain ⟨τ, hVarWeight, hTauSpec14⟩ := (hb.and hc).exists
  obtain ⟨exists_fourth_roots, hDistBound5⟩ := analyticAt_tsum_iteratedDeriv (qParam_ne_zero _) hVarWeight.summable
  obtain ⟨ac, coeffDerivation⟩ := analyticAt_tsum_iteratedDeriv (qParam_ne_zero _) hTauSpec14.summable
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
  have han := (analyticAt_tsum_iteratedDeriv (qParam_ne_zero _) h₀.summable).1
  have hlim := (han.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hh)).congr'
    (ha.mono fun τ hτ => hτ.tsum_eq)
  have hq := hasSum_qExpansion hh (periodic_comp_ofComplex hper) hG (hlim.isBigO_one ℝ)
  rw [qExpansion_coeff_unique2 hh ha (.of_forall hq)]
  exact hq τ

private theorem hasSum_shift_mul_pow2 {a : ℕ → ℂ} {z s : ℂ} (h : HasSum (fun n => a n * z ^ n) s) (u : ℕ) :
    HasSum (fun n => (if n < u then 0 else a (n - u)) * z ^ n) (z ^ u * s) := by
  rw [← hasSum_nat_add_iff' u, Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.mp hi],
    sub_zero]
  convert h.mul_left (z ^ u) using 2 with n
  simp [pow_add]
  ring

private theorem qExpansion_coeff_shift {h : ℝ} (hh : 0 < h) {a b : ℕ → ℂ} {f : ℍ → ℂ}
    {d : ℤ} (ha : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => a n * qParam h τ ^ n)
      (qParam h τ ^ d * f τ))
    (hb : ∀ᶠ τ : ℍ in atImInfty, HasSum (fun n => b n * qParam h τ ^ n) (f τ)) (k : ℕ) :
    a k = if (k : ℤ) < d then 0 else b ((k : ℤ) - d).toNat := by
  obtain ⟨u, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · have h1 := qExpansion_coeff_unique2 hh ha (hb.mono fun τ hτ => by
      simpa only [zpow_natCast] using hasSum_shift_mul_pow2 hτ u)
    rw [h1]
    simp
  · have h1 := qExpansion_coeff_unique2 hh hb (ha.mono fun τ hτ => by
      have h2 := hasSum_shift_mul_pow2 hτ u
      rwa [_root_.zpow_neg, zpow_natCast, mul_inv_cancel_left₀ (pow_ne_zero _ (qParam_ne_zero _))]
        at h2)
    have h3 : ((k : ℤ) - -(u : ℤ)).toNat = k + u := by omega
    have h4 : ¬(k : ℤ) < -(u : ℤ) := by omega
    rw [h3, h1]
    simp [h4]

private def HasHolomorphicTaylorCoeffs (i : ℕ) (F : ℍ → ℂ → ℂ) : Prop :=
  (∀ w, AnalyticAt ℂ (F w) 0) ∧ ∀ j < i, MDiff fun w => iteratedDeriv j (F w) 0

section IsChartAtlas

variable {i : ℕ} {F G : ℍ → ℂ → ℂ}

private theorem HasHolomorphicTaylorCoeffs.const {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : HasHolomorphicTaylorCoeffs i fun _ => f :=
  ⟨fun _ => hf, fun _ _ => mdifferentiable_const⟩

private theorem HasHolomorphicTaylorCoeffs.const_fun {s : ℍ → ℂ} (hs : MDiff s) : HasHolomorphicTaylorCoeffs i fun w _ => s w := by
  refine ⟨fun _ => analyticAt_const, fun j _ => ?_⟩
  simp only [iteratedDeriv_const]
  split_ifs
  · exact hs
  · exact mdifferentiable_const

private theorem HasHolomorphicTaylorCoeffs.congr (hF : HasHolomorphicTaylorCoeffs i F) (h : ∀ w, F w =ᶠ[𝓝 0] G w) : HasHolomorphicTaylorCoeffs i G :=
  ⟨fun w => (hF.1 w).congr (h w), fun j hj => by
    simpa only [fun w => (h w).iteratedDeriv_eq j] using hF.2 j hj⟩

private theorem HasHolomorphicTaylorCoeffs.sub2 (hF : HasHolomorphicTaylorCoeffs i F) (hG : HasHolomorphicTaylorCoeffs i G) :
    HasHolomorphicTaylorCoeffs i fun w z => F w z - G w z := by
  refine ⟨fun w => (hF.1 w).sub (hG.1 w), fun j hj => ?_⟩
  simp only [fun w => iteratedDeriv_fun_sub (n := j) (hF.1 w).contDiffAt (hG.1 w).contDiffAt]
  exact (hF.2 j hj).sub (hG.2 j hj)

private theorem HasHolomorphicTaylorCoeffs.mul (hF : HasHolomorphicTaylorCoeffs i F) (hG : HasHolomorphicTaylorCoeffs i G) :
    HasHolomorphicTaylorCoeffs i fun w z => F w z * G w z := by
  refine ⟨fun w => (hF.1 w).mul (hG.1 w), fun j hj => ?_⟩
  simp only [fun w => iteratedDeriv_fun_mul (n := j) (hF.1 w).contDiffAt (hG.1 w).contDiffAt]
  refine UpperHalfPlane.mdifferentiable_iff.mpr ?_
  refine DifferentiableOn.fun_sum (u := Finset.range (j + 1)) fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  exact UpperHalfPlane.mdifferentiable_iff.mp
    ((mdifferentiable_const.mul (hF.2 l (by omega))).mul (hG.2 (j - l) (by omega)))

private theorem HasHolomorphicTaylorCoeffs.pow (hF : HasHolomorphicTaylorCoeffs i F) (n : ℕ) : HasHolomorphicTaylorCoeffs i fun w z => F w z ^ n := by
  induction n with
  | zero => simpa using HasHolomorphicTaylorCoeffs.const (i := i) (f := fun _ => (1 : ℂ)) analyticAt_const
  | succ n ih => simpa [pow_succ] using ih.mul hF

private theorem HasHolomorphicTaylorCoeffs.deriv_of_succ (hF : HasHolomorphicTaylorCoeffs (i + 1) F) : HasHolomorphicTaylorCoeffs i fun w => deriv (F w) :=
  ⟨fun w => (hF.1 w).deriv, fun j hj => by
    simpa only [iteratedDeriv_succ'] using hF.2 (j + 1) (by omega)⟩

private theorem HasHolomorphicTaylorCoeffs.of_deriv_step (han : ∀ w, AnalyticAt ℂ (F w) 0) (h0 : MDiff fun w => F w 0)
    (hd : ∀ i, HasHolomorphicTaylorCoeffs i F → HasHolomorphicTaylorCoeffs i fun w => _root_.deriv (F w)) (i : ℕ) : HasHolomorphicTaylorCoeffs i F := by
  induction i with
  | zero => exact ⟨han, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ i ih =>
    refine ⟨han, fun j hj => ?_⟩
    rcases j with _ | j
    · simpa using h0
    · simpa only [iteratedDeriv_succ'] using (hd i ih).2 j (by omega)

private theorem HasHolomorphicTaylorCoeffs.exp (hF : ∀ i, HasHolomorphicTaylorCoeffs i F) (i : ℕ) :
    HasHolomorphicTaylorCoeffs i fun w z => Complex.exp (F w z) := by
  have h0 : MDiff fun w => F w 0 := by simpa using (hF 1).2 0 one_pos
  refine HasHolomorphicTaylorCoeffs.of_deriv_step (fun w => ((hF 0).1 w).cexp) (UpperHalfPlane.mdifferentiable_iff.mpr
    (UpperHalfPlane.mdifferentiable_iff.mp h0).cexp) (fun i hi => ?_) i
  refine (hi.mul (hF (i + 1)).deriv_of_succ).congr fun w => ?_
  filter_upwards [((hF 0).1 w).eventually_analyticAt] with z hz
  exact (deriv_cexp hz.differentiableAt).symm

private theorem HasHolomorphicTaylorCoeffs.inv_of_ne_zero3 (hF : ∀ i, HasHolomorphicTaylorCoeffs i F) (hNonzero : ∀ w, F w 0 ≠ 0) (i : ℕ) :
    HasHolomorphicTaylorCoeffs i fun w z => (F w z)⁻¹ := by
  have h0 : MDiff fun w => F w 0 := by simpa using (hF 1).2 0 one_pos
  have h1 : MDiff fun w => (F w 0)⁻¹ := by
    convert (mdifferentiable_const (c := (1 : ℂ))).div h0 hNonzero using 2
    simp
  refine HasHolomorphicTaylorCoeffs.of_deriv_step (fun w => ((hF 0).1 w).inv (hNonzero w)) h1 (fun i hi => ?_) i
  refine (((HasHolomorphicTaylorCoeffs.const (f := fun _ => (-1 : ℂ)) analyticAt_const).mul
    (hF (i + 1)).deriv_of_succ).mul (hi.pow 2)).congr fun w => ?_
  filter_upwards [((hF 0).1 w).eventually_analyticAt,
    ((hF 0).1 w).continuousAt.eventually_ne (hNonzero w)] with z hz hZero
  rw [deriv_inv'' hz.differentiableAt hZero, Pi.inv_apply]
  field_simp

private theorem HasHolomorphicTaylorCoeffs.zpow_of_ne_zero (hF : ∀ i, HasHolomorphicTaylorCoeffs i F) (hNonzero : ∀ w, F w 0 ≠ 0) (n : ℤ) (i : ℕ) :
    HasHolomorphicTaylorCoeffs i fun w z => F w z ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using (hF i).pow m
  · simpa using (HasHolomorphicTaylorCoeffs.inv_of_ne_zero3 hF hNonzero i).pow m

private theorem HasHolomorphicTaylorCoeffs.tsum_power_series {a : ℕ → ℍ → ℂ} (ha : ∀ n, MDiff (a n))
    (hs : ∀ w, ∃ z₀ : ℂ, z₀ ≠ 0 ∧ Summable fun n => a n w * z₀ ^ n) :
    HasHolomorphicTaylorCoeffs i fun w z => ∑' n, a n w * z ^ n := by
  choose z₀ h₀ hs using hs
  refine ⟨fun w => (analyticAt_tsum_iteratedDeriv (h₀ w) (hs w)).1, fun j _ => ?_⟩
  simp only [fun w => (analyticAt_tsum_iteratedDeriv (h₀ w) (hs w)).2 j]
  exact mdifferentiable_const.mul (ha j)

end IsChartAtlas

private theorem eventually_hasSum_taylor_qParam {h : ℝ} (hh : 0 < h) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ τ : ℍ in atImInfty,
      HasSum (fun n => (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * qParam h τ ^ n) (f (qParam h τ)) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  filter_upwards [(qParam_tendsto_atImInfty hh).eventually (Metric.ball_mem_nhds 0 hr)] with τ hτ
  convert Complex.hasSum_taylorSeries_on_ball
    (fun z hz => (hball z hz).differentiableAt.differentiableWithinAt) hτ using 2 with n
  simp only [sub_zero, smul_eq_mul]
  ring

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p}

private theorem qParam_one_eq_pow (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem mdiff_modularJ : MDiff modularJ :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

private theorem exists_analytic_j_expansion : ∃ J : ℂ → ℂ, AnalyticAt ℂ J 0 ∧ J 0 = 1 ∧
    ∀ τ : ℍ, J (qParam p τ) = qParam p τ ^ p * modularJ τ := by
  obtain ⟨a, ha0, -, ha⟩ := ModularForm.exists_integral_q_times_j_expansion
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨han, hd⟩ := analyticAt_tsum_iteratedDeriv (qParam_ne_zero _) (ha I).summable
  refine ⟨fun z => ∑' n, (a n : ℂ) * (z ^ p) ^ n,
    han.comp_of_eq (analyticAt_id.pow p) (zero_pow hp), ?_, fun τ => ?_⟩
  · simpa [zero_pow hp, ha0] using hd 0
  · simp only [← qParam_one_eq_pow]
    exact (ha τ).tsum_eq

private theorem exists_analytic_discriminant_expansion : ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0 = 1 ∧
    ∀ τ : ℍ, ModularForm.discriminant τ = qParam p τ ^ p * D (qParam p τ) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have han := (ModularForm.differentiableOn_tprod_one_sub_pow_pow 24).analyticAt
    (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  refine ⟨fun z => ∏' n, (1 - (z ^ p) ^ (n + 1)) ^ 24,
    han.comp_of_eq (analyticAt_id.pow p) (zero_pow hp), by simp [zero_pow hp], fun τ => ?_⟩
  simp only [← qParam_one_eq_pow]
  exact ModularForm.discriminant_eq_q_prod τ

private theorem eventually_modularJ_ne (τ₂ : ℍ) : ∀ᶠ τ₁ in atImInfty, modularJ τ₁ ≠ modularJ τ₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨J, hIndexJ, hJNonneg, hSpanLe⟩ := exists_analytic_j_expansion (p := 2)
  have hc : ContinuousAt (fun z => J z - z ^ 2 * modularJ τ₂) 0 := hIndexJ.continuousAt.sub (by fun_prop)
  filter_upwards [(qParam_tendsto_atImInfty (h := (2 : ℕ)) (by norm_num)).eventually
    (hc.eventually_ne (y := 0) (by simp [hJNonneg]))] with τ₁ h₁ h
  exact h₁ (by rw [hSpanLe, h, sub_self])

private theorem IsAdmissibleData.exists_holomorphic_qExpansion_modularRatio (H : IsAdmissibleData t N₀ m₀ c F) (ht : t ≠ 0)
    (hψ : ψ.IsAdmissible13 t) {A : ℕ} (hA : secondCuspOrder 0 c ψ m₀ N₀ ≤ A) :
    ∃ Φ : ℍ → ℂ → ℂ, (∀ i, HasHolomorphicTaylorCoeffs i Φ) ∧ ∀ τ₂ : ℍ, ∀ᶠ τ₁ : ℍ in atImInfty,
      Φ τ₂ (qParam p τ₁) = qParam p τ₁ ^ A * modularRatio c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨h, hRegular7, -, hlog⟩ := H.exists_log_expansion_partialProduct
  obtain ⟨J, hIndexJ, hJNonneg, hSpanLe⟩ := exists_analytic_j_expansion (p := p)
  obtain ⟨D, hD, hD0, hDerivAux2⟩ := exists_analytic_discriminant_expansion (p := p)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hA)
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hRealization := fun τ₂ => eventually_atImInfty_of_exists (hlog ψ hψ τ₂)
  have hs : MDiff fun w : ℍ => (p : ℂ) ^ (12 * cuspOrder 0 c ψ none) * scaledDiscriminantProduct 1 c ψ N₀ w :=
    mdifferentiable_const.mul (mdifferentiable_const.mul (mdiff_chartProduct _))
  obtain ⟨L, hL, hLamDeg⟩ : ∃ L : ℂ → ℂ, AnalyticAt ℂ L 0 ∧ ∀ τ : ℍ,
      L (qParam p τ) = qParam p τ ^ (-discriminantProductOrder (ext 0 ψ N₀)) * discriminantRatioProduct (ext 0 ψ N₀) τ := by
    obtain ⟨V, hV, -⟩ := exists_equivariant_chart_series (p := p)
    exact ⟨_, (analyticAt_tsum_iteratedDeriv (qParam_ne_zero _) ((hV _).2 I).summable).1, fun τ => ((hV _).2 τ).tsum_eq⟩
  have hSeriesSpec : ∀ i, HasHolomorphicTaylorCoeffs i fun w z => ∑' M, h ψ M w * z ^ M := fun i =>
    HasHolomorphicTaylorCoeffs.tsum_power_series (hRegular7 ψ) fun w => (hRealization w).exists.elim fun τ hτ => ⟨_, qParam_ne_zero _, hτ.1⟩
  have hj : ∀ i, HasHolomorphicTaylorCoeffs i fun w z => J z - z ^ p * modularJ w := fun i =>
    (HasHolomorphicTaylorCoeffs.const hIndexJ).sub2 ((HasHolomorphicTaylorCoeffs.const (analyticAt_id.pow p)).mul
      (HasHolomorphicTaylorCoeffs.const_fun mdiff_modularJ))
  have hD' : AnalyticAt ℂ
      (fun z => z ^ a * ((p : ℂ) ^ (12 * ext 0 ψ N₀ none) * L z) * (D z ^ c ψ 0 0)⁻¹) 0 :=
    ((analyticAt_id.pow a).mul (analyticAt_const.mul hL)).mul
      ((hD.zpow (by simp [hD0])).inv (by simp [hD0]))
  refine ⟨_, fun i => (((HasHolomorphicTaylorCoeffs.const hD').mul ((HasHolomorphicTaylorCoeffs.exp hSeriesSpec i).pow 24)).mul
    (HasHolomorphicTaylorCoeffs.const_fun hs)).mul (HasHolomorphicTaylorCoeffs.zpow_of_ne_zero hj (fun w => by simp [hJNonneg, hp])
      (-jExponent c ψ m₀) i), fun τ₂ => (hRealization τ₂).mono fun τ₁ h₁ => ?_⟩
  have hT : qParam p τ₁ ≠ 0 := qParam_ne_zero _
  have hExp : qParam p τ₁ ^ a * qParam p τ₁ ^ (-discriminantProductOrder (ext 0 ψ N₀)) = qParam p τ₁ ^ A *
      qParam p τ₁ ^ firstCuspOrder c ψ m₀ N₀ * (qParam p τ₁ ^ p) ^ jExponent c ψ m₀ := by
    simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hT]
    congr 1
    rw [← ha, secondCuspOrder, firstCuspOrder, chartOrder_add]
    push_cast
    ring
  have hE : (qParam p τ₁ ^ p) ^ jExponent c ψ m₀ ≠ 0 := zpow_ne_zero _ (pow_ne_zero _ hT)
  have hDNe2 : D (qParam p τ₁) ≠ 0 := fun h0 =>
    ModularForm.discriminant_ne_zero τ₁ (by rw [hDerivAux2, h0, mul_zero])
  have hK : D (qParam p τ₁) ^ c ψ 0 0 ≠ 0 := zpow_ne_zero _ hDNe2
  rw [H.modularRatio_eq_product_formula hψ, (div_eq_iff (pow_ne_zero p hT)).2 ((hDerivAux2 τ₁).trans (mul_comm _ _))]
  generalize D (qParam p τ₁) ^ c ψ 0 0 = k at hK ⊢
  have hO := zpow_ne_zero (-discriminantProductOrder (ext 0 ψ N₀)) hT
  rw [← h₁.2, hSpanLe, ← mul_sub, _root_.zpow_neg, mul_zpow, hLamDeg, (eq_div_iff hO).mpr hExp,
    mul_inv, div_eq_mul_inv _ ((modularJ τ₁ - modularJ τ₂) ^ jExponent c ψ m₀)]
  generalize ((modularJ τ₁ - modularJ τ₂) ^ jExponent c ψ m₀)⁻¹ = K
  generalize qParam p τ₁ ^ (-discriminantProductOrder (ext 0 ψ N₀)) = O at hO ⊢
  generalize (qParam p τ₁ ^ p) ^ jExponent c ψ m₀ = E at hE ⊢
  field_simp

private theorem hasSum_iterated_of_bivariate {s : (Fin 2 →₀ ℕ) → ℂ} {x y v : ℂ} (hx : x ≠ 0)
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

theorem IsAdmissibleData.exists_rational_generator_expansion (H : IsAdmissibleData t N₀ m₀ c F) (hp : 37 ≤ p)
    (ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → ∀ k, secondCuspOrder k c ψ m₀ N₀ ≤ A) :
    ∃ (degreeBound3 : LevelSubspace p → ℕ → ℍ → ℂ) (S : LevelSubspace p → MvPowerSeries (Fin 2) (cyclotomicIntegers p)),
      ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → HasDoubleQExpansion A (modularRatio c ψ m₀ N₀) (S ψ) ∧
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
  obtain ⟨G, hG, -⟩ := H.exists_galois_series ht hA
  choose! Φ hΦ hQAux16 using fun (ψ : LevelSubspace p) (hψ : ψ.IsAdmissible13 t) =>
    H.exists_holomorphic_qExpansion_modularRatio ht hψ (hA ψ hψ 0)
  obtain ⟨degreeBound3, hrf⟩ : ∃ degreeBound3 : LevelSubspace p → ℕ → ℍ → ℂ,
      ∀ ψ k τ, degreeBound3 ψ k τ = (k ! : ℂ)⁻¹ * iteratedDeriv k (Φ ψ τ) 0 := ⟨_, fun _ _ _ => rfl⟩
  have hsum : ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → ∀ τ₂ : ℍ, ∀ᶠ τ₁ : ℍ in atImInfty,
      HasSum (fun k => degreeBound3 ψ k τ₂ * qParam p τ₁ ^ k)
        (qParam p τ₁ ^ A * modularRatio c ψ m₀ N₀ τ₁ τ₂) := fun ψ hψ τ₂ => by
    filter_upwards [eventually_hasSum_taylor_qParam hp0 ((hΦ ψ hψ 0).1 τ₂), hQAux16 ψ hψ τ₂] with τ₁ h₁ h₂
    simpa only [hrf, h₂] using h₁
  have hDistEq : ∀ ψ : LevelSubspace p, ψ.IsAdmissible13 t → ∀ (g : SL(2, ℤ)) (k : ℕ) τ,
      degreeBound3 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ) =
        if (k : ℤ) < firstCuspOrder c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          firstCuspOrder c ψ m₀ N₀ then 0
        else degreeBound3 ψ ((k : ℤ) - (firstCuspOrder c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ -
          firstCuspOrder c ψ m₀ N₀)).toNat τ := fun ψ hψ g k τ => by
    refine qExpansion_coeff_shift hp0
      (a := fun k => degreeBound3 (g.1.map ((↑) : ℤ → ZMod p) * ψ) k (g • τ)) ?_ (hsum ψ hψ τ) k
    filter_upwards [hsum _ (hψ.map_SL2Z_mul g) (g • τ),
      eventually_atImInfty_of_exists (H.exists_modularRatio_transform ht hψ g τ)] with τ₁ h₁ h₂
    rwa [h₂, mul_left_comm] at h₁
  refine ⟨degreeBound3, fun ψ => truncatedSeries c ψ m₀ * G ψ, fun ψ hψ => ⟨hG ψ hψ, fun k => ?_, hDistEq ψ hψ,
    fun τ₂ => exists_im_bound_of_eventually ((hsum ψ hψ τ₂).mono fun τ₁ h₁ _ => h₁)⟩⟩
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
    rw [hT, LevelSubspace.one_mul2, modular_T_zpow_smul, sub_self, Int.cast_natCast] at h1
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
      (eventually_modularJ_ne τ₂)).mono fun τ₁ h₁ => hasSum_iterated_of_bivariate (qParam_ne_zero _) (h₁.1 h₁.2)
    have heq := qExpansion_coeff_unique2 hp0 (hrows.mono fun τ₁ h₁ => h₁.2)
      (c := fun k => qParam p τ₂ ^ A * degreeBound3 ψ k τ₂) ((hsum ψ hψ τ₂).mono fun τ₁ h₁ => by
        convert h₁.mul_left (qParam p τ₂ ^ A) using 1
        · funext n
          ring
        · ring)
    obtain ⟨τ₁, h₁⟩ := hrows.exists
    have h₃ := (h₁.1 k).hasSum
    rwa [congrFun heq k] at h₃

end LargeGaloisImages.E
