/- Reading edition
Shows Wronskian-type combinations of theta functions and their partial derivatives are
level 2M² theta functions, then combines this with product spanning to express derivatives
of theta ratios as polynomials in theta ratios.
-/

module
public import P.AbelianHeights.T.ThetaRatioLocalAlgebra
public import P.AbelianHeights.L.LevelSquareThetaSpanByCharacteristics
public import P.AbelianHeights.T.ThetaProductsFramesAndAuxiliaryBoundsPart2
public import P.AbelianHeights.T.ThetaSeriesAnalyticExpansion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

variable {g : ℕ}



private def finToIntVec {M : ℕ} (q : Fin g → Fin M) : Fin g → ℤ := fun j => ((q j : ℕ) : ℤ)

private lemma intVecToComplex_smul (m : ℤ) (u : Fin g → ℤ) :
    intVecToComplex2 (m • u) = (m : ℂ) • intVecToComplex2 u := by
  ext j; simp [intVecToComplex2]

private lemma intVecToComplex_dotProduct (u v : Fin g → ℤ) :
    intVecToComplex2 u ⬝ᵥ intVecToComplex2 v = ((u ⬝ᵥ v : ℤ) : ℂ) := by
  simp [intVecToComplex2, dotProduct]

private lemma characteristicFraction_eq_smul {M : ℕ} (a : Fin g → Fin M) :
    characteristicFraction M a = (M : ℂ)⁻¹ • intVecToComplex2 (finToIntVec a) := by
  ext j; simp [characteristicFraction, intVecToComplex2, finToIntVec, div_eq_inv_mul]

private lemma exp_add_int_mul_two_pi_I (x : ℂ) (k : ℤ) : exp (x + k * (2 * Real.pi * I)) = exp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def thetaPartialDeriv (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g)
    (c : ThetaCharacteristic g M) (w : Fin g → ℂ) : ℂ :=
  fderiv ℂ (fun x => thetaSeries M τ x c) w (Pi.single k 1)

private def thetaWronskian (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g)
    (b c : ThetaCharacteristic g M) (w : Fin g → ℂ) : ℂ :=
  thetaSeries M τ w b * thetaPartialDeriv M τ k c w - thetaSeries M τ w c * thetaPartialDeriv M τ k b w

private lemma theta_add_period_lattice {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : ThetaCharacteristic g M) (q : Fin g → ℤ) (w : Fin g → ℂ) :
    thetaSeries M τ (w + intVecToComplex2 ((M : ℤ) • q)) c = thetaSeries M τ w c := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [theta_series_eq_complex_characteristic, theta_series_eq_complex_characteristic, theta_translate_int]
  refine (congrArg (· * _) ?_).trans (one_mul _)
  rw [← Complex.exp_int_mul_two_pi_mul_I (finToIntVec c.1 ⬝ᵥ q)]
  congr 1
  rw [characteristicFraction_eq_smul, intVecToComplex_smul, smul_dotProduct, dotProduct_smul, intVecToComplex_dotProduct]
  simp only [smul_eq_mul, Int.cast_natCast]
  field_simp

private lemma theta_series_add_level_tau_mul_vec {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (c : ThetaCharacteristic g M) (p : Fin g → ℤ) (w : Fin g → ℂ) :
    thetaSeries M τ (w + τ *ᵥ intVecToComplex2 ((M : ℤ) • p)) c =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (intVecToComplex2 p ⬝ᵥ τ *ᵥ intVecToComplex2 p)) +
        ((-(2 * Real.pi * I * M)) • intVecToComplex2 p) ⬝ᵥ w) * thetaSeries M τ w c := by
  have hM : (M : ℂ) ≠ 0 := NeZero.ne _
  rw [theta_series_eq_complex_characteristic, theta_series_eq_complex_characteristic,
    theta_translate_period hτ]
  congr 1
  rw [← exp_add_int_mul_two_pi_I _ (p ⬝ᵥ finToIntVec c.2)]
  congr 1
  rw [characteristicFraction_eq_smul, intVecToComplex_smul]
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_add, smul_eq_mul,
    Int.cast_natCast, intVecToComplex_dotProduct]
  field_simp
  ring

private lemma fderiv_of_quasiperiodic {F : (Fin g → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (v μ : Fin g → ℂ) (κ : ℂ) (h : ∀ w, F (w + v) = exp (κ + μ ⬝ᵥ w) * F w) (w e : Fin g → ℂ) :
    fderiv ℂ F (w + v) e = exp (κ + μ ⬝ᵥ w) * (fderiv ℂ F w e + (μ ⬝ᵥ e) * F w) := by
  have hShiftEq : (fun x => F (x + v)) = fun x => exp (κ + μ ⬝ᵥ x) * F x := funext h
  have h1 := fderiv_comp_add_right (𝕜 := ℂ) (f := F) (x := w) v
  rw [hShiftEq] at h1
  rw [← h1]
  set L : (Fin g → ℂ) →L[ℂ] ℂ := ∑ j, μ j • ContinuousLinearMap.proj j with hDerivEq16
  have hL : ∀ x, L x = μ ⬝ᵥ x := fun x => by
    simp [hDerivEq16, dotProduct]
  have hDeriv30 : HasFDerivAt (fun x => κ + μ ⬝ᵥ x) L w := by
    have hLinEq : (fun x => κ + μ ⬝ᵥ x) = fun x => κ + L x := funext fun x => by rw [hL]
    rw [hLinEq]
    exact (L.hasFDerivAt).const_add κ
  have hd := hDeriv30.cexp.mul (hF w).hasFDerivAt
  rw [show (fun x => exp (κ + μ ⬝ᵥ x) * F x) = (fun x => exp (κ + μ ⬝ᵥ x)) * F from rfl, hd.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hL]
  ring

private lemma differentiable_theta {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (c : ThetaCharacteristic g M) : Differentiable ℂ fun w => thetaSeries M τ w c :=
  differentiableOn_univ.mp (analyticOnNhd_theta_series2 g M τ hτ c).differentiableOn

private lemma differentiable_thetaPartialDeriv {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (k : Fin g) (c : ThetaCharacteristic g M) :
    Differentiable ℂ (thetaPartialDeriv M τ k c) := by
  have h := differentiableOn_univ.mp ((analyticOnNhd_theta_series2 g M τ hτ c).fderiv).differentiableOn
  exact h.clm_apply (differentiable_const _)

private lemma thetaWronskian_add_period {M : ℕ} [NeZero M] (τ : Matrix (Fin g) (Fin g) ℂ)
    (k : Fin g) (b c : ThetaCharacteristic g M) (q : Fin g → ℤ) (w : Fin g → ℂ) :
    thetaWronskian M τ k b c (w + intVecToComplex2 ((M : ℤ) • q)) = thetaWronskian M τ k b c w := by
  have hPeriodic14 : ∀ d : ThetaCharacteristic g M,
      thetaPartialDeriv M τ k d (w + intVecToComplex2 ((M : ℤ) • q)) = thetaPartialDeriv M τ k d w := by
    intro d
    unfold thetaPartialDeriv
    rw [← fderiv_comp_add_right]
    simp only [theta_add_period_lattice]
  unfold thetaWronskian
  rw [hPeriodic14, hPeriodic14, theta_add_period_lattice, theta_add_period_lattice]

private lemma thetaWronskian_add_tau_period {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (k : Fin g) (b c : ThetaCharacteristic g M) (p : Fin g → ℤ) (w : Fin g → ℂ) :
    thetaWronskian M τ k b c (w + τ *ᵥ intVecToComplex2 ((M : ℤ) • p)) =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (intVecToComplex2 p ⬝ᵥ τ *ᵥ intVecToComplex2 p)) +
        ((-(2 * Real.pi * I * M)) • intVecToComplex2 p) ⬝ᵥ w) ^ 2 * thetaWronskian M τ k b c w := by
  have hPeriodic14 : ∀ d : ThetaCharacteristic g M, thetaPartialDeriv M τ k d (w + τ *ᵥ intVecToComplex2 ((M : ℤ) • p)) =
      exp (-(Real.pi * I * (M : ℂ) ^ 2 * (intVecToComplex2 p ⬝ᵥ τ *ᵥ intVecToComplex2 p)) +
        ((-(2 * Real.pi * I * M)) • intVecToComplex2 p) ⬝ᵥ w) * (thetaPartialDeriv M τ k d w +
          (((-(2 * Real.pi * I * M)) • intVecToComplex2 p) ⬝ᵥ Pi.single k 1) * thetaSeries M τ w d) :=
    fun d => fderiv_of_quasiperiodic (differentiable_theta hτ d) _ _ _
      (fun x => theta_series_add_level_tau_mul_vec hτ.1 d p x) w _
  unfold thetaWronskian
  rw [hPeriodic14, hPeriodic14, theta_series_add_level_tau_mul_vec hτ.1, theta_series_add_level_tau_mul_vec hτ.1]
  ring

private lemma thetaWronskian_isThetaFunction {M : ℕ} [NeZero M] {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (k : Fin g) (b c : ThetaCharacteristic g M) :
    isThetaFunctionOfLevel (M ^ 2 + M ^ 2) τ fun z => thetaWronskian M τ k b c ((M : ℂ) • z) := by
  have hW : Differentiable ℂ fun w => thetaWronskian M τ k b c w := by
    simp only [thetaWronskian]
    exact ((differentiable_theta hτ b).mul (differentiable_thetaPartialDeriv hτ k c)).sub
      ((differentiable_theta hτ c).mul (differentiable_thetaPartialDeriv hτ k b))
  have hs : Differentiable ℂ fun z : Fin g → ℂ => (M : ℂ) • z := by fun_prop
  refine ⟨hW.comp hs, fun m z => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [smul_add, show (M : ℂ) • intVecToComplex2 m = intVecToComplex2 ((M : ℤ) • m) by
      rw [intVecToComplex_smul, Int.cast_natCast], thetaWronskian_add_period]
  · beta_reduce
    rw [smul_add, show (M : ℂ) • (τ *ᵥ intVecToComplex2 m) = τ *ᵥ intVecToComplex2 ((M : ℤ) • m) by
      rw [intVecToComplex_smul, Int.cast_natCast, mulVec_smul], thetaWronskian_add_tau_period hτ, sq,
      ← Complex.exp_add]
    congr 2
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
    push_cast
    ring

private lemma exists_poly_ratio_of_product_space {M : ℕ} [NeZero M]
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (b : ThetaCharacteristic g M)
    {F : (Fin g → ℂ) → ℂ} (hF : F ∈ productSpan2 (M ^ 2) (M ^ 2) τ) :
    ∃ P : MvPolynomial (ThetaCharacteristic g M) ℂ, ∀ z, thetaSeries M τ ((M : ℂ) • z) b ≠ 0 →
      F z = thetaSeries M τ ((M : ℂ) • z) b ^ 2 * eval (fun a =>
        thetaSeries M τ ((M : ℂ) • z) a / thetaSeries M τ ((M : ℂ) • z) b) P := by
  have hDeriv30 : ∀ f ∈ Submodule.span ℂ
      (Set.range fun c : ThetaCharacteristic g M => fun z => thetaSeries M τ ((M : ℂ) • z) c),
      ∃ P : MvPolynomial (ThetaCharacteristic g M) ℂ, ∀ z, thetaSeries M τ ((M : ℂ) • z) b ≠ 0 →
        f z = thetaSeries M τ ((M : ℂ) • z) b * eval (fun a =>
          thetaSeries M τ ((M : ℂ) • z) a / thetaSeries M τ ((M : ℂ) • z) b) P := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨X a, fun z hz => by simp [mul_div_cancel₀ _ hz]⟩
    | zero => exact ⟨0, fun z _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP⟩ := hx
      obtain ⟨Q, hQ⟩ := hy
      exact ⟨P + Q, fun z hz => by simp [hP z hz, hQ z hz, mul_add]⟩
    | smul s x _ hx =>
      obtain ⟨P, hP⟩ := hx
      exact ⟨C s * P, fun z hz => by simp [hP z hz]; ring⟩
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, h, hf, hh, rfl⟩ := hx
    obtain ⟨P, hP⟩ := hDeriv30 f (mem_span_theta_of_level_sq hτ hf)
    obtain ⟨Q, hQ⟩ := hDeriv30 h (mem_span_theta_of_level_sq hτ hh)
    exact ⟨P * Q, fun z hz => by simp [hP z hz, hQ z hz]; ring⟩
  | zero => exact ⟨0, fun z _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P + Q, fun z hz => by simp [hP z hz, hQ z hz, mul_add]⟩
  | smul s x _ hx =>
    obtain ⟨P, hP⟩ := hx
    exact ⟨C s * P, fun z hz => by simp [hP z hz]; ring⟩

private lemma fderiv_div_apply3 {c d : (Fin g → ℂ) → ℂ} {w : Fin g → ℂ}
    (hc : DifferentiableAt ℂ c w) (hd : DifferentiableAt ℂ d w) (hw : d w ≠ 0) (e : Fin g → ℂ) :
    fderiv ℂ (fun x => c x / d x) w e =
      (d w * fderiv ℂ c w e - c w * fderiv ℂ d w e) / d w ^ 2 := by
  have hinv := (hasDerivAt_inv hw).comp_hasFDerivAt w hd.hasFDerivAt
  have key : HasFDerivAt (fun x => c x / d x)
      (c w • ((-(d w ^ 2)⁻¹) • fderiv ℂ d w) + (d w)⁻¹ • fderiv ℂ c w) w := by
    refine (hc.hasFDerivAt.mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp [div_eq_mul_inv]
  rw [key.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem theta_ratio_derivatives_polynomial : thetaRatioPolynomialDerivatives := by
  intro g
  obtain ⟨N₀, hN₀⟩ := theta_mem_product_span_large_degrees g
  refine ⟨max N₀ 1, by omega, fun M hM hdvd τ hτ b c k => ?_⟩
  have : NeZero M := ⟨hM.ne'⟩
  have hMNeZero : (M : ℂ) ≠ 0 := NeZero.ne _
  have hle : N₀ ≤ M ^ 2 := by
    have h1 := Nat.le_of_dvd hM hdvd
    have h2 : M ≤ M ^ 2 := Nat.le_self_pow two_ne_zero M
    omega
  obtain ⟨P, hP⟩ := exists_poly_ratio_of_product_space hτ b
    (hN₀ (M ^ 2) (M ^ 2) hle hle τ hτ _ (thetaWronskian_isThetaFunction hτ k b c))
  refine ⟨P, fun w hw => ?_⟩
  have hw' : (M : ℂ) • ((M : ℂ)⁻¹ • w) = w := by
    rw [smul_smul, mul_inv_cancel₀ hMNeZero, one_smul]
  have h := hP ((M : ℂ)⁻¹ • w) (by rwa [hw'])
  simp only [hw'] at h
  rw [fderiv_div_apply3 ((differentiable_theta hτ c) w)
    ((differentiable_theta hτ b) w) hw]
  have hW : thetaSeries M τ w b * fderiv ℂ (fun x => thetaSeries M τ x c) w (Pi.single k 1) -
      thetaSeries M τ w c * fderiv ℂ (fun x => thetaSeries M τ x b) w (Pi.single k 1) =
        thetaWronskian M τ k b c w := rfl
  rw [hW, h]
  field_simp

end ArithmeticCore.AbelianHeights2
