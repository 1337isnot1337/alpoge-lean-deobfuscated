/- Reading edition
Proves algebraic independence of theta ratios with nonvanishing Wronskian over complex
numbers, descends polynomial ideal membership from complex coefficients to a subfield,
handles homogenization and level doubling, and deduces a transcendence basis of theta
ratios.
-/

module
public import P.AbelianHeights.T.ThetaJacobianIdentityReductions
public import P.AbelianHeights.T.ThetaFunctionFieldDescent
public import P.AbelianHeights.T.ThetaSeriesAnalyticExpansion
public import P.AbelianHeights.T.ThetaIdealHomogeneity

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private lemma mem_theta_relation_ideal_iff {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (P : MvPolynomial (ThetaCharacteristic g M) L) :
    P ∈ thetaRelationIdeal L i τ M ↔ ∀ z, eval₂ i (fun c => thetaSeries M τ z c) P = 0 := by
  rw [thetaRelationIdeal, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
    (fun c z => thetaSeries M τ z c) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
      (fun c z => thetaSeries M τ z c) P) z = eval₂ i (fun c => thetaSeries M τ z c) P := h
  rw [Pi.zero_apply, h']

private lemma exists_homogenization_eval {L : Type} [Field L] (p : MvPolynomial (Fin g) L) :
    ∃ (H : MvPolynomial (Option (Fin g)) L) (D : ℕ), ∀ (K : Type) [Field K] (φ : L →+* K)
      (u : Option (Fin g) → K), u none ≠ 0 →
        eval₂ φ u H = u none ^ D * eval₂ φ (fun j => u (some j) / u none) p := by
  refine ⟨∑ m ∈ p.support, C (p.coeff m) * X none ^ (p.totalDegree - ∑ j, m j) *
      ∏ j, X (some j) ^ m j, p.totalDegree, fun K _ φ u hu => ?_⟩
  rw [eval₂_eq' φ _ p, Finset.mul_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : ∑ j, m j ≤ p.totalDegree := by
    have := le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod, div_pow,
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  field_simp

private lemma clm_apply_eq_sum_single {n : ℕ} (T : (Fin n → ℂ) →L[ℂ] ℂ) (v : Fin n → ℂ) :
    T v = ∑ k, v k * T (Pi.single k 1) := by
  conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : Fin n → ℂ) by
    ext j; simp [Pi.single_apply]]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma mv_poly_eq_zero_of_eval_on_open {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (U : Set (Fin n → ℂ)) (hU : IsOpen U) (hNonzero : U.Nonempty) (h : ∀ w ∈ U, eval w p = 0) :
    p = 0 := by
  obtain ⟨a, ha⟩ := hNonzero
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
  have hinf : ∀ j : Fin n, (Metric.ball (a j) ε).Infinite := fun j =>
    infinite_of_mem_nhds (a j) (Metric.ball_mem_nhds (a j) hε)
  refine MvPolynomial.funext_set (fun j => Metric.ball (a j) ε) hinf fun x hx => ?_
  rw [map_zero]
  exact h x (hball (by rwa [ball_pi a hε]))

private lemma continuous_theta_wronskian {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (I : Option (Fin g) → ThetaCharacteristic g M) : Continuous fun z => thetaWronskianDet M τ z I := by
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => thetaSeries M τ z c) Set.univ :=
    fun c => analyticOnNhd_theta_series2 g M τ hτ c
  unfold thetaWronskianDet
  refine Continuous.matrix_det ?_
  refine continuous_pi fun s => continuous_pi fun t => ?_
  cases t with
  | none => simpa using continuousOn_univ.mp (hA (I s)).continuousOn
  | some j =>
    simpa using (continuousOn_univ.mp (hA (I s)).fderiv.continuousOn).clm_apply continuous_const

private lemma eq_zero_of_eval_theta_ratios_zero {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (I : Option (Fin g) → ThetaCharacteristic g M) (hW : ∃ z, thetaWronskianDet M τ z I ≠ 0)
    (p : MvPolynomial (Fin g) ℂ)
    (hp : ∀ z, thetaSeries M τ z (I none) ≠ 0 →
      eval (fun j => thetaSeries M τ z (I (some j)) / thetaSeries M τ z (I none)) p = 0) :
    p = 0 := by
  classical
  have hA : ∀ c, AnalyticOnNhd ℂ (fun z => thetaSeries M τ z c) Set.univ :=
    fun c => analyticOnNhd_theta_series2 g M τ hτ c
  have hcont : ∀ c, Continuous fun z => thetaSeries M τ z c :=
    fun c => continuousOn_univ.mp (hA c).continuousOn
  obtain ⟨z0, hZ0⟩ := hW
  have hopen : IsOpen {z | thetaWronskianDet M τ z I ≠ 0} :=
    isOpen_ne_fun (continuous_theta_wronskian hτ I) continuous_const
  obtain ⟨basePoint, hDetNeZero, hThetaNeZero⟩ :
      ∃ basePoint, thetaWronskianDet M τ basePoint I ≠ 0 ∧ thetaSeries M τ basePoint (I none) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hThetaEventuallyZero : (fun z => thetaSeries M τ z (I none)) =ᶠ[nhds z0] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hZ0] with z hz using hcon z hz
    apply hZ0
    unfold thetaWronskianDet
    apply Matrix.det_eq_zero_of_row_eq_zero none
    intro t
    cases t with
    | none => simpa using hThetaEventuallyZero.eq_of_nhds
    | some k => simp [hThetaEventuallyZero.fderiv_eq]
  set thetaZero : (Fin g → ℂ) → ℂ := fun z => thetaSeries M τ z (I none) with hθ₀
  set R : (Fin g → ℂ) → Fin g → ℂ := fun z j =>
    thetaSeries M τ z (I (some j)) / thetaSeries M τ z (I none) with hR
  have hRAnalytic : AnalyticAt ℂ R basePoint :=
    AnalyticAt.pi fun j => ((hA _) basePoint (Set.mem_univ _)).div ((hA _) basePoint (Set.mem_univ _)) hThetaNeZero
  set D := fderiv ℂ R basePoint with hD
  have hRDeriv : HasFDerivAt R D basePoint := hRAnalytic.differentiableAt.hasFDerivAt
  have hDInj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v hWitness
    by_contra hEvalNeZero3
    have hDerivEq : ∀ j : Fin g, thetaZero basePoint * fderiv ℂ (fun w => thetaSeries M τ w (I (some j))) basePoint v =
        thetaSeries M τ basePoint (I (some j)) * fderiv ℂ thetaZero basePoint v := by
      intro j
      have hRjDeriv : HasFDerivAt (fun w => R w j) ((ContinuousLinearMap.proj j).comp D) basePoint :=
        hasFDerivAt_pi'.1 hRDeriv j
      have h0d : HasFDerivAt thetaZero (fderiv ℂ thetaZero basePoint) basePoint :=
        ((hA _) basePoint (Set.mem_univ _)).differentiableAt.hasFDerivAt
      have hProdDeriv : HasFDerivAt (fun w => R w j * thetaZero w)
          (R basePoint j • fderiv ℂ thetaZero basePoint + thetaZero basePoint • (ContinuousLinearMap.proj j).comp D) basePoint :=
        hRjDeriv.mul h0d
      have heq : (fun w => R w j * thetaZero w) =ᶠ[nhds basePoint]
          fun w => thetaSeries M τ w (I (some j)) := by
        filter_upwards [(isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds hThetaNeZero]
          with w hw
        simp only [hR, hθ₀]
        exact div_mul_cancel₀ _ hw
      rw [← heq.fderiv_eq, hProdDeriv.fderiv]
      have hDvZero : (D v) j = 0 := by rw [hWitness]; rfl
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hDvZero, smul_eq_mul,
        mul_zero, add_zero]
      simp only [hR, hθ₀]
      field_simp
    apply hDetNeZero
    unfold thetaWronskianDet
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun t => t.elim (-(fderiv ℂ thetaZero basePoint v)) fun k => thetaZero basePoint * v k, ?_, ?_⟩
    · intro h0
      apply hEvalNeZero3
      funext k
      have := congr_fun h0 (some k)
      simpa [hThetaNeZero, hθ₀] using this
    · funext s
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_option,
        Option.elim, Pi.zero_apply]
      have hsum : ∑ k : Fin g, fderiv ℂ (fun w => thetaSeries M τ w (I s)) basePoint (Pi.single k 1) *
          (thetaZero basePoint * v k) = thetaZero basePoint * fderiv ℂ (fun w => thetaSeries M τ w (I s)) basePoint v := by
        rw [clm_apply_eq_sum_single _ v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      cases s with
      | none => simp only [hθ₀]; ring
      | some j => rw [hDerivEq j]; ring
  have hDSurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := (D : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ))).mp hDInj
  let E := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hDInj)
    (LinearMap.range_eq_top.mpr hDSurj)
  have hstrict : HasStrictFDerivAt R (E : (Fin g → ℂ) →L[ℂ] Fin g → ℂ) basePoint := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hRAnalytic.hasStrictFDerivAt
  have hV : {z | thetaZero z ≠ 0} ∈ nhds basePoint :=
    (isOpen_ne_fun (hcont (I none)) continuous_const).mem_nhds hThetaNeZero
  have hImageNhds : R '' {z | thetaZero z ≠ 0} ∈ nhds (R basePoint) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map hV
  obtain ⟨U, hUSub, hUo, hMemU6⟩ := mem_nhds_iff.mp hImageNhds
  refine mv_poly_eq_zero_of_eval_on_open p U hUo ⟨_, hMemU6⟩ fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := hUSub hw
  exact hp z hz

private def mapAdditiveCoeffs {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ) :
    MvPolynomial σ L :=
  ∑ m ∈ p.support, monomial m (φ (p.coeff m))

private lemma coeff_map_additive_coeffs {L σ : Type} [Field L] (φ : ℂ →+ L) (p : MvPolynomial σ ℂ)
    (n : σ →₀ ℕ) : (mapAdditiveCoeffs φ p).coeff n = φ (p.coeff n) := by
  classical
  unfold mapAdditiveCoeffs
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]

private lemma map_coeffs_add_add {L σ : Type} [Field L] (φ : ℂ →+ L) (p q : MvPolynomial σ ℂ) :
    mapAdditiveCoeffs φ (p + q) = mapAdditiveCoeffs φ p + mapAdditiveCoeffs φ q := by
  ext n
  simp [coeff_map_additive_coeffs]

private lemma map_coeffs_add_monomial {L σ : Type} [Field L] (φ : ℂ →+ L) (m : σ →₀ ℕ) (a : ℂ) :
    mapAdditiveCoeffs φ (monomial m a) = monomial m (φ a) := by
  classical
  ext n
  rw [coeff_map_additive_coeffs, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

private lemma map_coeffs_add_mul_map {L σ : Type} [Field L] (i : L →+* ℂ) (φ : ℂ →+ L)
    (hφ : ∀ a l, φ (a * i l) = φ a * l) (h : MvPolynomial σ ℂ) (q : MvPolynomial σ L) :
    mapAdditiveCoeffs φ (h * MvPolynomial.map i q) = mapAdditiveCoeffs φ h * q := by
  classical
  ext n
  rw [coeff_map_additive_coeffs, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [MvPolynomial.coeff_map, hφ, coeff_map_additive_coeffs]

private lemma map_coeffs_add_rename {L σ ι : Type} [Field L] (φ : ℂ →+ L) (f : σ → ι)
    (p : MvPolynomial σ ℂ) : mapAdditiveCoeffs φ (rename f p) = rename f (mapAdditiveCoeffs φ p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a => rw [rename_monomial, map_coeffs_add_monomial, map_coeffs_add_monomial, rename_monomial]
  | add p q hp hq => rw [map_add, map_coeffs_add_add, map_coeffs_add_add, hp, hq, map_add]

private lemma exists_rename_mem_ideal_of_map {L : Type} [Field L] (i : L →+* ℂ) {σ ι : Type}
    (f : σ → ι) (J : Ideal (MvPolynomial ι L)) (G : MvPolynomial σ ℂ) (hG : G ≠ 0)
    (hmem : rename f G ∈ Ideal.map (MvPolynomial.map i) J) :
    ∃ G' : MvPolynomial σ L, G' ≠ 0 ∧ rename f G' ∈ J := by
  classical
  let _ : Algebra L ℂ := i.toAlgebra
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hG
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual L ℂ, ψ (G.coeff m) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hm ((Module.forall_dual_apply_eq_zero_iff L (G.coeff m)).mp hcon)
  set φ : ℂ →+ L := ψ.toAddMonoidHom with hPhiEq4
  have hφ : ∀ a l, φ (a * i l) = φ a * l := by
    intro a l
    have hMulEqSmul : a * i l = l • a := by
      rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm]
    simp only [hPhiEq4, LinearMap.toAddMonoidHom_coe, hMulEqSmul, map_smul, smul_eq_mul, mul_comm]
  have key : ∀ x ∈ Ideal.map (MvPolynomial.map i) J, ∀ h, mapAdditiveCoeffs φ (h * x) ∈ J := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      intro h
      rw [map_coeffs_add_mul_map i φ hφ]
      exact J.mul_mem_left _ hq
    | zero =>
      intro h
      have : mapAdditiveCoeffs φ (h * 0) = 0 := by
        ext n
        simp [coeff_map_additive_coeffs]
      rw [this]
      exact J.zero_mem
    | add x y _ _ hx hy =>
      intro h
      rw [mul_add, map_coeffs_add_add]
      exact J.add_mem (hx h) (hy h)
    | smul a x _ hx =>
      intro h
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (h * a)
  refine ⟨mapAdditiveCoeffs φ G, fun h0 => hψ ?_, ?_⟩
  · have := congrArg (fun p => p.coeff m) h0
    simpa [coeff_map_additive_coeffs, hPhiEq4] using this
  · rw [← map_coeffs_add_rename]
    simpa using key _ hmem 1

private lemma homogeneous_component_rename2 {R : Type} [CommSemiring R] {σ ι : Type} (f : σ → ι)
    (P : MvPolynomial σ R) (d : ℕ) :
    homogeneousComponent d (rename f P) = rename f (homogeneousComponent d P) :=
  (rename_homogeneousComponent d P).symm

private lemma aeval_mul_of_is_homogeneous5 {L K σ : Type} [Field L] [Field K] [Algebra L K]
    {H : MvPolynomial σ L} {d : ℕ} (hH : H.IsHomogeneous d) (t : K) (u : σ → K) :
    aeval (fun o => t * u o) H = t ^ d * aeval u H := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hDegreeSum : ∑ i ∈ m.support, m i = d := by
    have := hH (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at this
    simpa [Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegreeSum]
  ring

private lemma aeval_dehomogenize_div {L K ι : Type} [Field L] [Field K] [Algebra L K]
    {H : MvPolynomial (Option ι) L} {d : ℕ} (hH : H.IsHomogeneous d) (u : Option ι → K)
    (hu : u none ≠ 0) :
    aeval (fun j => u (some j) / u none)
        (aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H) =
      (u none)⁻¹ ^ d * aeval u H := by
  have hcomp : aeval (fun j => u (some j) / u none)
      (aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H) =
      aeval (fun o => (u none)⁻¹ * u o) H := by
    change aeval _ (bind₁ _ H) = _
    rw [aeval_bind₁]
    congr 2
    funext o
    cases o <;> simp [div_eq_inv_mul, hu]
  rw [hcomp, aeval_mul_of_is_homogeneous5 hH]

private lemma exists_dehomogenized_vanishing {L : Type} [Field L] [Infinite L] {ι K : Type} [Field K]
    [Algebra L K] (H : MvPolynomial (Option ι) L) (d : ℕ) (hH : H.IsHomogeneous d)
    (hNonzero : H ≠ 0) (u : Option ι → K) (hu : u none ≠ 0) (h : aeval u H = 0) :
    ∃ p : MvPolynomial ι L, p ≠ 0 ∧ aeval (fun j => u (some j) / u none) p = 0 := by
  refine ⟨aeval (fun o : Option ι => o.elim (1 : MvPolynomial ι L) X) H, fun hp => hNonzero ?_,
    by rw [aeval_dehomogenize_div hH u hu, h, mul_zero]⟩
  have hX : (X none : MvPolynomial (Option ι) L) * H = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [map_zero, map_mul, eval_X]
    by_cases hWitness : v none = 0
    · rw [hWitness, zero_mul]
    · have h1 := aeval_dehomogenize_div (K := L) hH v hWitness
      rw [hp, map_zero] at h1
      have h2 : aeval v H = 0 := by
        have := h1.symm
        rwa [mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hWitness))] at this
      have h3 : eval v H = 0 := h2
      rw [h3, mul_zero]
  exact (mul_eq_zero.mp hX).resolve_left (X_ne_zero _)

private def doubleFrameLevel (c : ThetaCharacteristic g M) : ThetaCharacteristic g (2 * M) :=
  (fun j => ⟨2 * (c.1 j : ℕ), by have := (c.1 j).2; omega⟩,
    fun j => ⟨2 * (c.2 j : ℕ), by have := (c.2 j).2; omega⟩)

private lemma theta_series_double_level (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : ThetaCharacteristic g M) :
    thetaSeries (2 * M) τ z (doubleFrameLevel c) = thetaSeries M τ z c := by
  unfold thetaSeries doubleFrameLevel
  refine tsum_congr fun n => ?_
  simp only [Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]

private lemma realization_base_theta_ne_zero {L : Type} [Field L] {i : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} (hcone : isThetaRealization L i τ M F ρ)
    (I : Option (Fin g) → ThetaCharacteristic g M) (hW : ∃ z, thetaWronskianDet M τ z I ≠ 0) :
    ρ (X (I none)) ≠ 0 := by
  obtain ⟨z, hz⟩ := hW
  intro h0
  have hrel : X (I none) ∈ thetaRelationIdeal L i τ M := by
    rw [← hcone]; exact RingHom.mem_ker.mpr h0
  rw [mem_theta_relation_ideal_iff] at hrel
  have hθ : (fun w => thetaSeries M τ w (I none)) = fun _ => 0 :=
    funext fun w => by simpa using hrel w
  apply hz
  apply Matrix.det_eq_zero_of_row_eq_zero none
  intro t
  cases t with
  | none => simpa using hrel z
  | some k => simp [hθ]

theorem theta_ratios_transcendence_basis (h : ThetaQuotientTranscendenceDegree) : thetaRatiosTranscendenceBasis := by
  intro g M hM τ hτ L _ _ i F _ _ ρ hcone hRho hgen I hW
  have : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have hc0 : ρ (X (I none)) ≠ 0 := realization_base_theta_ne_zero hcone I hW
  have hρ : ∀ P, ρ P = aeval (fun c => ρ (X c)) P := fun P => by
    conv_lhs => rw [MvPolynomial.aeval_unique ρ]
    rfl
  have hmem : ∀ c, ρ (X c) / ρ (X (I none)) ∈ thetaFunctionField hM ρ := by
    intro c
    have e : ρ (X c) / ρ (X (I none)) = (ρ (X c) / ρ (X (zeroCharacteristic hM))) /
        (ρ (X (I none)) / ρ (X (zeroCharacteristic hM))) := by
      field_simp
    rw [e]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨I none, rfl⟩)
  let s : ThetaCharacteristic g M → thetaFunctionField hM ρ := fun c => ⟨_, hmem c⟩
  let x : Fin g → thetaFunctionField hM ρ := fun j => s (I (some j))
  refine ⟨x, fun j => rfl, ?_⟩
  have hAlgIndep : AlgebraicIndependent L
      (fun j : Fin g => ρ (X (I (some j))) / ρ (X (I none))) := by
    rw [algebraicIndependent_iff]
    intro p hp
    obtain ⟨H, D, hH⟩ := exists_homogenization_eval p
    have hrel : rename I H ∈ thetaRelationIdeal L i τ M := by
      rw [← hcone, RingHom.mem_ker, hρ, aeval_rename, aeval_def]
      rw [hH F (algebraMap L F) ((fun c => ρ (X c)) ∘ I) hc0]
      rw [aeval_def] at hp
      simp only [Function.comp_apply]
      rw [hp, mul_zero]
    rw [mem_theta_relation_ideal_iff] at hrel
    have hpi : p.map i = 0 := by
      refine eq_zero_of_eval_theta_ratios_zero hτ I hW _ fun z hz => ?_
      have h1 := hrel z
      rw [eval₂_rename, hH ℂ i _ hz] at h1
      rw [eval_map]
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hz)
    exact (MvPolynomial.map_injective i i.injective) (by rw [hpi, map_zero])
  have hind : AlgebraicIndependent L x :=
    AlgebraicIndependent.of_comp (thetaFunctionField hM ρ).val hAlgIndep
  have halg : ∀ c, IsAlgebraic (IntermediateField.adjoin L (Set.range x)) (s c) := by
    intro c
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_cases hcc : c = I none
    · subst hcc
      have : s (I none) = 1 := Subtype.ext (div_self hc0)
      rw [this]; exact isAlgebraic_one
    by_contra hc
    have hAlgIndepOpt : AlgebraicIndependent L (fun o : Option (Fin g) => o.elim (s c) x) :=
      AlgebraicIndependent.option_iff.mpr ⟨hind, hc⟩
    have hF := hAlgIndepOpt.map' (f := (thetaFunctionField hM ρ).val) Subtype.val_injective
    let cs : Option (Option (Fin g)) → ThetaCharacteristic g M :=
      fun o => o.elim (I none) fun o' => o'.elim c fun j => I (some j)
    have hg : 1 ≤ g := by
      rcases Nat.eq_zero_or_pos g with rfl | hg
      · exact absurd (Subsingleton.elim _ _) hcc
      · exact hg
    set J := thetaRelationIdeal2 ℂ (RingHom.id ℂ) τ (2 * M) (Equiv.refl _) (fun _ => 1)
      with hJDef2
    have hJEq : J = thetaRelationIdeal ℂ (RingHom.id ℂ) τ (2 * M) := by
      simp only [hJDef2, thetaRelationIdeal2, thetaRelationIdeal, Equiv.refl_apply, one_mul]
    let e : Fin (g + 2) ≃ Option (Option (Fin g)) :=
      (_root_.finSuccEquiv (g + 1)).trans (Equiv.optionCongr (_root_.finSuccEquiv g))
    let f2 : Option (Option (Fin g)) → ThetaCharacteristic g (2 * M) :=
      fun o => doubleFrameLevel (cs o)
    let v : Option (Option (Fin g)) → MvPolynomial (ThetaCharacteristic g (2 * M)) ℂ ⧸ J :=
      fun o => Ideal.Quotient.mk J (X (f2 o))
    have hH2 := (h g (2 * M) τ (Equiv.refl _) (fun _ => 1) hg (by omega) (dvd_mul_right 2 M)
      hτ fun _ => one_ne_zero).2 (v ∘ e)
    rw [algebraicIndependent_equiv, algebraicIndependent_iff] at hH2
    push Not at hH2
    obtain ⟨G, hGMem, hG⟩ := hH2
    have hWitness : aeval v G = Ideal.Quotient.mkₐ ℂ J (rename f2 G) := by
      rw [MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ ℂ J), aeval_rename]
      rfl
    have hRenameMem : rename f2 G ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, ← hWitness, hGMem]
    rw [hJEq, mem_theta_relation_ideal_iff] at hRenameMem
    have hRenameMem2 : rename cs G ∈ thetaRelationIdeal ℂ (RingHom.id ℂ) τ M := by
      rw [mem_theta_relation_ideal_iff]
      intro z
      have := hRenameMem z
      rw [eval₂_rename] at this ⊢
      simpa only [f2, Function.comp_def, theta_series_double_level] using this
    obtain ⟨G', hG', hGenEq3⟩ := exists_rename_mem_ideal_of_map i cs _ G hG (hgen hRenameMem2)
    obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d G' ≠ 0 := by
      by_contra hAlgebraic25
      push Not at hAlgebraic25
      apply hG'
      rw [← sum_homogeneousComponent G']
      exact Finset.sum_eq_zero fun d _ => hAlgebraic25 d
    have hKer := theta_ideal_homogeneous g M hg L i τ hτ _ hGenEq3 d
    rw [homogeneous_component_rename2, ← hcone, RingHom.mem_ker, hρ, aeval_rename] at hKer
    obtain ⟨p, hp, hp0⟩ := exists_dehomogenized_vanishing _ d (homogeneousComponent_isHomogeneous d G')
      hd ((fun c => ρ (X c)) ∘ cs) hc0 hKer
    rw [algebraicIndependent_iff] at hF
    apply hp
    apply hF
    have hCompEq : (⇑(thetaFunctionField hM ρ).val ∘ fun o : Option (Fin g) => o.elim (s c) x) =
        fun j => ((fun c => ρ (X c)) ∘ cs) (some j) / ((fun c => ρ (X c)) ∘ cs) none := by
      funext o
      cases o <;> rfl
    rw [hCompEq]
    exact hp0
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨hind, ?_⟩
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin L (Set.range x)
  have hAlgebraic25 : ∀ k : thetaFunctionField hM ρ, k ∈ algebraicClosure E (thetaFunctionField hM ρ) := by
    intro k
    have hMemAdjoin : ∀ c, (⟨ρ (X c) / ρ (X (zeroCharacteristic hM)),
        IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : thetaFunctionField hM ρ) ∈
          algebraicClosure E (thetaFunctionField hM ρ) := by
      intro c
      have e : (⟨ρ (X c) / ρ (X (zeroCharacteristic hM)),
          IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : thetaFunctionField hM ρ) =
            s c / s (zeroCharacteristic hM) := by
        apply Subtype.ext
        simp only [s, IntermediateField.coe_div]
        field_simp
      rw [e]
      exact div_mem (mem_algebraicClosure_iff.mpr (halg c))
        (mem_algebraicClosure_iff.mpr (halg _))
    let T := ((algebraicClosure E (thetaFunctionField hM ρ)).restrictScalars L).map
      (thetaFunctionField hM ρ).val
    have hle : thetaFunctionField hM ρ ≤ T := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨c, rfl⟩
      exact ⟨_, hMemAdjoin c, rfl⟩
    obtain ⟨y, hy, hyk⟩ := hle k.2
    have : y = k := Subtype.ext hyk
    exact this ▸ hy
  exact ⟨fun k => mem_algebraicClosure_iff.mp (hAlgebraic25 k)⟩

end ArithmeticCore.AbelianHeights2
