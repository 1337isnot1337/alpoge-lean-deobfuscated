/- Reading edition
Combines modular transformation laws, analytic factorization and pairings with bounded
denominator matrix forms to extend a matrix-indexed family holomorphically across zeros of
a common denominator.
-/

module
public import P.Consequences.I.InverseEvaluationByModularLinearSystems
public import P.Consequences.F.FrickeJetInterpolationAtIFromThirtySeven
public import P.Consequences.F.FrickeJetInterpolationAtRhoFromThirtySeven

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

open Filter Topology Function
open scoped Manifold ComplexConjugate

private lemma iterate_dslope_eq_iteratedDeriv {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (l : ℕ) :
    (swap dslope c)^[l] f c = iteratedDeriv l f c / l.factorial := by
  obtain ⟨P, r, hP⟩ := hf
  rw [← (HasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope l ⟨r, hP⟩).coeff_zero 1,
    ← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_iterate_fslope, zero_add,
    iteratedDeriv_eq_iteratedFDeriv, ← hP.factorial_smul 1 l, nsmul_eq_mul,
    FormalMultilinearSeries.coeff]
  have : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
  field_simp
  rfl

private lemma exists_factor_of_iteratedDeriv_zero {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (k : ℕ)
    (h : ∀ l < k, iteratedDeriv l f c = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ g c = iteratedDeriv k f c / k.factorial ∧
      ∀ z, f z = (z - c) ^ k * g z := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨(swap dslope c)^[k] f, ⟨_, hP.has_fpower_series_iterate_dslope_fslope k⟩,
    iterate_dslope_eq_iteratedDeriv ⟨P, hP⟩ k, fun z => ?_⟩
  refine (pow_sub_smul_iterate_dslope_of_zero k (fun l hl => ?_) z).symm
  rw [iterate_dslope_eq_iteratedDeriv ⟨P, hP⟩ l, h l hl, zero_div]

private lemma eq_of_eventuallyEq_punctured {f g : ℂ → ℂ} {c : ℂ} (hf : ContinuousAt f c)
    (hg : ContinuousAt g c) (h : f =ᶠ[𝓝[≠] c] g) : f c = g c :=
  tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) h

private lemma analytic_at_of_complex_of_mdiff {f : ℍ → ℂ} (hf : MDiff f) {c : ℂ} (hc : 0 < c.im) :
    AnalyticAt ℂ (fun z => f (ofComplex z)) c :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hc)

private lemma eventually_im_pos {c : ℂ} (hc : 0 < c.im) : ∀ᶠ z in 𝓝[≠] c, 0 < z.im :=
  nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hc)

private lemma eventually_ne_zero_of_analytic2 {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {z | 0 < z.im}) {w : ℂ} (hw : 0 < w.im) (hfw : f w ≠ 0) {c : ℂ}
    (hc : 0 < c.im) : ∀ᶠ z in 𝓝[≠] c, f z ≠ 0 := by
  by_contra h
  rw [not_eventually] at h
  exact hfw (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hc (h.mono fun z hz => not_not.mp hz) hw)

private lemma eventually_ne_zero_comp_ofComplex {D : ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    {c : ℂ} (hc : 0 < c.im) : ∀ᶠ z in 𝓝[≠] c, D (ofComplex z) ≠ 0 := by
  obtain ⟨τ, hτ⟩ := hD0
  exact eventually_ne_zero_of_analytic2 (fun z hz => analytic_at_of_complex_of_mdiff hD hz)
    τ.im_pos (by rwa [ofComplex_apply]) hc

private lemma coe_S_smul (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = (-(τ : ℂ))⁻¹ := by
  rw [modular_S_smul]

private lemma S_smul_S_smul (τ : ℍ) : ModularGroup.S • ModularGroup.S • τ = τ := by
  ext
  rw [coe_S_smul, coe_S_smul]
  simp

private lemma neg_invariance_of_S_transform (hL : MatrixFourierIdentities) {D : ℍ → ℂ}
    {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (hInvolutionIff : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (hInvolutionRelation : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-traceAdjugatePairing X Y) * G Y τ))
    {τ : ℍ} (hτ : D τ ≠ 0) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : G (-X) τ = G X τ := by
  have h1 := hInvolutionRelation X (ModularGroup.S • τ) ((hInvolutionIff τ).1 hτ)
  rw [S_smul_S_smul, coe_S_smul] at h1
  simp only [hInvolutionRelation _ τ hτ] at h1
  have key := (hL p).1 (fun Z => G (-Z) τ) (-X)
  simp only [neg_neg] at key
  rw [← key, h1]
  have hTauNeZero : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hadj : ∀ Y : Matrix (Fin 2) (Fin 2) (ZMod p), (-Y).adjugate = -Y.adjugate := fun Y => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  have hinner : ∀ Y, ∑ Z, ZMod.stdAddChar (traceAdjugatePairing (-X) Y) * ZMod.stdAddChar (traceAdjugatePairing Y Z) *
      G (-Z) τ = ∑ Z, ZMod.stdAddChar (-traceAdjugatePairing X Y) * ZMod.stdAddChar (-traceAdjugatePairing Y Z) * G Z τ := by
    intro Y
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun Z => by simp [traceAdjugatePairing, hadj]
  simp only [hinner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => by field_simp

private lemma value_eq_of_local_transform {ι : Type*} [Fintype ι] {c : ℂ} {N : ℕ} {φ ψ A : ℂ → ℂ}
    {B : ι → ι → ℂ} {Gc g : ι → ℂ → ℂ}
    (hφ : ∀ᶠ z in 𝓝 c, φ z - c = (z - c) * ψ z) (hψ : ContinuousAt ψ c) (hPsiNeZero3 : ψ c ≠ 0)
    (hφc : ContinuousAt φ c) (hA : ContinuousAt A c) (hg : ∀ X, ContinuousAt (g X) c)
    (hFactorOrder : ∀ X, ∀ᶠ z in 𝓝[≠] c, g X z = (z - c) ^ N * Gc X z)
    (hFunctionalEquation : ∀ X, ∀ᶠ z in 𝓝[≠] c, Gc X (φ z) = A z * ∑ Y, B X Y * Gc Y z) (X : ι) :
    g X c = ψ c ^ N * A c * ∑ Y, B X Y * g Y c := by
  have hPhiFix : φ c = c := by simpa [sub_eq_zero] using hφ.self_of_nhds
  have hNonzero : ∀ᶠ z in 𝓝[≠] c, φ z ≠ c := by
    filter_upwards [nhdsWithin_le_nhds hφ, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hψ.eventually_ne hPsiNeZero3)] with z h1 h2 h3 h
    rw [h, sub_self] at h1
    exact mul_ne_zero (sub_ne_zero.2 h2) h3 h1.symm
  have htend : Tendsto φ (𝓝[≠] c) (𝓝[≠] c) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by simpa [hPhiFix] using hφc.tendsto : Tendsto φ (𝓝 c) (𝓝 c)).mono_left nhdsWithin_le_nhds)
      hNonzero
  have hcomp : ∀ᶠ z in 𝓝[≠] c, (g X ∘ φ) z = ψ z ^ N * A z * ∑ Y, B X Y * g Y z := by
    filter_upwards [htend.eventually (hFactorOrder X), hFunctionalEquation X, nhdsWithin_le_nhds hφ,
      Filter.eventually_all.2 hFactorOrder] with z h1 h2 h3 h5
    rw [Function.comp_apply, h1, h3, h2, mul_pow]
    simp only [h5, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Y _ => by ring
  have := eq_of_eventuallyEq_punctured ((hg X).comp_of_eq hφc hPhiFix) (by fun_prop) hcomp
  simpa [hPhiFix] using this

private lemma sum_iteratedDeriv_mul_eq_zero {ι : Type*} [Fintype ι] {c : ℂ} {N k : ℕ} (hk : k < N)
    {Gc g F : ι → ℂ → ℂ} {H : ℂ → ℂ} {v : ι → ℂ} (hg : ∀ X, AnalyticAt ℂ (g X) c)
    (hFactorOrder : ∀ X, ∀ᶠ z in 𝓝[≠] c, g X z = (z - c) ^ N * Gc X z) (hF : ∀ X, AnalyticAt ℂ (F X) c)
    (hF0 : ∀ X, ∀ l < k, iteratedDeriv l (F X) c = 0) (hIteratedDeriv2 : ∀ X, iteratedDeriv k (F X) c = v X)
    (hH : AnalyticAt ℂ H c) (hPaired3 : ∀ᶠ z in 𝓝[≠] c, ∑ X, F X z * Gc X z = H z) :
    ∑ X, v X * g X c = 0 := by
  choose f hf hfc hFf using fun X => exists_factor_of_iteratedDeriv_zero (hF X) k (hF0 X)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h1 : ∀ᶠ z in 𝓝[≠] c, ∑ X, f X z * g X z = (z - c) ^ (m + 1) * H z := by
    filter_upwards [hPaired3, self_mem_nhdsWithin, Filter.eventually_all.2 hFactorOrder] with z h1 h2 h3
    apply mul_left_cancel₀ (pow_ne_zero k (sub_ne_zero.2 h2))
    rw [← h1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [h3 X, hFf X z]
    ring
  have hc := eq_of_eventuallyEq_punctured (by fun_prop) (by fun_prop) h1
  simp only [sub_self, zero_pow (Nat.succ_ne_zero m), zero_mul, hfc, hIteratedDeriv2] at hc
  have hFactNeZero : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have : ∑ X, v X * g X c = k.factorial * ∑ X, v X / k.factorial * g X c := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ => by field_simp
  rw [this, hc, mul_zero]

private lemma analyticAt_modularJ (hO : jRamificationOrder) {c : ℂ} (hc : 0 < c.im) :
    AnalyticAt ℂ (fun z => modularJ (ofComplex z)) c := by
  have h := hO (ofComplex c)
  rw [show ((ofComplex c : ℍ) : ℂ) = c by rw [ofComplex_apply_of_im_pos hc]] at h
  have ha : AnalyticAt ℂ (fun z => modularJ (ofComplex z) - modularJ (ofComplex c)) c := by
    by_contra hna
    rw [analyticOrderAt_of_not_analyticAt hna] at h
    split_ifs at h <;> norm_num at h
  exact (ha.add (analyticAt_const (v := modularJ (ofComplex c)))).congr (.of_forall fun z => by simp)

private lemma analyticAt_jDerivPoly (hO : jRamificationOrder) (P : Polynomial ℂ) {c : ℂ} (hc : 0 < c.im) :
    AnalyticAt ℂ (fun z => normalizedJPolynomialDerivative P (ofComplex z)) c := by
  have hf : AnalyticAt ℂ (fun z : ℂ => P.eval (modularJ (ofComplex z))) c := by
    simpa using (analyticAt_modularJ hO hc).aeval_polynomial P
  refine ((analyticAt_const (v := (2 * π * Complex.I)⁻¹)).mul hf.deriv).congr ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hc] with z hz
  simp only [normalizedJPolynomialDerivative]
  rw [ofComplex_apply_of_im_pos hz]
  rfl

private lemma IsBoundedDenominatorMatrixForm.mdiff_apply {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (hF : IsBoundedDenominatorMatrixForm F) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : MDiff (F X) :=
  (hF.1.1.choose_spec.choose_spec X).1.1

private def poleOrderAtMost (G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (n : ℕ) (c : ℂ) : Prop :=
  ∀ X, ∃ h : ℂ → ℂ, AnalyticAt ℂ h c ∧ ∀ᶠ z in 𝓝[≠] c, h z = (z - c) ^ n * G X (ofComplex z)

private lemma analytic_at_det_of_entries2 {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℂ → Matrix ι ι ℂ}
    {c : ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => M z i j) c) :
    AnalyticAt ℂ (fun z => (M z).det) c := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  fun_prop

private lemma exists_pole_order_bound2 (hL : MatrixFourierIdentities) (hW : frickeInvariance) (hE : frickeIntegralExpansion)
    (hG : frickeGaloisAction) (hS : wpDifferenceUnits) (hIndexJ : latticeJEqJ) (hO : jRamificationOrder) {D : ℍ → ℂ}
    {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (hInvolutionIff : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (hInvolutionRelation : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-traceAdjugatePairing X Y) * G Y τ))
    (hPaired3 : ∀ F, IsBoundedDenominatorMatrixForm F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
      ∑ X, F X τ * G X τ = normalizedJPolynomialDerivative P τ) {τ₂ : ℍ} (h0 : modularJ τ₂ ≠ 0) (h1 : modularJ τ₂ ≠ 1728)
    {c : ℂ} (hc : 0 < c.im) : ∃ n, poleOrderAtMost G n c ∧ (c = τ₂ → n = 0) := by
  classical
  let v : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ :=
    fun X₀ X => (if X = X₀ then 1 else 0) + (if X = -X₀ then 1 else 0)
  have hWitness : ∀ X₀ X, v X₀ (-X) = v X₀ X := by
    intro X₀ X
    simp only [v, neg_eq_iff_eq_neg, neg_neg]
    rw [add_comm]
  choose n F a hF hSingle2 using fun X₀ =>
    even_matrix_function_fricke_span hW hE hG hS hIndexJ h0 h1 (v X₀) (hWitness X₀)
  choose P hP using fun X₀ i => hPaired3 (F X₀ i) (hF X₀ i)
  let M : ℂ → Matrix (Matrix (Fin 2) (Fin 2) (ZMod p)) (Matrix (Fin 2) (Fin 2) (ZMod p)) ℂ :=
    fun z X₀ X => ∑ i, a X₀ i * F X₀ i X (ofComplex z) +
      ((if X = X₀ then 1 else 0) - (if X = -X₀ then 1 else 0))
  let Hc : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ → ℂ :=
    fun X₀ z => ∑ i, a X₀ i * normalizedJPolynomialDerivative (P X₀ i) (ofComplex z)
  have hMAnalytic : ∀ w : ℂ, 0 < w.im → ∀ X₀ X, AnalyticAt ℂ (fun z => M z X₀ X) w := fun w hw X₀ X =>
    (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
      (analytic_at_of_complex_of_mdiff ((hF X₀ i).mdiff_apply X) hw)).add analyticAt_const
  have hHcAnalytic : ∀ X₀, AnalyticAt ℂ (Hc X₀) c := fun X₀ =>
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_jDerivPoly hO _ hc)
  have hCramer : ∀ z : ℂ, D (ofComplex z) ≠ 0 → ∀ X,
      (M z).det * G X (ofComplex z) = ((M z).updateCol X fun X₀ => Hc X₀ z).det := by
    intro z hDz X
    have hmul : (M z) *ᵥ (fun X => G X (ofComplex z)) = fun X₀ => Hc X₀ z := by
      ext X₀
      simp only [Matrix.mulVec, dotProduct, M, Hc, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, neg_invariance_of_S_transform hL hInvolutionIff hInvolutionRelation hDz, sub_self, add_zero, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hP X₀ i _ hDz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun Y _ => by ring
    have h2 := congrArg (fun w => (M z).adjugate *ᵥ w) hmul
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h2
    have h3 := congrFun h2 X
    rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply] at h3
    simpa [Matrix.smul_mulVec, Matrix.one_mulVec] using h3
  have hDetNeZero : (M τ₂).det ≠ 0 := by
    have : M τ₂ = (2 : ℂ) • 1 := by
      ext X₀ X
      simp only [M, ofComplex_apply, hSingle2, v, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rcases eq_or_ne X X₀ with rfl | h
      · simp only [ite_true]
        ring
      · simp only [h, Ne.symm h, ite_false]
        ring
    rw [this, Matrix.det_smul, Matrix.det_one]
    simp
  have hδ : AnalyticOnNhd ℂ (fun z => (M z).det) {z | 0 < z.im} := fun w hw =>
    analytic_at_det_of_entries2 (hMAnalytic w hw)
  have hNonzero := eventually_ne_zero_of_analytic2 hδ τ₂.im_pos hDetNeZero hc
  obtain ⟨k, w, hw, hwc, hEqPowSmul⟩ := (hδ c hc).exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    fun h => (h.filter_mono nhdsWithin_le_nhds).and hNonzero |>.exists.elim fun z hz => hz.2 hz.1
  refine ⟨k, fun X => ⟨fun z => ((M z).updateCol X fun X₀ => Hc X₀ z).det / w z, ?_, ?_⟩, ?_⟩
  · refine (analytic_at_det_of_entries2 fun i j => ?_).div hw hwc
    simp only [Matrix.updateCol_apply]
    split_ifs
    · exact hHcAnalytic i
    · exact hMAnalytic c hc i j
  · filter_upwards [nhdsWithin_le_nhds hEqPowSmul, eventually_ne_zero_comp_ofComplex hD hD0 hc,
      nhdsWithin_le_nhds (hw.continuousAt.eventually_ne hwc)] with z h1 h3 h4
    rw [← hCramer z h3 X, h1, smul_eq_mul]
    field_simp
  · rintro rfl
    by_contra hk
    have := hEqPowSmul.self_of_nhds
    simp only [sub_self, zero_pow hk, zero_smul] at this
    exact hDetNeZero this

private lemma pole_order_step_down (hL : MatrixFourierIdentities) (hO : jRamificationOrder) {D : ℍ → ℂ}
    {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (hInvolutionIff : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (hInvolutionRelation : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-traceAdjugatePairing X Y) * G Y τ))
    (hPaired3 : ∀ F, IsBoundedDenominatorMatrixForm F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
      ∑ X, F X τ * G X τ = normalizedJPolynomialDerivative P τ) {c : ℂ} (hc : 0 < c.im) {N k : ℕ} (hk : k < N + 1)
    {φ ψ A : ℂ → ℂ} {B : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    {lam : ℂ} (hφ : ∀ᶠ z in 𝓝 c, φ z - c = (z - c) * ψ z) (hψ : ContinuousAt ψ c)
    (hPsiNeZero3 : ψ c ≠ 0) (hφc : ContinuousAt φ c) (hA : ContinuousAt A c)
    (hVanishOnSpan : lam * conj (ψ c ^ (N + 1) * A c) = 1)
    (hFunctionalEquation : ∀ X, ∀ᶠ z in 𝓝[≠] c,
      G X (ofComplex (φ z)) = A z * ∑ Y, B X Y * G Y (ofComplex z))
    (hEigenvector2 : ∀ v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ, (∀ X, v (-X) = v X) →
      (∀ X, ∑ Y, conj (B X Y) * v Y = lam * v X) →
      ∃ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (a : Fin n → ℂ),
        (∀ i, IsBoundedDenominatorMatrixForm (F i)) ∧
        ∀ X, (∀ l < k, iteratedDeriv l (fun z => ∑ i, a i * F i X (ofComplex z)) c = 0) ∧
          iteratedDeriv k (fun z => ∑ i, a i * F i X (ofComplex z)) c = v X)
    (hN : poleOrderAtMost G (N + 1) c) : poleOrderAtMost G N c := by
  choose g hg hFactorOrder using hN
  have hOrderBound := eventually_ne_zero_comp_ofComplex hD hD0 hc
  have hlead := value_eq_of_local_transform (Gc := fun X z => G X (ofComplex z)) hφ hψ hPsiNeZero3 hφc hA
    (fun X => (hg X).continuousAt) hFactorOrder hFunctionalEquation
  have heven : ∀ X, g (-X) c = g X c := fun X =>
    eq_of_eventuallyEq_punctured (hg _).continuousAt (hg X).continuousAt (by
      filter_upwards [hFactorOrder (-X), hFactorOrder X, hOrderBound] with z h1 h2 h3
      rw [h1, h2, neg_invariance_of_S_transform hL hInvolutionIff hInvolutionRelation h3])
  have hconj : ∀ X, ∑ Y, conj (B X Y) * conj (g Y c) = lam * conj (g X c) := by
    intro X
    have h := congrArg conj (hlead X)
    simp only [map_mul, map_pow, map_sum] at h hVanishOnSpan
    rw [h]
    linear_combination -(∑ Y, conj (B X Y) * conj (g Y c)) * hVanishOnSpan
  obtain ⟨n, F, a, hF, hgExpand⟩ := hEigenvector2 (fun X => conj (g X c)) (fun X => by simp [heven]) hconj
  choose P hP using fun i => hPaired3 (F i) (hF i)
  have hParity := sum_iteratedDeriv_mul_eq_zero hk (Gc := fun X z => G X (ofComplex z)) hg hFactorOrder
    (F := fun X z => ∑ i, a i * F i X (ofComplex z))
    (fun X => Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (analytic_at_of_complex_of_mdiff ((hF i).mdiff_apply X) hc))
    (fun X => (hgExpand X).1) (fun X => (hgExpand X).2)
    (H := fun z => ∑ i, a i * normalizedJPolynomialDerivative (P i) (ofComplex z))
    (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_jDerivPoly hO _ hc))
    (by
      filter_upwards [hOrderBound] with z hz
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hP i _ hz, Finset.mul_sum]
      exact Finset.sum_congr rfl fun X _ => by ring)
  have hγ : ∀ X, g X c = 0 := by
    have h1 : ((∑ X, ‖g X c‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← hParity]
      push_cast
      exact Finset.sum_congr rfl fun X _ => by rw [Complex.conj_mul']
    rw [Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun X _ => sq_nonneg _] at h1
    simpa using h1
  intro X
  obtain ⟨Q, hQ⟩ := hg X
  refine ⟨dslope (g X) c, ⟨_, hQ.has_fpower_series_dslope_fslope⟩, ?_⟩
  filter_upwards [hFactorOrder X, self_mem_nhdsWithin] with z h1 h2
  rw [dslope_of_ne _ h2, slope_def_field, hγ, h1, div_eq_iff (sub_ne_zero.2 h2)]
  ring

private lemma ofComplex_neg_inv {z : ℂ} (hz : 0 < z.im) :
    ofComplex (-z)⁻¹ = ModularGroup.S • ofComplex z := by
  rw [← ofComplex_apply (ModularGroup.S • ofComplex z), coe_S_smul, ofComplex_apply_of_im_pos hz]

private lemma coe_T_smul (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = τ + 1 := by
  rw [modular_T_smul, coe_vadd, Complex.ofReal_one, add_comm]

private lemma ofComplex_add_one {z : ℂ} (hz : 0 < z.im) :
    ofComplex (z + 1) = ModularGroup.T • ofComplex z := by
  rw [← ofComplex_apply (ModularGroup.T • ofComplex z), coe_T_smul, ofComplex_apply_of_im_pos hz]

private lemma holomorphic_of_transform_image {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {c : ℂ} {φ A : ℂ → ℂ}
    {B : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hφ : AnalyticAt ℂ φ c) (hinj : Injective φ) (hA : AnalyticAt ℂ A c)
    (hFunctionalEquation : ∀ X, ∀ᶠ z in 𝓝[≠] c,
      G X (ofComplex z) = A z * ∑ Y, B X Y * G Y (ofComplex (φ z)))
    (h : poleOrderAtMost G 0 (φ c)) : poleOrderAtMost G 0 c := by
  choose g hg hFactorOrder using h
  have htend : Tendsto φ (𝓝[≠] c) (𝓝[≠] (φ c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun z hz h => hz (hinj h))
  refine fun X => ⟨fun z => A z * ∑ Y, B X Y * g Y (φ z),
    hA.mul (Finset.analyticAt_fun_sum _ fun Y _ => analyticAt_const.mul ((hg Y).comp hφ)), ?_⟩
  filter_upwards [hFunctionalEquation X, htend.eventually (Filter.eventually_all.2 hFactorOrder)] with z h1 h2
  simp [h1, h2]

private lemma holomorphic_iff_modular_smul {D : ℍ → ℂ} {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (hInvolutionIff : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (hTranslateIff : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.T • τ) ≠ 0)
    (hInvolutionRelation : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-traceAdjugatePairing X Y) * G Y τ))
    (hCharRelation : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G X τ)
    (g : SL(2, ℤ)) : ∀ τ : ℍ, poleOrderAtMost G 0 (g • τ : ℍ) ↔ poleOrderAtMost G 0 τ := by
  classical
  have hS : ∀ τ : ℍ, poleOrderAtMost G 0 (ModularGroup.S • τ : ℍ) → poleOrderAtMost G 0 τ := fun τ h => by
    rw [coe_S_smul] at h
    have hφ : AnalyticAt ℂ (fun z : ℂ => (-z)⁻¹) τ :=
      analyticAt_id.neg.inv (neg_ne_zero.2 τ.ne_zero)
    refine holomorphic_of_transform_image (φ := fun z => (-z)⁻¹) (A := fun z => (-z)⁻¹ ^ 2)
      (B := fun X Y => ((p : ℂ) ^ 2)⁻¹ * ZMod.stdAddChar (-traceAdjugatePairing X Y)) hφ
      (inv_injective.comp neg_injective) (hφ.pow 2) (fun X => ?_) h
    filter_upwards [eventually_im_pos τ.im_pos, eventually_ne_zero_comp_ofComplex hD hD0 τ.im_pos]
      with z hz hDz
    have h1 := hInvolutionRelation X _ ((hInvolutionIff _).1 hDz)
    rw [S_smul_S_smul, coe_S_smul, ← ofComplex_neg_inv hz] at h1
    rw [h1, ofComplex_apply_of_im_pos hz, Finset.mul_sum]
    simp only [mul_assoc]
  have hT : ∀ τ : ℍ, poleOrderAtMost G 0 (ModularGroup.T • τ : ℍ) ↔ poleOrderAtMost G 0 τ := fun τ => by
    rw [coe_T_smul]
    refine ⟨fun h => holomorphic_of_transform_image (φ := fun z => z + 1) (A := fun _ => 1)
      (B := fun X Y => if Y = X then (ZMod.stdAddChar X.det)⁻¹ else 0) (by fun_prop)
      (add_left_injective 1) analyticAt_const (fun X => ?_) h, fun h =>
      holomorphic_of_transform_image (φ := fun z => z - 1) (A := fun _ => 1)
      (B := fun X Y => if Y = X then ZMod.stdAddChar X.det else 0) (by fun_prop)
      sub_left_injective analyticAt_const (fun X => ?_) (by simpa using h)⟩
    · filter_upwards [eventually_im_pos τ.im_pos, eventually_ne_zero_comp_ofComplex hD hD0 τ.im_pos]
        with z hz hDz
      have hNonzero : ZMod.stdAddChar X.det ≠ 0 := (AddChar.val_isUnit _ _).ne_zero
      simp [-ModularGroup.sl_moeb, ofComplex_add_one hz, hCharRelation X _ hDz, hNonzero]
    · have hc : 0 < ((τ : ℂ) + 1).im := by simpa using τ.im_pos
      filter_upwards [eventually_im_pos hc,           eventually_ne_zero_comp_ofComplex hD hD0 hc] with z hz hDz
      have h1 := ofComplex_add_one (z := z -          1) (by simpa using hz)
      rw [sub_add_cancel] at h1
      rw [h1] at hDz
      simp [-ModularGroup.sl_moeb, h1, hCharRelation X _ ((hTranslateIff _).2 hDz)]
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact fun τ => ⟨hS τ, fun h => hS _ (by rwa [S_smul_S_smul])⟩
    · exact hT
  | one => simp
  | mul x y _ _ hx hy => exact fun τ => by rw [mul_smul, hx, hy]
  | inv x _ hx => exact fun τ => by rw [← hx, smul_inv_smul]

private lemma derivative_pow_ramification_eq_one (hO : jRamificationOrder) (τ : ℍ) {φ ψ : ℂ → ℂ}
    (hφ : ∀ᶠ z in 𝓝 (τ : ℂ), φ z - τ = (z - τ) * ψ z) (hψ : ContinuousAt ψ τ) (hPsiNeZero3 : ψ τ ≠ 0)
    (hφc : ContinuousAt φ τ)
    (hj : ∀ z : ℂ, 0 < z.im → modularJ (ofComplex (φ z)) = modularJ (ofComplex z)) :
    ψ τ ^ (if modularJ τ = 0 then 3 else if modularJ τ = 1728 then 2 else 1) = 1 := by
  have h := hO τ
  set n : ℕ := if modularJ τ = 0 then 3 else if modularJ τ = 1728 then 2 else 1 with hn
  have hOrderEq : analyticOrderAt (fun z : ℂ => modularJ (ofComplex z) - modularJ τ) τ = n := by
    rw [h, hn]
    split_ifs <;> rfl
  obtain ⟨g, hg, hgNeZero, hfg⟩ :=
    ((analyticAt_modularJ hO τ.im_pos).sub analyticAt_const).analyticOrderAt_eq_natCast.1 hOrderEq
  have key := value_eq_of_local_transform (ι := Unit) (N := n) (A := fun _ => 1) (B := fun _ _ => 1)
    (Gc := fun _ z => (modularJ (ofComplex z) - modularJ τ)⁻¹) (g := fun _ z => (g z)⁻¹) hφ hψ hPsiNeZero3 hφc
    continuousAt_const (fun _ => hg.continuousAt.inv₀ hgNeZero) (fun _ => by
      filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with z h1 h2
      have h3 : (z - τ) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 h2)
      simp only [Pi.sub_apply, smul_eq_mul] at h1
      rw [h1, mul_inv, mul_inv_cancel_left₀ h3])
    (fun _ => (eventually_im_pos τ.im_pos).mono fun z hz => by simp [hj z hz]) ()
  simpa [hgNeZero] using key.symm

open scoped Manifold in
theorem exists_mdiff_extension_of_pairings (hL : MatrixFourierIdentities) (hW : frickeInvariance) (hE : frickeIntegralExpansion) (hG : frickeGaloisAction) (hS : wpDifferenceUnits) (hIndexJ : latticeJEqJ) (hR : frickeRelations) (hSurjective6 : jSurjectiveOrbits) (hO : jRamificationOrder) (hp : 37 ≤ p) {D : ℍ → ℂ} {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hD : MDiff D)
    (hD0 : ∃ τ, D τ ≠ 0) (hDifferentiable7 : ∀ X τ, D τ ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G X) τ)
    (hInvolutionIff : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0)
    (hTranslateIff : ∀ τ, D τ ≠ 0 ↔ D (ModularGroup.T • τ) ≠ 0)
    (hInvolutionRelation : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-traceAdjugatePairing X Y) * G Y τ))
    (hCharRelation : ∀ X τ, D τ ≠ 0 → G X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G X τ)
    (hPaired3 : ∀ F, IsBoundedDenominatorMatrixForm F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
      ∑ X, F X τ * G X τ = normalizedJPolynomialDerivative P τ) :
    ∃ G' : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ, (∀ X, MDiff (G' X)) ∧ ∀ X τ, D τ ≠ 0 → G' X τ = G X τ := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Complex.exp (2 * π * Complex.I / 3) := ⟨_, rfl⟩
  have hprim : IsPrimitiveRoot ρ 3 := by
    simpa [hρ] using Complex.isPrimitiveRoot_exp 3 three_ne_zero
  have hRhoCube : ρ ^ 3 = 1 := hprim.pow_eq_one
  have hRhoQuad : ρ ^ 2 + ρ + 1 = 0 := by
    rw [← hprim.geom_sum_eq_zero (by norm_num)]
    simp [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
  have hRhoImPos : 0 < ρ.im := by
    rw [hρ, show 2 * π * Complex.I / 3 = (2 * π / 3 : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hRhoAddOneNe : ρ + 1 ≠ 0 := fun h => by simp [eq_neg_of_add_eq_zero_left h] at hRhoImPos
  have hDivEqSq : -ρ / (ρ + 1) = ρ ^ 2 := by
    rw [div_eq_iff hRhoAddOneNe]
    linear_combination -hRhoCube - hRhoQuad
  have hConjRho : conj ρ = ρ ^ 2 := by
    rw [← Complex.inv_eq_conj (hprim.norm'_eq_one three_ne_zero)]
    exact inv_eq_of_mul_eq_one_right (by linear_combination hRhoCube)
  have hI : 0 < Complex.I.im := by simp
  have hEventuallyEq : ∀ᶠ z in 𝓝 Complex.I, (-z)⁻¹ - Complex.I = (z - Complex.I) * (-Complex.I / z) := by
    filter_upwards [eventually_ne_nhds Complex.I_ne_zero] with z hz
    field_simp
    linear_combination -Complex.I_sq
  have hContDiv : ContinuousAt (fun z => -Complex.I / z) Complex.I :=
    continuousAt_const.div continuousAt_id Complex.I_ne_zero
  have hContInv : ContinuousAt (fun z : ℂ => (-z)⁻¹) Complex.I :=
    continuousAt_id.neg.inv₀ (neg_ne_zero.2 Complex.I_ne_zero)
  have hDivSelf : -Complex.I / Complex.I = -1 := by rw [neg_div, div_self Complex.I_ne_zero]
  have hEventuallyEqRho : ∀ᶠ z in 𝓝 ρ, (-(z + 1))⁻¹ - ρ = (z - ρ) * (-ρ / (z + 1)) := by
    filter_upwards [(by fun_prop : ContinuousAt (· + 1) ρ).eventually_ne hRhoAddOneNe] with z hz
    field_simp
    linear_combination -hRhoQuad
  have hContDivRho : ContinuousAt (fun z => -ρ / (z + 1)) ρ := continuousAt_const.div (by fun_prop) hRhoAddOneNe
  have hContInvRho : ContinuousAt (fun z : ℂ => (-(z + 1))⁻¹) ρ :=
    ContinuousAt.inv₀ (by fun_prop) (neg_ne_zero.2 hRhoAddOneNe)
  have hRhoSqNe : ρ ^ 2 ≠ 0 := pow_ne_zero _ (hprim.ne_zero three_ne_zero)
  have hST : ∀ z : ℂ, 0 < z.im →
      ofComplex (-(z + 1))⁻¹ = ModularGroup.S • ModularGroup.T • ofComplex z := fun z hz => by
    rw [ofComplex_neg_inv (by simpa using hz), ofComplex_add_one hz]
  have hJInvariant : ∀ (g : SL(2, ℤ)) τ, modularJ (g • τ) = modularJ τ := fun g τ =>
    ((hSurjective6.2 τ _).2 ⟨g, rfl⟩).symm
  have hJI : modularJ ⟨_, hI⟩ = 1728 := by
    have := derivative_pow_ramification_eq_one hO ⟨_, hI⟩ hEventuallyEq hContDiv (by simp [hDivSelf]) hContInv fun z hz => by
      rw [ofComplex_neg_inv hz, hJInvariant]
    simp only [hDivSelf] at this
    by_contra h1
    rw [ite_eq_right h1] at this
    split_ifs at this <;> norm_num at this
  have hJRho : modularJ ⟨_, hRhoImPos⟩ = 0 := by
    have := derivative_pow_ramification_eq_one hO ⟨_, hRhoImPos⟩ hEventuallyEqRho hContDivRho (hDivEqSq ▸ hRhoSqNe) hContInvRho fun z hz => by
      rw [hST z hz, hJInvariant, hJInvariant]
    simp only [hDivEqSq] at this
    by_contra h1
    rw [ite_eq_right h1, ← pow_mul, hprim.pow_eq_one_iff_dvd] at this
    split_ifs at this <;> norm_num at this
  obtain ⟨τ₂, hτ₂⟩ := hSurjective6.1 1
  have hdesc : ∀ c : ℂ, 0 < c.im → (∀ N, poleOrderAtMost G (N + 1) c → poleOrderAtMost G N c) → poleOrderAtMost G 0 c := by
    intro c hc h
    obtain ⟨n, hn, -⟩ := exists_pole_order_bound2 hL hW hE hG hS hIndexJ hO hD hD0 hInvolutionIff hInvolutionRelation hPaired3 (τ₂ := τ₂)
      (by simp [hτ₂]) (by norm_num [hτ₂]) hc
    exact Nat.decreasingInduction (fun N _ => h N) hn n.zero_le
  have hPoleI : poleOrderAtMost G 0 Complex.I := by
    refine hdesc _ hI fun N => pole_order_step_down hL hO hD hD0 hInvolutionIff hInvolutionRelation hPaired3 hI (k := N % 2)
      (Nat.lt_succ_of_le (Nat.mod_le N 2)) (A := fun z => z ^ 2)
      (B := fun X Y => ((p : ℂ) ^ 2)⁻¹ * ZMod.stdAddChar (-traceAdjugatePairing X Y)) (lam := (-1) ^ (N % 2))
      hEventuallyEq hContDiv (by simp [hDivSelf]) hContInv (by fun_prop) ?_ (fun X => ?_) fun v hWitness hU =>
        exists_iterated_deriv_at_i hW hE hG hS hIndexJ hR hO hp _ (Nat.mod_lt N two_pos) v hWitness
          fun X => ?_
    · rw [hDivSelf, Complex.I_sq, ← neg_one_pow_eq_pow_mod_two, pow_succ]
      simp [← mul_pow]
    · filter_upwards [eventually_im_pos hI, eventually_ne_zero_comp_ofComplex hD hD0 hI] with z hz hDz
      rw [ofComplex_neg_inv hz, hInvolutionRelation X _ hDz, Finset.mul_sum, ofComplex_apply_of_im_pos hz]
      simp only [mul_assoc]
    · rw [← hU X, matrixFourierTransform, Finset.mul_sum]
      simp [AddChar.map_neg_eq_conj, mul_assoc]
  have hPoleRho : poleOrderAtMost G 0 ρ := by
    refine hdesc _ hRhoImPos fun N => pole_order_step_down hL hO hD hD0 hInvolutionIff hInvolutionRelation hPaired3 hRhoImPos (k := N % 3)
      (Nat.lt_succ_of_le (Nat.mod_le N 3)) (A := fun z => (z + 1) ^ 2)
      (B := fun X Y => ((p : ℂ) ^ 2)⁻¹ * ZMod.stdAddChar (-traceAdjugatePairing X Y) * ZMod.stdAddChar Y.det)
      (lam := ρ ^ (2 * (N % 3))) hEventuallyEqRho hContDivRho (hDivEqSq ▸ hRhoSqNe) hContInvRho (by fun_prop) ?_ (fun X => ?_)
      fun v hWitness hU => hρ ▸ exists_iterated_deriv_at_cube_root hW hE hG hS hIndexJ hR hO hp _
        (Nat.mod_lt N three_pos) v hWitness fun X => ?_
    · have h1 : ρ + 1 = -ρ ^ 2 := by linear_combination hRhoQuad
      rw [hDivEqSq, h1, neg_sq, map_mul, map_pow, map_pow, map_pow, map_pow, hConjRho]
      simp only [← pow_mul, ← pow_add]
      rw [hprim.pow_eq_one_iff_dvd]
      omega
    · filter_upwards [eventually_im_pos hRhoImPos, eventually_ne_zero_comp_ofComplex hD hD0 hRhoImPos]
        with z hz hDz
      rw [hST z hz, hInvolutionRelation X _ ((hTranslateIff _).1 hDz), Finset.mul_sum, coe_T_smul]
      simp only [hCharRelation _ _ hDz, mul_assoc]
      rw [ofComplex_apply_of_im_pos hz]
    · rw [← hρ, ← hU X, matrixFourierTransform, Finset.mul_sum]
      simp [AddChar.map_neg_eq_conj, mul_assoc]
  have hPoleAll : ∀ τ : ℍ, poleOrderAtMost G 0 τ := fun τ => by
    by_cases h0 : modularJ τ = 0
    · obtain ⟨g, rfl⟩ := (hSurjective6.2 _ τ).1 (hJRho.trans h0.symm)
      exact (holomorphic_iff_modular_smul hD hD0 hInvolutionIff hTranslateIff hInvolutionRelation hCharRelation g _).2 hPoleRho
    by_cases h1 : modularJ τ = 1728
    · obtain ⟨g, rfl⟩ := (hSurjective6.2 _ τ).1 (hJI.trans h1.symm)
      exact (holomorphic_iff_modular_smul hD hD0 hInvolutionIff hTranslateIff hInvolutionRelation hCharRelation g _).2 hPoleI
    obtain ⟨n, hn, hGEq⟩ := exists_pole_order_bound2 hL hW hE hG hS hIndexJ hO hD hD0 hInvolutionIff hInvolutionRelation hPaired3 h0 h1 τ.im_pos
    exact hGEq rfl ▸ hn
  choose h hh hhLeG using hPoleAll
  simp only [pow_zero, one_mul] at hhLeG
  have heq : ∀ X τ, D τ ≠ 0 → h τ X τ = G X τ := fun X τ hτ => by
    simpa using eq_of_eventuallyEq_punctured (hh τ X).continuousAt
      (UpperHalfPlane.mdifferentiableAt_iff.1 (hDifferentiable7 X τ hτ)).continuousAt (hhLeG τ X)
  refine ⟨fun X τ => h τ X τ, fun X τ => UpperHalfPlane.mdifferentiableAt_iff.2 ?_, heq⟩
  refine (hh τ X).differentiableAt.congr_of_eventuallyEq ?_
  rw [← nhdsNE_sup_pure]
  refine eventually_sup.2 ⟨?_, by simp⟩
  filter_upwards [hhLeG τ X, eventually_ne_zero_comp_ofComplex hD hD0 τ.im_pos] with z h1 h2
  rw [h1, Function.comp_apply, heq X _ h2]

end ArithmeticResults
