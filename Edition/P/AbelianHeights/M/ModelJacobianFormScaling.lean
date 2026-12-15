/- Reading edition
Proves complex differentiability of theta series, zero Lebesgue measure of zero loci of
nonzero entire functions, and Kähler top-form determinant compatibility to show that model
Jacobian functions scale almost everywhere with top forms.
-/

module

public import P.AbelianHeights.T.ThetaModelArchimedeanAndLocalInputs

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory Filter Topology

section Construction9

open Complex Matrix Real

variable {g : ℕ}

private lemma summable_prod_of_nonneg_summable2 :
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
    have hTail := summable_prod_of_nonneg_summable2 g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) hTail (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

private lemma summable_exp_neg_quad_add_linear {lam C : ℝ} (hLamPos17 : 0 < lam) (hC : 0 ≤ C) (a : ℝ) :
    Summable fun n : ℤ => Real.exp (-lam * ((n : ℝ) + a) ^ 2 + C * |(n : ℝ) + a|) := by
  have hs := (summable_pow_mul_jacobiTheta₂_term_bound ((2 * lam * |a| + C) / (2 * π))
    (div_pos hLamPos17 pi_pos) 0).mul_left (Real.exp (C * |a|))
  refine hs.of_nonneg_of_le (fun n => (Real.exp_pos _).le) fun n => ?_
  rw [pow_zero, one_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(|a| * |(n : ℝ)|) ≤ a * n := by rw [← abs_mul]; exact neg_abs_le _
  have h2 := mul_le_mul_of_nonneg_left (abs_add_le (n : ℝ) a) hC
  have h3 := mul_le_mul_of_nonneg_left h1 hLamPos17.le
  have hpi : π ≠ 0 := pi_pos.ne'
  have h4 : -π * (lam / π * (n : ℝ) ^ 2 - 2 * ((2 * lam * |a| + C) / (2 * π)) * |(n : ℝ)|) =
      -lam * (n : ℝ) ^ 2 + (2 * lam * |a| + C) * |(n : ℝ)| := by
    field_simp
    ring
  rw [Int.cast_abs, h4]
  nlinarith [mul_nonneg hLamPos17.le (sq_nonneg a)]

private lemma exists_pos_lower_bound_of_pos_def (A : Matrix (Fin g) (Fin g) ℝ) (hA : A.PosDef) :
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

private def dotCLM (u : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, u j • ContinuousLinearMap.proj j

private lemma dotCLM_apply (u v : Fin g → ℂ) : dotCLM u v = u ⬝ᵥ v := by
  simp [dotCLM, dotProduct]

private lemma norm_dotCLM_le (u : Fin g → ℂ) : ‖dotCLM u‖ ≤ ∑ j, ‖u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  rw [dotCLM_apply, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)

private def thetaTerm5 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  cexp (π * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j))

private lemma re_theta_exponent (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ) (z : Fin g → ℂ) :
    (π * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
      2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j)).re =
      -π * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * π * ∑ j, u j * (z j).im := by
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma norm_thetaTerm_le3 (τ : Matrix (Fin g) (Fin g) ℂ) {lam R C : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (hEvalAlgebraMap : 2 * π * R ≤ C) (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖thetaTerm5 τ u b z‖ ≤ ∏ j, Real.exp (-(π * lam) * u j ^ 2 + C * |u j|) := by
  rw [thetaTerm5, Complex.norm_exp, re_theta_exponent, ← Real.exp_sum]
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

private lemma hasFDerivAt_thetaTerm (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) :
    HasFDerivAt (thetaTerm5 τ u b)
      (thetaTerm5 τ u b z • ((2 * π * I) • dotCLM fun j => (u j : ℂ))) z := by
  have he : thetaTerm5 τ u b = fun x => cexp ((π * I * ((fun j => (u j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (u j : ℂ)) + 2 * π * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (b j : ℂ))) +
      ((2 * π * I) • dotCLM fun j => (u j : ℂ)) x) := by
    funext x
    simp only [thetaTerm5, _root_.smul_apply, dotCLM_apply, smul_eq_mul,
      dotProduct, mul_add, Finset.sum_add_distrib]
    ring_nf
  rw [he]
  exact (((2 * π * I) • dotCLM fun j => (u j : ℂ)).hasFDerivAt.const_add _).cexp

private lemma norm_fderiv_thetaTerm_le (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖thetaTerm5 τ u b z • ((2 * π * I) • dotCLM fun j => (u j : ℂ))‖ ≤
      2 * π * ∏ j, Real.exp (-(π * lam) * u j ^ 2 + (2 * π * R + 1) * |u j|) := by
  have hT := norm_thetaTerm_le3 τ hq le_rfl u b z hz
  have hL : ‖dotCLM fun j => (u j : ℂ)‖ ≤ ∏ j, Real.exp |u j| := by
    refine (norm_dotCLM_le _).trans ?_
    rw [← Real.exp_sum]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (∑ j, |u j|)]
  have h2π : ‖(2 * π * I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos pi_pos]
  rw [norm_smul, norm_smul, h2π]
  calc ‖thetaTerm5 τ u b z‖ * (2 * π * ‖dotCLM fun j => (u j : ℂ)‖)
      ≤ (∏ j, Real.exp (-(π * lam) * u j ^ 2 + 2 * π * R * |u j|)) *
          (2 * π * ∏ j, Real.exp |u j|) := by
        gcongr
    _ = 2 * π * ∏ j, Real.exp (-(π * lam) * u j ^ 2 + (2 * π * R + 1) * |u j|) := by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Real.exp_add]
        ring_nf
private theorem differentiable_thetaSeries {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (c : ThetaCharacteristic g M) :
    Differentiable ℂ fun z => thetaSeries M τ z c := by
  obtain ⟨lam, hLamPos17, hq⟩ := exists_pos_lower_bound_of_pos_def _ hτ.2
  let shift : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
  let idx : (Fin g → ℤ) → Fin g → ℝ := fun n j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have hθ : (fun z => thetaSeries M τ z c) =
      fun z => ∑' n, thetaTerm5 τ (idx n) shift z := by
    funext z
    simp only [thetaSeries, thetaTerm5, idx, shift]
    push_cast
    rfl
  rw [hθ]
  intro z₀
  obtain ⟨R, hREq⟩ : ∃ R : ℝ, R = ‖z₀‖ + 1 := ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [hREq]; positivity
  have hSummableMajorant : Summable fun n : Fin g → ℤ =>
      ∏ j, Real.exp (-(π * lam) * idx n j ^ 2 + (2 * π * R + 1) * |idx n j|) :=
    summable_prod_of_nonneg_summable2 g
      (fun j k => Real.exp (-(π * lam) * ((k : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 +
        (2 * π * R + 1) * |(k : ℝ) + ((c.1 j : ℕ) : ℝ) / M|))
      (fun _ _ => (Real.exp_pos _).le)
      fun j => summable_exp_neg_quad_add_linear (mul_pos pi_pos hLamPos17) (by positivity) _
  have hball : ∀ x ∈ Metric.ball z₀ 1, ∀ j, |(x j).im| ≤ R := by
    intro x hx j
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc |(x j).im| ≤ ‖x j‖ := abs_im_le_norm _
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ ≤ ‖z₀‖ + ‖x - z₀‖ := norm_le_norm_add_norm_sub' x z₀
      _ ≤ R := by rw [hREq]; linarith
  have hz₀ : z₀ ∈ Metric.ball z₀ 1 := Metric.mem_ball_self one_pos
  have hSummableShift : Summable fun n => thetaTerm5 τ (idx n) shift z₀ := by
    have hC : 2 * π * R ≤ 2 * π * R + 1 := by linarith
    have hnorm : Summable fun n => ‖thetaTerm5 τ (idx n) shift z₀‖ :=
      hSummableMajorant.of_nonneg_of_le (fun n => norm_nonneg _)
        fun n => norm_thetaTerm_le3 τ hq hC (idx n) shift z₀ (hball z₀ hz₀)
    exact hnorm.of_norm
  exact (hasFDerivAt_tsum_of_isPreconnected (hSummableMajorant.mul_left (2 * π)) Metric.isOpen_ball
    (convex_ball z₀ 1).isPreconnected
    (fun n x _ => hasFDerivAt_thetaTerm τ (idx n) shift x)
    (fun n x hx => norm_fderiv_thetaTerm_le τ hq _ _ x (hball x hx)) hz₀ hSummableShift
    hz₀).differentiableAt

end Construction9

section AuxiliaryLemmas14

private lemma fin_cons_piFinSuccAbove_zero {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (Fin.cons (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 z).1
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 z).2 : Fin (n + 1) → ℂ) = z := by
  simp [MeasurableEquiv.piFinSuccAbove]

private lemma differentiable_fin_cons_tail {n : ℕ} (t : ℂ) :
    Differentiable ℂ fun w : Fin n → ℂ => (Fin.cons t w : Fin (n + 1) → ℂ) := by
  rw [differentiable_pi]
  intro k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simpa using differentiable_apply k

private lemma differentiable_fin_cons_head {n : ℕ} (w : Fin n → ℂ) :
    Differentiable ℂ fun t : ℂ => (Fin.cons t w : Fin (n + 1) → ℂ) := by
  rw [differentiable_pi]
  intro k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simp

private lemma volume_zero_set_eq_zero_one_dim {h : ℂ → ℂ} (hh : Differentiable ℂ h) {x : ℂ}
    (hx : h x ≠ 0) : volume {t | h t = 0} = 0 := by
  have hCodiscrete : h ⁻¹' {0}ᶜ ∈ codiscrete ℂ :=
    AnalyticOnNhd.preimage_zero_mem_codiscrete (fun z _ => hh.analyticAt z) hx
  have hae := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ)) MeasurableSet.univ hCodiscrete
  rw [Measure.restrict_univ, mem_ae_iff] at hae
  have hSetEq15 : (h ⁻¹' {0}ᶜ)ᶜ = {t | h t = 0} := by
    ext t
    simp
  rwa [hSetEq15] at hae

private lemma volume_zero_set_eq_zero_aux (n : ℕ) : ∀ f : (Fin n → ℂ) → ℂ,
    Differentiable ℂ f → ∀ a, f a ≠ 0 → volume {z | f z = 0} = 0 := by
  induction n with
  | zero =>
    intro f _ a ha
    have hempty : {z : Fin 0 → ℂ | f z = 0} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rwa [Subsingleton.elim z a]
    rw [hempty, measure_empty]
  | succ n ih =>
    intro f hf a ha
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 with heDef2
    have he : MeasurePreserving e volume
        ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
    set S : Set (ℂ × (Fin n → ℂ)) := {p | f (Fin.cons p.1 p.2) = 0} with hSDef
    have hpre : {z : Fin (n + 1) → ℂ | f z = 0} = e ⁻¹' S := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, e, fin_cons_piFinSuccAbove_zero]
    have hS : MeasurableSet S :=
      e.measurableSet_preimage.mp
        (hpre ▸ (isClosed_eq hf.continuous continuous_const).measurableSet)
    rw [hpre, he.measure_preimage_equiv, Measure.prod_apply_symm hS]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have hIH := ih (fun w => f (Fin.cons (a 0) w)) (hf.comp (differentiable_fin_cons_tail (a 0)))
      (Fin.tail a) (by simpa only [Fin.cons_self_tail] using ha)
    have hae : ∀ᵐ s ∂(volume : Measure (Fin n → ℂ)), f (Fin.cons (a 0) s) ≠ 0 := by
      rw [ae_iff]
      simpa only [ne_eq, not_not] using hIH
    filter_upwards [hae] with s hs
    exact volume_zero_set_eq_zero_one_dim (hf.comp (differentiable_fin_cons_head s)) hs

private theorem volume_zero_set_eq_zero_of_differentiable {g : ℕ} {h : (Fin g → ℂ) → ℂ} (hd : Differentiable ℂ h)
    (hNonzero : ∃ z, h z ≠ 0) : volume {z | h z = 0} = 0 := by
  obtain ⟨a, ha⟩ := hNonzero
  exact volume_zero_set_eq_zero_aux g h hd a ha

end AuxiliaryLemmas14


private theorem exterior_top_form_det_eq {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (φ : K →+* ℂ) (δ : Fin g → K → ℂ) (hDeltaAdd3 : ∀ l a b, δ l (a + b) = δ l a + δ l b)
    (hmul : ∀ l a b, δ l (a * b) = φ a * δ l b + φ b * δ l a)
    (halg : ∀ l (a : L), δ l (algebraMap L K a) = 0) (f f' e : K) (x x' : Fin g → K)
    (h : f • exteriorPower.ιMulti K g (fun j => KaehlerDifferential.D L K (x j)) =
      e • (f' • exteriorPower.ιMulti K g (fun j => KaehlerDifferential.D L K (x' j)))) :
    φ f * (Matrix.of fun j l => δ l (x j)).det =
      φ e * (φ f' * (Matrix.of fun j l => δ l (x' j)).det) := by
  let _ : Algebra K ℂ := φ.toAlgebra
  let _ : Algebra L ℂ := (φ.comp (algebraMap L K)).toAlgebra
  have : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let D : Fin g → Derivation L K ℂ := fun l => Derivation.mk'
    { toFun := δ l
      map_add' := hDeltaAdd3 l
      map_smul' := fun a k => by
        simp only [Algebra.smul_def, RingHom.id_apply, hmul, halg, mul_zero, add_zero]
        rfl }
    (fun a b => by simp only [LinearMap.coe_mk, AddHom.coe_mk, hmul]; rfl)
  let Λ : Ω[K⁄L] →ₗ[K] (Fin g → ℂ) := LinearMap.pi fun l => (D l).liftKaehlerDifferential
  let A : Ω[K⁄L] [⋀^Fin g]→ₗ[K] ℂ :=
    { ((Matrix.detRowAlternating : (Fin g → ℂ) [⋀^Fin g]→ₗ[ℂ] ℂ).toMultilinearMap.restrictScalars
        K).compLinearMap (fun _ => Λ) with
      map_eq_zero_of_eq' := fun v i j hVij hij =>
        Matrix.detRowAlternating.map_eq_zero_of_eq (fun r => Λ (v r)) (by simp [hVij]) hij }
  have key : ∀ y : Fin g → K, exteriorPower.alternatingMapLinearEquiv A
      (exteriorPower.ιMulti K g (fun j => KaehlerDifferential.D L K (y j))) =
        (Matrix.of fun j l => δ l (y j)).det := by
    intro y
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    show Matrix.detRowAlternating (fun j => Λ (KaehlerDifferential.D L K (y j))) = _
    congr 1
    ext j l
    simp [Λ, D, Derivation.liftKaehlerDifferential_comp_D]
  have := congrArg (exteriorPower.alternatingMapLinearEquiv A) h
  rw [map_smul, map_smul, map_smul, key, key] at this
  simp only [Algebra.smul_def] at this
  exact this


section Realisation

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M}
  {ε : ThetaCharacteristic g M → ℂ}

private theorem eval_two_hom_pi_apply (s : L →+* ℂ) (G : ThetaCharacteristic g M → (Fin g → ℂ) → ℂ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) G P z =
      MvPolynomial.eval₂ s (fun c => G c z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Pi.add_apply, hp, hq, eval₂_add]
  | mul_X p c hp => simp only [map_mul, Pi.mul_apply, hp, eval₂_mul, eval₂Hom_X', eval₂_X]

private theorem evalThetaPolynomial_eq_zero_of_ker
    (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {P : MvPolynomial (ThetaCharacteristic g M) L} (hP : ρ P = 0) (z : Fin g → ℂ) :
    evalThetaPolynomial s τ σ ε P z = 0 := by
  have h1 : P ∈ thetaRelationIdeal2 L s τ M σ ε := hVanish33 ▸ RingHom.mem_ker.mpr hP
  rw [thetaRelationIdeal2, RingHom.mem_ker] at h1
  exact (eval_two_hom_pi_apply _ _ _ z).symm.trans (congrFun h1 z)

private theorem exists_evalThetaPolynomial_ne_zero
    (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {Q : MvPolynomial (ThetaCharacteristic g M) L} (hQ : ρ Q ≠ 0) :
    ∃ z, evalThetaPolynomial s τ σ ε Q z ≠ 0 := by
  by_contra! h
  refine hQ (RingHom.mem_ker.mp (hVanish33 ▸ ?_))
  rw [thetaRelationIdeal2, RingHom.mem_ker]
  exact funext fun z => (eval_two_hom_pi_apply _ _ _ z).trans (h z)

private theorem differentiable_evalThetaPolynomial
    (hθ : ∀ c, Differentiable ℂ fun z => thetaSeries M τ z c)
    (P : MvPolynomial (ThetaCharacteristic g M) L) :
    Differentiable ℂ (evalThetaPolynomial s τ σ ε P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    convert differentiable_const (s a) using 1
    funext z
    simp [evalThetaPolynomial]
  | add p q hp hq =>
    convert hp.add hq using 1
    funext z
    simp [evalThetaPolynomial, eval₂_add]
  | mul_X p c hp =>
    convert hp.mul ((differentiable_const (ε c)).mul (hθ (σ c))) using 1
    funext z
    simp [evalThetaPolynomial, eval₂_mul]

private theorem evalFieldElement_eq_div
    (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε) {k : F}
    (hk : ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2)
    {P Q : MvPolynomial (ThetaCharacteristic g M) L} (hQ : ρ Q ≠ 0) (hRatioEq4 : k = ρ P / ρ Q)
    {z : Fin g → ℂ} (hz : evalThetaPolynomial s τ σ ε hk.choose.2 z ≠ 0)
    (hThetaNeZero5 : evalThetaPolynomial s τ σ ε Q z ≠ 0) :
    evalFieldElement s τ σ ε ρ k z =
      evalThetaPolynomial s τ σ ε P z / evalThetaPolynomial s τ σ ε Q z := by
  obtain ⟨hQ', hk'⟩ := hk.choose_spec
  rw [evalFieldElement, dite_eq_left hk, div_eq_div_iff hz hThetaNeZero5]
  have hrel : ρ (hk.choose.1 * Q - P * hk.choose.2) = 0 := by
    rw [map_sub, map_mul, map_mul, sub_eq_zero]
    have h2 : ρ P / ρ Q = ρ hk.choose.1 / ρ hk.choose.2 := hRatioEq4.symm.trans hk'
    rw [div_eq_div_iff hQ hQ'] at h2
    linear_combination (-1 : F) * h2
  have h0 := evalThetaPolynomial_eq_zero_of_ker hVanish33 hrel z
  simp only [evalThetaPolynomial, eval₂_sub, eval₂_mul] at h0 ⊢
  linear_combination h0

private theorem exists_polynomial_quotient_representation (hM : 0 < M) (k : thetaFunctionField hM ρ) :
    ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  let S : Subfield F :=
    { carrier := {x | ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L ×
        MvPolynomial (ThetaCharacteristic g M) L, ρ PQ.2 ≠ 0 ∧ x = ρ PQ.1 / ρ PQ.2}
      mul_mem' := by
        rintro _ _ ⟨⟨P, Q⟩, hQ, rfl⟩ ⟨⟨P', Q'⟩, hQ', rfl⟩
        exact ⟨(P * P', Q * Q'), by simpa using mul_ne_zero hQ hQ',
          by simp only [map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨(1, 1), by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨⟨P, Q⟩, hQ, rfl⟩ ⟨⟨P', Q'⟩, hQ', rfl⟩
        exact ⟨(P * Q' + Q * P', Q * Q'), by simpa using mul_ne_zero hQ hQ',
          by simp only [div_add_div _ _ hQ hQ', map_add, map_mul]⟩
      zero_mem' := ⟨(0, 1), by simp, by simp⟩
      neg_mem' := by
        rintro _ ⟨⟨P, Q⟩, hQ, rfl⟩
        exact ⟨(-P, Q), hQ, by simp [neg_div]⟩
      inv_mem' := by
        rintro _ ⟨⟨P, Q⟩, hQ, rfl⟩
        by_cases hP : ρ P = 0
        · exact ⟨(0, 1), by simp, by simp [hP]⟩
        · exact ⟨(Q, P), hP, by simp [inv_div]⟩ }
  let S' : IntermediateField L F := S.toIntermediateField fun a =>
    ⟨(C a, 1), by simp, by simp [← MvPolynomial.algebraMap_eq]⟩
  have hle : thetaFunctionField hM ρ ≤ S' := by
    rw [thetaFunctionField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨(0, 1), by simp, by simp [h0]⟩
    · exact ⟨(X c, X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)), h0, rfl⟩
  exact hle k.2

end Realisation

private theorem modelJacobianFunction_eq_mul_at {g M : ℕ} (hM : 0 < M) {L : Type} [Field L] {F : Type}
    [Field F] [Algebra L F] {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M}
    {ε : ThetaCharacteristic g M → ℂ} (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    (hV : ∀ P, Differentiable ℂ (evalThetaPolynomial s τ σ ε P))
    (m m' : ImportedTopFormModel L (thetaFunctionField hM ρ) g) (e : thetaFunctionField hM ρ)
    (hTripleFormSmul : ImportedTopFormModel.tripleForm m = e • ImportedTopFormModel.tripleForm m') {z₀ : Fin g → ℂ}
    (hz₀ : ∀ Q, ρ Q ≠ 0 → evalThetaPolynomial s τ σ ε Q z₀ ≠ 0) :
    modelJacobianFunction hM m s τ σ ε z₀ =
      evalFieldElement s τ σ ε ρ (e : F) z₀ * modelJacobianFunction hM m' s τ σ ε z₀ := by
  set V := evalThetaPolynomial s τ σ ε with hVDef
  let R : thetaFunctionField hM ρ → (Fin g → ℂ) → ℂ := fun k => evalFieldElement s τ σ ε ρ (k : F)
  have hrep : ∀ k : thetaFunctionField hM ρ, ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L ×
      MvPolynomial (ThetaCharacteristic g M) L, ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 :=
    fun k => exists_polynomial_quotient_representation hM k
  have hEventuallyNeZero : ∀ k : thetaFunctionField hM ρ, ∀ᶠ z in nhds z₀, V (hrep k).choose.2 z ≠ 0 :=
    fun k =>
    (hV _).continuous.continuousAt.eventually_ne (hz₀ _ (hrep k).choose_spec.1)
  have hRRep : ∀ k : thetaFunctionField hM ρ,
      R k = fun z => V (hrep k).choose.1 z / V (hrep k).choose.2 z := fun k => funext fun z => by
    simp only [R, evalFieldElement, dite_eq_left (hrep k), hVDef]
  have hdiff : ∀ k : thetaFunctionField hM ρ, DifferentiableAt ℂ (R k) z₀ := fun k => by
    rw [hRRep k]
    exact ((hV _).differentiableAt.mul ((hV _).differentiableAt.inv
      (hz₀ _ (hrep k).choose_spec.1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => div_eq_mul_inv _ _)
  have hden : ∀ (a b : thetaFunctionField hM ρ) (z : Fin g → ℂ),
      V (hrep a).choose.2 z ≠ 0 →
      V (hrep b).choose.2 z ≠ 0 → ρ ((hrep a).choose.2 * (hrep b).choose.2) ≠ 0 ∧
        V ((hrep a).choose.2 * (hrep b).choose.2) z ≠ 0 := by
    intro a b z hAz hBz
    refine ⟨by rw [map_mul]; exact mul_ne_zero (hrep a).choose_spec.1 (hrep b).choose_spec.1, ?_⟩
    simp only [hVDef, evalThetaPolynomial, eval₂_mul] at hAz hBz ⊢
    exact mul_ne_zero hAz hBz
  have hRMul : ∀ a b : thetaFunctionField hM ρ, R (a * b) =ᶠ[nhds z₀] R a * R b := fun a b => by
    obtain ⟨hQa, ha⟩ := (hrep a).choose_spec
    obtain ⟨hQb, hb⟩ := (hrep b).choose_spec
    filter_upwards [hEventuallyNeZero a, hEventuallyNeZero b, hEventuallyNeZero (a * b)] with z hAz hBz hV1_2
    obtain ⟨hQ, hV2⟩ := hden a b z hAz hBz
    rw [Pi.mul_apply, hRRep a, hRRep b]
    simp only [R]
    rw [evalFieldElement_eq_div hVanish33 (hrep (a * b)) hQ (P := (hrep a).choose.1 * (hrep b).choose.1)
      (by push_cast; rw [map_mul, map_mul, ← div_mul_div_comm, ← ha, ← hb]) hV1_2 hV2]
    simp only [hVDef, evalThetaPolynomial, eval₂_mul]
    rw [div_mul_div_comm]
  have hRAdd : ∀ a b : thetaFunctionField hM ρ, R (a + b) =ᶠ[nhds z₀] R a + R b := fun a b => by
    obtain ⟨hQa, ha⟩ := (hrep a).choose_spec
    obtain ⟨hQb, hb⟩ := (hrep b).choose_spec
    filter_upwards [hEventuallyNeZero a, hEventuallyNeZero b, hEventuallyNeZero (a + b)] with z hAz hBz hV1_2
    obtain ⟨hQ, hV2⟩ := hden a b z hAz hBz
    rw [Pi.add_apply, hRRep a, hRRep b]
    simp only [R]
    rw [evalFieldElement_eq_div hVanish33 (hrep (a + b)) hQ
      (P := (hrep a).choose.1 * (hrep b).choose.2 + (hrep a).choose.2 * (hrep b).choose.1)
      (by push_cast; rw [map_add, map_mul, map_mul, map_mul, ← div_add_div _ _ hQa hQb,
        ← ha, ← hb]) hV1_2 hV2]
    simp only [hVDef, evalThetaPolynomial, eval₂_mul, eval₂_add] at hAz hBz ⊢
    rw [div_add_div _ _ hAz hBz]
  have hRAlgebraMap : ∀ a : L, R (algebraMap L (thetaFunctionField hM ρ) a) =ᶠ[nhds z₀]
      fun _ => s a := fun a => by
    filter_upwards [hEventuallyNeZero (algebraMap L (thetaFunctionField hM ρ) a)] with z hAz
    simp only [R]
    rw [evalFieldElement_eq_div hVanish33 (hrep (algebraMap L (thetaFunctionField hM ρ) a)) (Q := 1)
      (P := C a) (by simp)
      (by simp [← MvPolynomial.algebraMap_eq]) hAz (by simp [evalThetaPolynomial])]
    simp [evalThetaPolynomial]
  let φ : thetaFunctionField hM ρ →+* ℂ :=
    { toFun := fun k => R k z₀
      map_one' := by simpa using (hRAlgebraMap 1).self_of_nhds
      map_mul' := fun a b => (hRMul a b).self_of_nhds
      map_zero' := by simpa using (hRAlgebraMap 0).self_of_nhds
      map_add' := fun a b => (hRAdd a b).self_of_nhds }
  let δ : Fin g → thetaFunctionField hM ρ → ℂ := fun l k => fderiv ℂ (R k) z₀ (Pi.single l 1)
  have hDeltaAdd3 : ∀ l a b, δ l (a + b) = δ l a + δ l b := fun l a b => by
    simp only [δ]
    rw [(hRAdd a b).fderiv_eq, fderiv_add (hdiff a) (hdiff b)]
    rfl
  have hmul : ∀ l a b, δ l (a * b) = φ a * δ l b + φ b * δ l a := fun l a b => by
    simp only [δ]
    rw [(hRMul a b).fderiv_eq, fderiv_mul (hdiff a) (hdiff b)]
    simp [φ]
  have halg : ∀ l (a : L), δ l (algebraMap L (thetaFunctionField hM ρ) a) = 0 := fun l a => by
    simp only [δ]
    rw [(hRAlgebraMap a).fderiv_eq]
    simp
  simp only [ImportedTopFormModel.tripleForm] at hTripleFormSmul
  exact exterior_top_form_det_eq φ δ hDeltaAdd3 hmul halg (m.coeff : thetaFunctionField hM ρ)
    (m'.coeff : thetaFunctionField hM ρ) e
    (fun j => (m.coord j : thetaFunctionField hM ρ))
    (fun j => (m'.coord j : thetaFunctionField hM ρ)) hTripleFormSmul

theorem jacobian_scales_with_form : jacobianScalesWithForm := by
  intro g M hM L _ _ F _ _ ρ s τ' σ ε m m' e hτ _ hVanish33 hTripleFormSmul
  have hV : ∀ P, Differentiable ℂ (evalThetaPolynomial s τ' σ ε P) :=
    differentiable_evalThetaPolynomial (differentiable_thetaSeries hτ)
  have : Countable L := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have hAeNeZero : ∀ᵐ z, ∀ Q, ρ Q ≠ 0 → evalThetaPolynomial s τ' σ ε Q z ≠ 0 := by
    rw [ae_iff]
    have hSetEq15 : {z | ¬∀ Q, ρ Q ≠ 0 → evalThetaPolynomial s τ' σ ε Q z ≠ 0} =
        ⋃ Q : {Q : MvPolynomial (ThetaCharacteristic g M) L // ρ Q ≠ 0},
          {z | evalThetaPolynomial s τ' σ ε Q.1 z = 0} := by ext z; simp
    rw [hSetEq15]
    exact measure_iUnion_null fun Q =>
      volume_zero_set_eq_zero_of_differentiable (hV Q.1) (exists_evalThetaPolynomial_ne_zero hVanish33 Q.2)
  filter_upwards [hAeNeZero] with z hz
  exact modelJacobianFunction_eq_mul_at hM hVanish33 hV m m' e hTripleFormSmul hz

end ArithmeticCore.AbelianHeights2
