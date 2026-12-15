/- Reading edition
Defines subalgebras of analytic germs, functions with vanishing directional derivative,
and functions of exponential growth on a half strip, proving polynomial evaluation and
adjugate closure before assembling parameter estimates.
-/

import P.MixedShimura.C.ComplexSpanBlockMatrixAlgebra
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

open MvPolynomial (eval)

theorem eval_smul_of_is_homogeneous2 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : m.degree = k := by
    by_contra hn
    exact (MvPolynomial.mem_support_iff.1 hm) (h.coeff_eq_zero hn)
  have e : ∑ i ∈ m.support, m i = k := this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

section
variable {X κ n : Type} (𝒜 : Subalgebra ℂ (X → ℂ))
theorem mvPolynomial_eval_mem2 (Φ : MvPolynomial κ ℂ) {f : X → κ → ℂ} (h : ∀ i, (fun x => f x i) ∈ 𝒜) :
    (fun x => eval (f x) Φ) ∈ 𝒜 := by
  induction Φ using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact 𝒜.algebraMap_mem a
  | add p q hp hq => simp only [map_add]; exact 𝒜.add_mem hp hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact 𝒜.mul_mem hp (h i)
theorem det_and_mul_adjugate_mem [Fintype n] [DecidableEq n] {M N : X → Matrix n n ℂ} (h : ∀ i j, (fun x => M x i j) ∈ 𝒜)
    (h' : ∀ i j, (fun x => N x i j) ∈ 𝒜) :
    (fun x => (N x).det) ∈ 𝒜 ∧ ∀ i j, (fun x => (M x * (N x).adjugate) i j) ∈ 𝒜 := by
  let M' : Matrix n n 𝒜 := of fun i j => ⟨_, h i j⟩
  let N' : Matrix n n 𝒜 := of fun i j => ⟨_, h' i j⟩
  let φ : X → 𝒜 →+* ℂ := fun x => (Pi.evalRingHom _ x).comp 𝒜.val.toRingHom
  refine ⟨?_, fun i j => ?_⟩
  · convert N'.det.2 using 1
    exact funext fun x => ((φ x).map_det N').symm
  · convert ((M' * N'.adjugate) i j).2 using 1
    refine funext fun x => ?_
    have e := map_mul (φ x).mapMatrix M' N'.adjugate
    rw [(φ x).map_adjugate] at e
    exact (congrFun (congrFun e i) j).symm
end

def analyticGermAlgebra {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  algebraMap_mem' _ := analyticAt_const
def directionalKernelAlgebra {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x z : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | DifferentiableAt ℂ f x ∧ fderiv ℂ f x z = 0}
  mul_mem' h h' := ⟨h.1.mul h'.1, by rw [fderiv_mul h.1 h'.1]; simp [h.2, h'.2]⟩
  add_mem' h h' := ⟨h.1.add h'.1, by rw [fderiv_add h.1 h'.1]; simp [h.2, h'.2]⟩
  algebraMap_mem' a := ⟨differentiableAt_const a, by
    change fderiv ℂ (fun _ : E => a) x z = 0
    simp⟩
theorem expGrowth_nonneg_constant {f : ℂ → ℂ} (h : ExpGrowthBounded f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖f u‖ ≤ C * Real.exp (C * u.im) :=
  let ⟨C, hC⟩ := h
  ⟨C, nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC I (by simp) (by simp))) (Real.exp_pos _), hC⟩
def expGrowthAlgebra : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | ExpGrowthBounded f}
  mul_mem' h h' := by
    obtain ⟨C, c0, h⟩ := expGrowth_nonneg_constant h
    obtain ⟨D, d0, h'⟩ := expGrowth_nonneg_constant h'
    refine ⟨C * D + C + D, fun u h1 h2 => ?_⟩
    have h3 : 0 ≤ C * D := mul_nonneg c0 d0
    rw [Pi.mul_apply, norm_mul]
    refine (mul_le_mul (h u h1 h2) (h' u h1 h2) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← Real.exp_add]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity)
  add_mem' h h' := by
    obtain ⟨C, c0, h⟩ := expGrowth_nonneg_constant h
    obtain ⟨D, d0, h'⟩ := expGrowth_nonneg_constant h'
    refine ⟨C + D, fun u h1 h2 => (norm_add_le _ _).trans ?_⟩
    rw [add_mul C D (Real.exp _)]
    exact add_le_add ((h u h1 h2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) c0))
      ((h' u h1 h2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) d0))
  algebraMap_mem' a := ⟨‖a‖, fun u _ h2 => le_mul_of_one_le_right (norm_nonneg a)
    (Real.one_le_exp (mul_nonneg (norm_nonneg a) (by linarith)))⟩

theorem constant_parameters_from_inputs_proof : ConstantParametersFromInputs := by
  intro u1 n0 hModelInput hEventualHeight G d _ h S Γ baseForm s castIntegralMatrix a hCastVal conn hG hE hs hg ha hDetAux hS hDerivKernel k Φ hΦ hinv
  obtain ⟨F, hF⟩ : ∃ F : ParameterFiberPair G d (hNLeMul3 G × hNLeMul3 G) → ℂ, F = fun p =>
    eval (fun x : hNLeMul3 G × hNLeMul3 G => ((of fun i j => p.2.2 (i, j)) * (baseForm p.2.1).adjugate : MatrixFamily G ℂ) x.1 x.2) Φ := ⟨_, rfl⟩
  have hAnalytic : ∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ (fun p : ParameterFiberPair G d (hNLeMul3 G × hNLeMul3 G) => (baseForm p.2.1).det) p := by
    intro p hp
    have h1 := det_and_mul_adjugate_mem (analyticGermAlgebra p) (M := fun p => of fun i j => p.2.2 (i, j)) (N := fun p => baseForm p.2.1)
      (fun i j => analyticAt_pi_iff.1 (analyticAt_snd.comp analyticAt_snd) (i, j))
      fun i j => ((hG p hp).1 i j _ rfl).comp (f := fun p : ParameterFiberPair G d (hNLeMul3 G × hNLeMul3 G) => p.2.1)
        (analyticAt_fst.comp analyticAt_snd)
    exact ⟨hF ▸ mvPolynomial_eval_mem2 (analyticGermAlgebra p) Φ fun x => h1.2 x.1 x.2, h1.1⟩
  have ex : ∀ β, Lift h S β → ExpGrowthBounded (fun u => F (β u)) ∧ ExpGrowthBounded fun u => (baseForm (β u).2.1).det ^ 2 := by
    intro β hβ
    have h1 := det_and_mul_adjugate_mem expGrowthAlgebra (M := fun u => of fun i j => (β u).2.2 (i, j)) (N := fun u => baseForm (β u).2.1)
      (fun i j => (hE β hβ i j).2) fun i j => (hE β hβ i j).1
    exact ⟨hF ▸ mvPolynomial_eval_mem2 expGrowthAlgebra Φ fun x => h1.2 x.1 x.2, expGrowthAlgebra.pow_mem h1.1 2⟩
  have hInvariant : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, actFiber γ p.2) = F p ∧ (baseForm (actFiber γ p.2).1).det ^ 2 = (baseForm p.2.1).det ^ 2 := by
    intro γ hγ p hp
    obtain ⟨ε, e1, e2⟩ := (hG p hp).2 γ hγ
    have d1 : (repMatrix ℂ γ).det ^ 2 = 1 := by
      have h1 := congrArg (Int.castRingHom ℂ) (Int.isUnit_sq (SymplecticGroup.symplectic_det γ.2))
      rwa [map_pow, map_one, RingHom.map_det] at h1
    have d2 : (repMatrix ℂ γ).adjugate = (repMatrix ℂ γ).det • repMatrix ℂ γ⁻¹ := by
      rw [← Matrix.mul_one (adjugate _), ← cast_one4, ← mul_inv_cancel γ, cast_mul7, ← Matrix.mul_assoc, adjugate_mul,
        Matrix.smul_mul, Matrix.one_mul]
    refine ⟨?_, by
      rw [actFiber, e2, det_smul, det_mul, mul_pow, mul_pow, pow_right_comm, e1, d1, one_pow, one_mul, one_mul]⟩
    rw [hF]
    simp only [actFiber, e2, adjugate_smul, adjugate_mul_distrib, d2, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      ← Matrix.mul_assoc]
    rw [eval_smul_of_is_homogeneous2 hΦ, eval_smul_of_is_homogeneous2 hΦ, pow_right_comm, pow_mul, pow_mul, e1, d1, one_pow, one_pow, one_mul, one_mul]
    exact hinv _ ⟨p, hp, rfl⟩ _ (Γ.inv_mem hγ)
  obtain ⟨P, hP, hP'⟩ := hEventualHeight G d _ h S Γ hCastVal F (fun p hp => (hAnalytic p hp).1) (fun γ hγ p hp => (hInvariant γ hγ p hp).1)
    fun β hβ => (ex β hβ).1
  obtain ⟨Q, hQ, hQ'⟩ := hEventualHeight G d _ h S Γ hCastVal (fun p => (baseForm p.2.1).det ^ 2) (fun p hp => (hAnalytic p hp).2.pow 2)
    (fun γ hγ p hp => (hInvariant γ hγ p hp).2) fun β hβ => (ex β hβ).2
  have g1 : matrixAnalyticOn ℂ (fun w => baseForm (s w)) {a} := by
    intro i j x hx
    rw [hx]
    exact AnalyticAt.comp (g := fun v => baseForm v i j) (f := s) ((hG _ hS.self_of_nhds).1 i j (s a) rfl) hs
  obtain ⟨g2, -, hg2⟩ := (u1 ℂ _ {a}).2.2 _ _ g1
  have hAux := ((u1 ℂ _ {a}).1 _ _ _ _ _ hg (hg2 (by rintro _ rfl; rwa [← ha]))).1
  have hD := hS.and ((g2 a rfl).continuousAt.eventually_ne (by rwa [← ha]))
  have e : ∀ w, eval (fun x : hNLeMul3 G × hNLeMul3 G => (castIntegralMatrix w * (baseForm (s w))⁻¹ : MatrixFamily G ℂ) x.1 x.2) Φ =
      F (w, s w, fun x => castIntegralMatrix w x.1 x.2) * ((baseForm (s w)).det ^ 2)⁻¹ ^ k := fun w => by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    rw [eval_smul_of_is_homogeneous2 hΦ, hF, mul_comm, pow_mul, inv_pow]
    rfl
  have key := hDerivKernel (fun w => eval (fun x : hNLeMul3 G × hNLeMul3 G => (castIntegralMatrix w * (baseForm (s w))⁻¹ : MatrixFamily G ℂ) x.1 x.2) Φ)
    (mvPolynomial_eval_mem2 (analyticGermAlgebra a) Φ fun x => hAux x.1 x.2 a rfl) ⟨_, hD, by
      obtain ⟨k1_2, -, -, k2, -⟩ := n0 (d → ℂ) d
        {w | (w, s w, fun x : hNLeMul3 G × hNLeMul3 G => castIntegralMatrix w x.1 x.2) ∈ S ∧ (baseForm (s w)).det ≠ 0} id
      have a2 := k2 (fun w => (baseForm (s w)).det ^ 2)
        ⟨Q, hQ, fun w hw => hQ' (w, s w, fun x => castIntegralMatrix w x.1 x.2) hw.1⟩ fun w hw => pow_ne_zero 2 hw.2
      have h1 := k1_2 Bool (fun w b => cond b (F (w, s w, fun x => castIntegralMatrix w x.1 x.2)) ((baseForm (s w)).det ^ 2)⁻¹)
        (MvPolynomial.X true * MvPolynomial.X false ^ k) (by
          rintro (_ | _)
          · simp only [cond_false]; exact a2
          · simp only [cond_true]; exact ⟨P, hP, fun w hw => hP' (w, s w, fun x => castIntegralMatrix w x.1 x.2) hw.1⟩)
      simp only [map_mul, map_pow, MvPolynomial.eval_X, cond_true, cond_false, ← e] at h1
      exact h1⟩
    ((eventually_all.2 fun x : hNLeMul3 G × hNLeMul3 G => (hAux x.1 x.2 a rfl).eventually_analyticAt).mono fun w hw z hz =>
      (mvPolynomial_eval_mem2 (directionalKernelAlgebra w z) Φ fun x => ⟨(hw x).differentiableAt, congrFun (congrFun hz x.1) x.2⟩).2)
  rintro _ ⟨p, hp, rfl⟩
  refine sub_eq_zero.1 ((congrArg (· - _) (congrFun hF p).symm).trans (hModelInput G d _ h S Γ hCastVal conn
    (fun p => F p - (baseForm p.2.1).det ^ (2 * k) * eval (fun x => (1 : MatrixFamily G ℂ) x.1 x.2) Φ)
    (fun p hp => ((hAnalytic p hp).1.sub (((hAnalytic p hp).2.pow _).mul analyticAt_const)).restrictScalars)
    ⟨a, fun w => (s w, fun x => castIntegralMatrix w x.1 x.2),
      hs.continuousAt.prodMk (continuousAt_pi.2 fun x => (hg x.1 x.2 a rfl).continuousAt),
      (hD.and key).mono fun w hw => ⟨hw.1.1, ?_⟩⟩ p hp))
  have h1 := hw.2
  beta_reduce at h1 ⊢
  rw [e, ← ha, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hDetAux)] at h1
  rw [← h1, pow_mul, mul_left_comm, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 hw.1.2), one_pow, mul_one, sub_self]

def principalBlockLinearMap2 (g r : ℕ) : MatrixFamily (g + r) ℂ →ₗ[ℂ] MatrixFamily g ℂ where
  toFun := castBlock
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem principal_block_one : castBlock (1 : MatrixFamily (g + r) ℂ) = 1 :=
  submatrix_one _ (Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩)

theorem log_derivative_upper_from_inputs_proof : LogDerivativeUpperFromInputs := by
  intro u1 hInput m1 g r d _ _ 𝔫 c a hc h1 hU A hA
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ (MatrixFamily (g + r) ℂ), ∀ A, A ∈ W ↔ IsInfinitesimallySymplectic A ∧ (∀ j, A *ᵥ low ℂ g j = 0) ∧
      (∀ z : MatrixFamily g ℚ, (∀ b ∈ 𝔫, z * b = b * z) → castBlock A ∈ matrixCentralizer3 (MixedShimura2.toC z)) ∧
      ∀ b ∈ MixedShimura2.degreeBlock 𝔫, castBlock A * b - b * castBlock A ∈ MixedShimura2.degreeBlock 𝔫 :=
    ⟨infSymplecticSubmodule _ ℂ ⊓ ((⨅ j, LinearMap.ker ((mulVecBilin ℂ ℂ).flip (low ℂ g j))) ⊓
      ((⨅ (z : MatrixFamily g ℚ) (_ : ∀ b ∈ 𝔫, z * b = b * z), matrixCentralizer3 (MixedShimura2.toC z)) ⊓
        ⨅ b ∈ MixedShimura2.degreeBlock 𝔫, (MixedShimura2.degreeBlock 𝔫).comap (LinearMap.mulRight ℂ b - LinearMap.mulLeft ℂ b)).comap (principalBlockLinearMap2 g r)),
      fun A => by simp only [Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap]; rfl⟩
  have hEntryDiff : ∀ {m n : Type} {f : (d → ℂ) → Matrix m n ℂ}, matrixAnalyticOn ℂ f {a} → ∀ i j, DifferentiableAt ℂ (fun y => f y i j) a :=
    fun h i j => (h i j a rfl).differentiableAt
  have ac : ∀ {m n : Type} (x : Matrix m n ℂ), matrixAnalyticOn ℂ (fun _ : d → ℂ => x) {a} := fun _ _ _ => analyticOnNhd_const
  have hConstDeriv : ∀ {m n : Type} (x : Matrix m n ℂ) z, hNoPrimeFactor ℂ (fun _ : d → ℂ => x) a z = 0 := fun x z => by
    ext i j; simp [hNoPrimeFactor]
  have hD : ∀ z, hNoPrimeFactor ℂ c a z ∈ W := fun z => by
    refine (hW _).2 ⟨?_, fun j => ?_, fun y hy => ?_, fun b hb => ?_⟩
    · have t1 : matrixAnalyticOn ℂ (fun y => (c y)ᵀ) {a} := fun i j => hc j i
      obtain ⟨t2, hEstimate13⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t1 (ac (J (Fin (g + r)) ℂ))
      obtain ⟨zilber_pink_of_orthogonal_to_both, all_statements_of_orthogonal_to_both⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t2 hc
      have both_finiteness_of_orthogonality := matrixDeriv_mem_of_eventually_sub_mem ⊥ (hEntryDiff zilber_pink_of_orthogonal_to_both) (J (Fin (g + r)) ℂ)
        (hU.mono fun w hw => sub_eq_zero.2 (SymplecticGroup.mem_iff'.1 hw.1)) z
      rw [all_statements_of_orthogonal_to_both a rfl, hEstimate13 a rfl, hConstDeriv, h1, Matrix.mul_zero, add_zero, Matrix.mul_one, transpose_one, Matrix.one_mul] at both_finiteness_of_orthogonality
      exact both_finiteness_of_orthogonality
    · have t1 : ∀ᶠ w in 𝓝 a, c w (.inl (Fin.natAdd g j)) (.inl (Fin.natAdd g j)) ≠ -1 :=
        (hc _ _ a rfl).continuousAt.eventually_ne (by rw [h1, one_apply_eq]; norm_num)
      refine matrixDeriv_mem_of_eventually_sub_mem (LinearMap.ker ((mulVecBilin ℂ ℂ).flip (low ℂ g j))) (hEntryDiff hc) 1 ((hU.and t1).mono fun w hw => ?_) z
      change (c w - 1) *ᵥ low ℂ g j = 0
      rw [sub_mulVec, one_mulVec, sub_eq_zero]
      refine (hw.1.2.1 j).resolve_right fun h => hw.2 ?_
      simpa [low] using congrFun h (.inl (Fin.natAdd g j))
    · exact matrixDeriv_mem_of_eventually_sub_mem ((matrixCentralizer3 (MixedShimura2.toC y)).comap (principalBlockLinearMap2 g r)) (hEntryDiff hc) 0 (hU.mono fun w hw => by
        rw [sub_zero]; exact mem_matrix_centralizer_iff.2 (hw.2.2.1 y hy).symm) z
    · have t0 : castBlock (c a) = 1 := by rw [h1, principal_block_one]
      have t1 : matrixAnalyticOn ℂ (fun y => castBlock (c y)) {a} := fun i j => hc _ _
      have hDetNe : (castBlock (c a)).det ≠ 0 := by rw [t0, det_one]; exact one_ne_zero
      obtain ⟨t2, hEstimate13⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t1 (ac b)
      obtain ⟨zilber_pink_of_orthogonal_to_both, all_statements_of_orthogonal_to_both⟩ := (u1 ℂ _ {a}).1 _ _ _ _ _ t2 (((u1 ℂ _ {a}).2.2 _ _ t1).2.2 (by rintro _ rfl; exact hDetNe))
      have both_finiteness_of_orthogonality := matrixDeriv_mem_of_eventually_sub_mem (MixedShimura2.degreeBlock 𝔫) (hEntryDiff zilber_pink_of_orthogonal_to_both) 0 (hU.mono fun w hw => by rw [sub_zero]; exact hw.2.2.2 b hb) z
      rw [all_statements_of_orthogonal_to_both a rfl, hEstimate13 a rfl, (hInput ℂ _ _ _ a z t1 hDetNe).1, hConstDeriv, t0, inv_one, Matrix.mul_zero, add_zero, Matrix.mul_one,
        Matrix.mul_one, Matrix.one_mul,  Matrix.one_mul, Matrix.mul_neg, ← sub_eq_add_neg] at both_finiteness_of_orthogonality
      exact both_finiteness_of_orthogonality
  obtain ⟨k1_2, k2, hWSpec, hWLast⟩ := (hW A).1 ((Submodule.span_le (p := W)).2 (by
    rintro _ ⟨i, rfl⟩
    simpa only [logDeriv2, h1, inv_one, Matrix.mul_one, SetLike.mem_coe] using hD (Pi.single i 1)) hA)
  obtain ⟨x, v, S, s1, s2, rfl⟩ := ((m1 g r).2.1 ℂ A 0).1 ⟨k1_2, fun j => by rw [k2, neg_zero, zero_smul]⟩
  rw [principal_block_lie_block m1] at hWSpec hWLast
  exact ⟨x, v, S, s1, s2, rfl, fun z hz => (mem_matrix_centralizer_iff.1 (hWSpec z hz)).symm, hWLast⟩

end MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties
