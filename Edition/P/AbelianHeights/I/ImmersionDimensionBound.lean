/- Reading edition
Proves that an immersion of a finite-dimensional space into a presented prime zero locus,
avoiding the discriminant, has dimension at most the presentation degree.
-/

module
public import P.AbelianHeights.G.GenericLinearProjectionCriteria
public import P.AbelianHeights.G.GenericLocusDenseInVariety
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial Filter Topology

private theorem contDiff_eval_mvPolynomial2 {σ : Type} [Fintype σ] {n : WithTop ℕ∞}
    (p : MvPolynomial σ ℂ) : ContDiff ℂ n (fun x : σ → ℂ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private theorem nested_eval_eq_sum_range {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) :
    nestedEval F s y = ∑ i ∈ Finset.range (F.natDegree + 1), eval s (F.coeff i) * y ^ i := by
  unfold nestedEval
  rw [Polynomial.eval_eq_sum_range' (Polynomial.natDegree_map_le.trans_lt (Nat.lt_succ_self _))]
  simp [Polynomial.coeff_map]

private theorem cont_diff_nested_eval {d : ℕ} {n : WithTop ℕ∞}
    (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ n (fun p : (Fin d → ℂ) × ℂ => nestedEval F p.1 p.2) := by
  simp_rw [nested_eval_eq_sum_range]
  exact ContDiff.sum fun i _ => ((contDiff_eval_mvPolynomial2 _).comp contDiff_fst).mul (contDiff_snd.pow i)

private theorem fderiv_chartPairEval_vertical {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y t : ℂ) :
    fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => nestedEval F p.1 p.2) (s, y) (0, t) =
      t * (F.map (MvPolynomial.eval s)).derivative.eval y := by
  have hF : HasFDerivAt (fun p : (Fin d → ℂ) × ℂ => nestedEval F p.1 p.2)
      (fderiv ℂ (fun p : (Fin d → ℂ) × ℂ => nestedEval F p.1 p.2) (s, y)) (s, y) :=
    ((cont_diff_nested_eval (n := 1) F).differentiable one_ne_zero _).hasFDerivAt
  have hl : HasDerivAt (fun z : ℂ => (s, z)) ((0 : Fin d → ℂ), (1 : ℂ)) y :=
    (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
  have h2 : HasDerivAt ((fun p : (Fin d → ℂ) × ℂ => nestedEval F p.1 p.2) ∘ fun z => (s, z))
      ((F.map (MvPolynomial.eval s)).derivative.eval y) y := by
    simpa only [Function.comp_def, nestedEval] using
      Polynomial.hasDerivAt (F.map (MvPolynomial.eval s)) y
  have h1 := (hF.comp_hasDerivAt y hl).unique h2
  have ht : ((0 : Fin d → ℂ), t) = t • ((0 : Fin d → ℂ), (1 : ℂ)) := by simp
  rw [ht, map_smul, smul_eq_mul, h1]

private theorem finrank_le_of_immersion_into_zero_locus {ι : Type} [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} (𝒢 : PrimitiveElementPresentation ι d) (hpres : 𝒢.IsGenericProjection P h)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → ι → ℂ) (V : Set E) (w₀ : E) (hV : IsOpen V) (hw₀ : w₀ ∈ V)
    (hΦ : ContDiffOn ℂ 1 Φ V) (hinj : Function.Injective (fderiv ℂ Φ w₀))
    (hDataZ : ∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) (hdisc : eval (𝒢.coordProjection2 (Φ w₀)) 𝒢.additional_joint_input_proof ≠ 0) :
    Module.finrank ℂ E ≤ d := by
  obtain ⟨-, -, -, -, -, hF, hnum, -, hsep⟩ := hpres
  have hVn : V ∈ 𝓝 w₀ := hV.mem_nhds hw₀
  have hCoordsContDiff : ContDiff ℂ 1 𝒢.coordProjection2 := contDiff_pi.2 fun j => contDiff_eval_mvPolynomial2 (𝒢.coord j)
  have hSepContDiff : ContDiff ℂ 1 (fun x : ι → ℂ => eval x 𝒢.sep) := contDiff_eval_mvPolynomial2 _
  have hPhiContDiffAt : ContDiffAt ℂ 1 Φ w₀ := hΦ.contDiffAt hVn
  have hPhiHasFDerivAt : HasFDerivAt Φ (fderiv ℂ Φ w₀) w₀ := (hPhiContDiffAt.differentiableAt one_ne_zero).hasFDerivAt
  set Φ' := fderiv ℂ Φ w₀
  set c : E → Fin d → ℂ := fun w => 𝒢.coordProjection2 (Φ w)
  set σ : E → ℂ := fun w => eval (Φ w) 𝒢.sep
  set s₀ := 𝒢.coordProjection2 (Φ w₀)
  set y₀ := eval (Φ w₀) 𝒢.sep
  have hc' : HasFDerivAt c ((fderiv ℂ 𝒢.coordProjection2 (Φ w₀)).comp Φ') w₀ :=
    ((hCoordsContDiff.differentiable one_ne_zero _).hasFDerivAt).comp w₀ hPhiHasFDerivAt
  set c' := (fderiv ℂ 𝒢.coordProjection2 (Φ w₀)).comp Φ'
  have hσ' : HasFDerivAt σ ((fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ') w₀ :=
    ((hSepContDiff.differentiable one_ne_zero _).hasFDerivAt).comp w₀ hPhiHasFDerivAt
  set σ' := (fderiv ℂ (fun x : ι → ℂ => eval x 𝒢.sep) (Φ w₀)).comp Φ'
  have hgd : HasFDerivAt (fun w => (c w, σ w)) (c'.prod σ') w₀ := hc'.prodMk hσ'
  have hCPrimeInjective : Function.Injective c' := by
    rw [injective_iff_map_eq_zero]
    intro v hCPrimeVZero
    set G := fun p : (Fin d → ℂ) × ℂ => nestedEval 𝒢.eqn p.1 p.2 with hGEq2
    have hG : HasFDerivAt G (fderiv ℂ G (s₀, y₀)) (s₀, y₀) :=
      ((cont_diff_nested_eval (n := 1) 𝒢.eqn).differentiable one_ne_zero _).hasFDerivAt
    have h1 := hG.comp w₀ hgd
    have h0 : HasFDerivAt (G ∘ fun w => (c w, σ w)) (0 : E →L[ℂ] ℂ) w₀ :=
      (hasFDerivAt_const (0 : ℂ) w₀).congr_of_eventuallyEq
        (eventually_of_mem hVn fun w hw => hF _ (hDataZ w hw))
    have h2 := congrArg (fun L : E →L[ℂ] ℂ => L v) (h1.unique h0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hCPrimeVZero,
      zero_apply] at h2
    rw [hGEq2, fderiv_chartPairEval_vertical] at h2
    have hEqnDerivativeNeZero : (𝒢.eqn.map (MvPolynomial.eval s₀)).derivative.eval y₀ ≠ 0 :=
      (hsep _ hdisc).eval₂_derivative_ne_zero (RingHom.id ℂ) (hF _ (hDataZ w₀ hw₀))
    have hSigmaPrimeVZero : σ' v = 0 := (mul_eq_zero.1 h2).resolve_right hEqnDerivativeNeZero
    apply hinj
    rw [map_zero]
    funext i
    set numeratorEval := fun p : (Fin d → ℂ) × ℂ => nestedEval (𝒢.polys i) p.1 p.2
    have hNumeratorHasFDerivAt : HasFDerivAt numeratorEval (fderiv ℂ numeratorEval (s₀, y₀)) (s₀, y₀) :=
      ((cont_diff_nested_eval (n := 1) (𝒢.polys i)).differentiable one_ne_zero _).hasFDerivAt
    have hR := hNumeratorHasFDerivAt.comp w₀ hgd
    have hD : HasFDerivAt (fun w => eval (c w) 𝒢.additional_joint_input_proof)
        ((fderiv ℂ (fun s : Fin d → ℂ => eval s 𝒢.additional_joint_input_proof) s₀).comp c') w₀ :=
      (((contDiff_eval_mvPolynomial2 (n := 1) 𝒢.additional_joint_input_proof).differentiable one_ne_zero _).hasFDerivAt).comp
        w₀ hc'
    have hL := hD.mul (hasFDerivAt_pi'.1 hPhiHasFDerivAt i)
    have heq : (fun w => eval (c w) 𝒢.additional_joint_input_proof * Φ w i) =ᶠ[𝓝 w₀] fun w => numeratorEval (c w, σ w) := by
      filter_upwards [hD.continuousAt.eventually_ne hdisc, hVn] with w hDNe5 hwV
      exact (hnum _ (hDataZ w hwV) hDNe5).2 i
    have h3 := congrArg (fun L : E →L[ℂ] ℂ => L v) ((hL.congr_of_eventuallyEq heq.symm).unique hR)
    simp only [add_apply, smul_apply, Prod.mk_zero_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, hCPrimeVZero, hSigmaPrimeVZero, map_zero, smul_eq_mul, mul_zero,
      add_zero] at h3
    simpa using (mul_eq_zero.1 h3).resolve_left hdisc
  simpa using LinearMap.finrank_le_finrank_of_injective (f := (c' : E →ₗ[ℂ] Fin d → ℂ)) hCPrimeInjective

public theorem immersion_dimension_bound : LocalParametrizationDimensionBound := by
  intro ι _ P h d 𝒢 hP hpres E _ _ _ Φ V w₀ hV hw₀ hΦ hinj hDataZ hcov
  have hfc : ContinuousOn (fderiv ℂ Φ) V := hΦ.continuousOn_fderiv_of_isOpen hV le_rfl
  have hU : V ∩ {w | Function.Injective (fderiv ℂ Φ w)} ∈ 𝓝 w₀ :=
    inter_mem (hV.mem_nhds hw₀) ((hfc.continuousAt (hV.mem_nhds hw₀)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds hinj))
  obtain ⟨O, hO, hsub⟩ := hcov _ hU
  obtain ⟨x, hXMemNhd, hXMemSet, hxd⟩ := mem_closure_iff_nhds.1
    (generic_locus_dense ι P h d 𝒢 hP hpres (hDataZ w₀ hw₀)) O hO
  obtain ⟨w, ⟨hwV, hWCondition⟩, rfl⟩ := hsub ⟨hXMemSet, hXMemNhd⟩
  exact finrank_le_of_immersion_into_zero_locus 𝒢 hpres Φ V w hV hwV hΦ hWCondition hDataZ hxd

end ArithmeticCore.AbelianHeights2
