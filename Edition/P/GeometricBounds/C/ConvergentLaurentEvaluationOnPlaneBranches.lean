/- Reading edition
Proves that polynomial evaluations and cross products preserve convergent Laurent series
and commute with punctured-disk evaluation, then combines nonvanishing near zero with area
bounds to establish an analytic branch estimate.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.C.ConsecutivePoleRatioInjectivity
import P.GeometricBounds.L.LaurentDifferentiationAndLeadingLimits
import P.GeometricBounds.L.LaurentSeriesDerivativeProductRule
import P.GeometricBounds.H.HomogeneousEvaluationAndLaurentSupport
import P.GeometricBounds.A.AbsolutelyConvergentLaurentEvaluation
import P.GeometricBounds.A.AnalyticPlaneBranchDifferentialBound

open MvPolynomial Matrix Filter Topology
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights

open ComplexBranchEstimates.ComplexBranchDifferentialBound.LaurentEvaluation

private theorem aeval_mem_convergent_and_eval {k : ℕ} (P : MvPolynomial (Fin k) ℂ) {W : Fin k → ℂ⸨X⸩}
    (hW : ∀ j, W j ∈ convergentLaurentAlgebra) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    aeval W P ∈ convergentLaurentAlgebra ∧ evalAt4 (aeval W P) s = eval (fun j => evalAt4 (W j) s) P := by
  let W' : Fin k → convergentLaurentAlgebra := fun j => ⟨W j, hW j⟩
  have h1 : aeval W P = convergentLaurentAlgebra.val (aeval W' P) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  refine ⟨h1 ▸ (aeval W' P).2, ?_⟩
  rw [h1]
  have h2 := laurent_eval_hom_apply s hs hs1 (aeval W' P)
  have h3 : (fun i => chartEvalAlgHom3 s hs hs1 (W' i)) = fun j => evalAt4 (W j) s :=
    funext fun j => laurent_eval_hom_apply s hs hs1 (W' j)
  rw [Subalgebra.coe_val, ← h2, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, h3, aeval_def,
    Algebra.algebraMap_self]
  rfl

private theorem eventually_eval_ne_zero_of_ne_zero {f : ℂ⸨X⸩} (hf : f ∈ convergentLaurentAlgebra) (hfNe12 : f ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), evalAt4 f s ≠ 0 := by
  have ht := ComplexBranchEstimates.ComplexBranchDifferentialBound.LaurentDifferentiation.tendsto_rescaled_laurent_sum hf f.order
    (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
  have hLeadNeZero2 : f.coeff f.order ≠ 0 := fun h => hfNe12 (HahnSeries.coeff_order_eq_zero.mp h)
  filter_upwards [ht.eventually_ne hLeadNeZero2] with s hs h0
  exact hs (by simp only [evalAt4] at h0; rw [h0, zero_mul])

private theorem exists_small_nonzero_of_eventually {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∃ s, s ≠ 0 ∧ ‖s‖ < 1 ∧ p s := by
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs
    simpa using hs
  obtain ⟨s, hs1, hsProp, hsMem⟩ := (h1.and (h.and self_mem_nhdsWithin)).exists
  exact ⟨s, hsMem, hs1, hsProp⟩

private theorem evalParamsVars_mul {a b : ℂ⸨X⸩} (ha : a ∈ convergentLaurentAlgebra) (hb : b ∈ convergentLaurentAlgebra) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : evalAt4 (a * b) s = evalAt4 a s * evalAt4 b s := by
  have := map_mul (chartEvalAlgHom3 s hs hs1) ⟨a, ha⟩ ⟨b, hb⟩
  rwa [laurent_eval_hom_apply, laurent_eval_hom_apply, laurent_eval_hom_apply] at this

private theorem evalParamsVars_sub {a b : ℂ⸨X⸩} (ha : a ∈ convergentLaurentAlgebra) (hb : b ∈ convergentLaurentAlgebra) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : evalAt4 (a - b) s = evalAt4 a s - evalAt4 b s := by
  have := map_sub (chartEvalAlgHom3 s hs hs1) ⟨a, ha⟩ ⟨b, hb⟩
  rwa [laurent_eval_hom_apply, laurent_eval_hom_apply, laurent_eval_hom_apply] at this

private theorem evalParamsVars_pow {a : ℂ⸨X⸩} (ha : a ∈ convergentLaurentAlgebra) (k : ℕ) {s : ℂ}
    (hs : s ≠ 0) (hs1 : ‖s‖ < 1) : evalAt4 (a ^ k) s = evalAt4 a s ^ k := by
  have := map_pow (chartEvalAlgHom3 s hs hs1) ⟨a, ha⟩ k
  rwa [laurent_eval_hom_apply, laurent_eval_hom_apply] at this

private theorem cross_mem_convergent_and_eval {u v : Fin 3 → ℂ⸨X⸩} (hu : ∀ j, u j ∈ convergentLaurentAlgebra)
    (hWitness : ∀ j, v j ∈ convergentLaurentAlgebra) {s : ℂ} (hs : s ≠ 0) (hs1 : ‖s‖ < 1) :
    (∀ j, (u ⨯₃ v) j ∈ convergentLaurentAlgebra) ∧
      (fun j => evalAt4 ((u ⨯₃ v) j) s) = (fun j => evalAt4 (u j) s) ⨯₃ (fun j => evalAt4 (v j) s) := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp only [cross_apply] <;>
      exact sub_mem (mul_mem (hu _) (hWitness _)) (mul_mem (hu _) (hWitness _))
  · ext j
    fin_cases j <;> simp only [cross_apply] <;>
      simp [evalParamsVars_sub (mul_mem (hu _) (hWitness _)) (mul_mem (hu _) (hWitness _)) hs hs1,
        evalParamsVars_mul (hu _) (hWitness _) hs hs1]

private theorem aeval_eq_eval_complex {k : ℕ} (v : Fin k → ℂ) (p : MvPolynomial (Fin k) ℂ) : aeval v p = eval v p := by
  rw [aeval_def, Algebra.algebraMap_self]; rfl

private theorem eval_convergent_zero (s : ℂ) : evalAt4 0 s = 0 := by simp [evalAt4]

theorem analytic_branch_eval_bound : ComplexBranchBoundReduction := by
  intro _ hCovolumePos δ a n G H H' x X ρ c y z m hδ hG hGProperty hx hSumBound hy hz hyw hzw hc hConstLe hH hHReal hHPrimeNonneg hHPrimeBound2 hPartial
  obtain ⟨hXG, hXZero, hXOrder, hLeadPos, hIdem⟩ := hSumBound
  rcases le_or_gt m 0 with hm | hm
  · have : 0 ≤ ‖x‖ ^ (δ - 3) * ‖ρ.coeff 0‖ := by positivity
    nlinarith
  obtain ⟨e, rfl⟩ : ∃ e, δ = e + 3 := ⟨δ - 3, by omega⟩
  simp only [Nat.add_sub_cancel] at hPartial ⊢
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) Finset.univ_nonempty
  have hxi : ‖x i‖ = ‖x‖ := le_antisymm (norm_le_pi_norm x i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (Finset.mem_univ j))
  have hCoeffNeg : ∀ j, ∀ n < 0, (X j).coeff n = 0 := fun j n hn => (hXZero j).2 n hn
  have hyc : y ∈ convergentLaurentAlgebra := abs_convergent_of_coeff_norm_le_one y hyw
  have hzMem : z ∈ convergentLaurentAlgebra := abs_convergent_of_coeff_norm_le_one z hzw
  set W : Fin 3 → ℂ⸨X⸩ := c • X with hCast2
  have hWMem : ∀ j, W j ∈ convergentLaurentAlgebra := fun j =>
    Algebra.adjoin_le (by rintro _ (rfl | rfl) <;> assumption) (hConstLe j)
  have hDerivMem : ∀ j, LaurentSeries.derivative ℂ (W j) ∈ convergentLaurentAlgebra := fun j => by
    have := hWMem j
    rw [mem_convergent_laurent_iff] at this ⊢
    exact fun s hs hs1 => ComplexBranchEstimates.ComplexBranchDifferentialBound.LaurentDifferentiation.summable_derivative_term_norm this hs hs1
  have hGVanish : aeval W G = 0 := by
    rw [hCast2, ComplexBranchEstimates.ComplexBranchDifferentialBound.Taylor2.aeval_smul_of_homogeneous hG, hXG, mul_zero]
  have hRelEq : y * aeval W H' = z * aeval W H := by
    rw [hCast2, ComplexBranchEstimates.ComplexBranchDifferentialBound.Taylor2.aeval_smul_of_homogeneous hH,
      ComplexBranchEstimates.ComplexBranchDifferentialBound.Taylor2.aeval_smul_of_homogeneous hHReal]
    linear_combination c ^ n * hHPrimeBound2
  have hEvalNe8 : aeval W H' ≠ 0 := by
    rw [hCast2, ComplexBranchEstimates.ComplexBranchDifferentialBound.Taylor2.aeval_smul_of_homogeneous hHReal]
    exact mul_ne_zero (pow_ne_zero _ hc) hHPrimeNonneg
  have hDerivEq5 : (fun j => LaurentSeries.derivative ℂ (W j)) =
      LaurentSeries.derivative ℂ c • X + c • fun j => LaurentSeries.derivative ℂ (X j) := by
    funext j
    simp only [hCast2, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact ComplexBranchEstimates.ComplexBranchDifferentialBound.LaurentDerivativeProduct.derivative_mul4 c (X j)
  have hSubstScale : evalGradient G W = c ^ (e + 2) • evalGradient G X := by
    funext j
    simp only [evalGradient, hCast2, Pi.smul_apply, smul_eq_mul]
    rw [ComplexBranchEstimates.ComplexBranchDifferentialBound.Taylor2.aeval_smul_of_homogeneous (hG.pderiv (i := j))]
    rfl
  have hCrossEq : W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j)) = (c ^ 2 * ρ) • evalGradient G X := by
    rw [hDerivEq5, hCast2]
    simp only [map_add, map_smul, LinearMap.smul_apply, cross_self, hIdem, smul_zero, zero_add,
      smul_smul]
    ring_nf
  set σ : ℂ⸨X⸩ := ρ * X i ^ e with hSigmaDef
  set P : Fin 3 → ℂ⸨X⸩ := fun j =>
    (W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j))) j * W i ^ e with hPEq
  have hPQ : ∀ j, P j = σ * evalGradient G W j := by
    intro j
    show (W ⨯₃ (fun j => LaurentSeries.derivative ℂ (W j))) j * W i ^ e = σ * evalGradient G W j
    rw [hCrossEq, hSubstScale]
    simp only [hCast2, Pi.smul_apply, smul_eq_mul, hSigmaDef]
    ring
  have hσ : σ = aeval ![ρ, X i] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ e : MvPolynomial (Fin 2) ℂ) := by
    simp [hSigmaDef]
  have hPairCoeffNeg : ∀ k : Fin 2, ∀ n < 0, (![ρ, X i] k).coeff n = 0 := by
    intro k n hn
    fin_cases k
    · exact hXOrder n hn
    · exact hCoeffNeg i n hn
  have hSigmaCoeffNeg : ∀ n < 0, σ.coeff n = 0 := fun n hn => by
    rw [hσ]; exact ComplexBranchEstimates.ComplexBranchDifferentialBound.Taylor2.coeff_aeval_eq_zero_of_neg _ _ hPairCoeffNeg hn
  have hCoeffZero : σ.coeff 0 = ρ.coeff 0 * x i ^ e := by
    rw [hσ, ComplexBranchEstimates.ComplexBranchDifferentialBound.Taylor2.coeff_zero_aeval_of_nonnegative_support _ _ hPairCoeffNeg]
    simp [(hXZero i).1]
  have hxNeZero : x i ≠ 0 := by
    intro h0
    apply hx
    have : ‖x‖ = 0 := by rw [← hxi, h0, norm_zero]
    exact norm_eq_zero.mp this
  have hSigmaCoeffNe : σ.coeff 0 ≠ 0 := by
    rw [hCoeffZero]; exact mul_ne_zero hLeadPos.ne_zero (pow_ne_zero _ hxNeZero)
  have hSigmaNeZero : σ ≠ 0 := fun h => hSigmaCoeffNe (by rw [h, HahnSeries.coeff_zero])
  have hSigmaOrder : σ.order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hSigmaCoeffNe) (le_of_not_gt fun h => ?_)
    exact hSigmaNeZero (HahnSeries.coeff_order_eq_zero.mp (hSigmaCoeffNeg _ h))
  have hfx : (fun j => (X j).coeff 0) = x := funext fun j => (hXZero j).1
  have hEvalZero : eval x G = 0 := by
    have := ComplexBranchEstimates.ComplexBranchDifferentialBound.Taylor2.coeff_zero_aeval_of_nonnegative_support G X hCoeffNeg
    rw [hXG, HahnSeries.coeff_zero, hfx] at this
    exact this.symm
  obtain ⟨j, hj⟩ : ∃ j, eval x (pderiv j G) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (hGProperty ℂ (RingHom.id ℂ) x hEvalZero hcon)
  have hPderivCoeffNe : (evalGradient G X j).coeff 0 ≠ 0 := by
    have := ComplexBranchEstimates.ComplexBranchDifferentialBound.Taylor2.coeff_zero_aeval_of_nonnegative_support (pderiv j G) X hCoeffNeg
    rw [hfx] at this
    simp only [evalGradient]
    rw [this]
    exact hj
  have hPderivNeZero : evalGradient G W j ≠ 0 := by
    rw [hSubstScale, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ hc) fun h => hPderivCoeffNe (by rw [h, HahnSeries.coeff_zero])
  have hLeadNeZero : (evalGradient G W j).coeff (evalGradient G W j).order ≠ 0 := fun h =>
    hPderivNeZero (HahnSeries.coeff_order_eq_zero.mp h)
  have hPNeZero : P j ≠ 0 := by rw [hPQ]; exact mul_ne_zero hSigmaNeZero hPderivNeZero
  have hOrderEq : (P j).order = (evalGradient G W j).order := by
    rw [hPQ, HahnSeries.order_mul hSigmaNeZero hPderivNeZero, hSigmaOrder, zero_add]
  have hLeadCoeffEq : (P j).coeff (evalGradient G W j).order = σ.coeff 0 * (evalGradient G W j).coeff (evalGradient G W j).order := by
    have := HahnSeries.coeff_mul_order_add_order σ (evalGradient G W j)
    rw [hSigmaOrder, zero_add, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hSigmaOrder, ← hPQ] at this
    exact this
  have hHalfNeZero : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hHalfNorm : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hConv3 := (cross_mem_convergent_and_eval hWMem hDerivMem hHalfNeZero hHalfNorm).1
  have hPderivMem : ∀ k, evalGradient G W k ∈ convergentLaurentAlgebra := fun k => (aeval_mem_convergent_and_eval (pderiv k G) hWMem hHalfNeZero hHalfNorm).1
  have hPMem : ∀ k, P k ∈ convergentLaurentAlgebra := fun k => mul_mem (hConv3 k) (pow_mem (hWMem i) e)
  set evalAt : ℂ → Fin 3 → ℂ := fun s k => evalAt4 (W k) s with hEvalDef5
  have hHasDeriv : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k, HasDerivAt (fun t => evalAt4 (W k) t)
      (evalAt4 (LaurentSeries.derivative ℂ (W k)) s) s :=
    fun s hs hs1 k => ComplexBranchEstimates.ComplexBranchDifferentialBound.LaurentDifferentiation.has_deriv_at_laurent_sum (hWMem k) hs hs1
  have hderiv : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      deriv evalAt s = fun k => evalAt4 (LaurentSeries.derivative ℂ (W k)) s := by
    intro s hs hs1
    rw [deriv_pi fun k => (hHasDeriv s hs hs1 k).differentiableAt]
    funext k; exact (hHasDeriv s hs hs1 k).deriv
  have hDiffOn4 : DifferentiableOn ℂ evalAt {s | s ≠ 0 ∧ ‖s‖ < 1} := fun s hs =>
    (differentiableAt_pi.2 fun k => (hHasDeriv s hs.1 hs.2 k).differentiableAt).differentiableWithinAt
  have hSubstEval2 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k, evalGradient G (evalAt s) k = evalAt4 (evalGradient G W k) s := by
    intro s hs hs1 k
    show aeval (evalAt s) (pderiv k G) = evalAt4 (aeval W (pderiv k G)) s
    rw [(aeval_mem_convergent_and_eval (pderiv k G) hWMem hs hs1).2]
    exact aeval_eq_eval_complex _ _
  have hPf : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k,
      (evalAt s ⨯₃ deriv evalAt s) k * evalAt s i ^ e = evalAt4 (P k) s := by
    intro s hs hs1 k
    rw [hderiv s hs hs1, ← (cross_mem_convergent_and_eval hWMem hDerivMem hs hs1).2]
    simp only [hPEq]
    rw [evalParamsVars_mul (hConv3 k) (pow_mem (hWMem i) e) hs hs1, evalParamsVars_pow (hWMem i) e hs hs1]
  have hEvalZero20 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → eval (evalAt s) G = 0 := by
    intro s hs hs1
    rw [← (aeval_mem_convergent_and_eval G hWMem hs hs1).2, hGVanish, eval_convergent_zero]
  have hEvalSpec : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ∀ k l,
      (evalAt s ⨯₃ deriv evalAt s) k * evalAt s i ^ (e + 3 - 3) * evalGradient G (evalAt s) l =
        (evalAt s ⨯₃ deriv evalAt s) l * evalAt s i ^ (e + 3 - 3) * evalGradient G (evalAt s) k := by
    intro s hs hs1 k l
    simp only [Nat.add_sub_cancel]
    rw [hPf s hs hs1, hPf s hs hs1, hSubstEval2 s hs hs1, hSubstEval2 s hs hs1,
      ← evalParamsVars_mul (hPMem k) (hPderivMem l) hs hs1, ← evalParamsVars_mul (hPMem l) (hPderivMem k) hs hs1, hPQ, hPQ, mul_right_comm]
  have hlim : Tendsto (fun s => (evalAt s ⨯₃ deriv evalAt s) j * evalAt s i ^ (e + 3 - 3) / evalGradient G (evalAt s) j)
      (𝓝[≠] 0) (𝓝 (σ.coeff 0)) := by
    have hNormLt11 := ComplexBranchEstimates.ComplexBranchDifferentialBound.LaurentDifferentiation.tendsto_rescaled_laurent_sum (hPMem j) (evalGradient G W j).order
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hOrderEq ▸ hn))
    have hCoeffLimit := ComplexBranchEstimates.ComplexBranchDifferentialBound.LaurentDifferentiation.tendsto_rescaled_laurent_sum (hPderivMem j) (evalGradient G W j).order
      (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn)
    have ht := hNormLt11.div hCoeffLimit hLeadNeZero
    rw [hLeadCoeffEq, mul_div_cancel_right₀ _ hLeadNeZero] at ht
    refine ht.congr' ?_
    have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs
      simpa using hs
    filter_upwards [h1, self_mem_nhdsWithin] with s hs1 hs
    simp only [Nat.add_sub_cancel]
    rw [hPf s hs hs1, hSubstEval2 s hs hs1]
    exact mul_div_mul_right _ _ (zpow_ne_zero _ hs)
  have hEvalMem5 : aeval W H' ∈ convergentLaurentAlgebra := (aeval_mem_convergent_and_eval H' hWMem hHalfNeZero hHalfNorm).1
  have hHMem : aeval W H ∈ convergentLaurentAlgebra := (aeval_mem_convergent_and_eval H hWMem hHalfNeZero hHalfNorm).1
  have hDiffOn : DifferentiableOn ℂ (evalAt4 (aeval W H')) {s | s ≠ 0 ∧ ‖s‖ < 1} := fun s hs =>
    (ComplexBranchEstimates.ComplexBranchDifferentialBound.LaurentDifferentiation.has_deriv_at_laurent_sum hEvalMem5 hs.1 hs.2).differentiableAt.differentiableWithinAt
  have hNonzeroAt := exists_small_nonzero_of_eventually (eventually_eval_ne_zero_of_ne_zero hEvalMem5 hEvalNe8)
  have hWNe : W i ≠ 0 := by
    simp only [hCast2, Pi.smul_apply, smul_eq_mul]
    refine mul_ne_zero hc fun h => hxNeZero ?_
    rw [← (hXZero i).1, h, HahnSeries.coeff_zero]
  have hExistsGoodS : ∃ s : ℂ, s ≠ 0 ∧ ‖s‖ < 1 ∧ evalAt s ≠ 0 := by
    obtain ⟨s, hs, hs1, hRouteNeZero⟩ := exists_small_nonzero_of_eventually (eventually_eval_ne_zero_of_ne_zero (hWMem i) hWNe)
    exact ⟨s, hs, hs1, fun h => hRouteNeZero (congrFun h i)⟩
  have hRatioEq5 : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 →
      evalAt4 y s * eval (evalAt s) H' = evalAt4 z s * eval (evalAt s) H := by
    intro s hs hs1
    rw [← (aeval_mem_convergent_and_eval H' hWMem hs hs1).2, ← (aeval_mem_convergent_and_eval H hWMem hs hs1).2,
      ← evalParamsVars_mul hyc hEvalMem5 hs hs1, ← evalParamsVars_mul hzMem hHMem hs hs1, hRelEq]
  have hinj : ∀ s t : ℂ, s ≠ 0 → ‖s‖ < 1 / 20 → t ≠ 0 → ‖t‖ < 1 / 20 →
      evalAt4 (aeval W H') s ≠ 0 → evalAt4 (aeval W H') t ≠ 0 →
      evalAt s ≠ 0 → evalAt t ≠ 0 → evalAt s ⨯₃ evalAt t = 0 → s = t := by
    intro s t hs hSLarge ht hTwentyLeT hNormAux hHeight hWs _ hst
    have hs1 : ‖s‖ < 1 := by linarith
    have hNormLt11 : ‖t‖ < 1 := by linarith
    obtain ⟨τ, hτ⟩ := ComplexBranchEstimates.ComplexBranchDifferentialBound.Taylor2.exists_smul_of_cross_eq_zero hWs hst
    rw [(aeval_mem_convergent_and_eval H' hWMem hs hs1).2] at hNormAux
    rw [(aeval_mem_convergent_and_eval H' hWMem ht hNormLt11).2] at hHeight
    have e1 := hRatioEq5 s hs hs1
    have e2 := hRatioEq5 t ht hNormLt11
    have hHomogEval : ∀ (Q : MvPolynomial (Fin 3) ℂ), Q.IsHomogeneous n →
        eval (evalAt t) Q = τ ^ n * eval (evalAt s) Q := by
      intro Q hQ
      rw [hτ, ← aeval_eq_eval_complex, ← aeval_eq_eval_complex,
        ComplexBranchEstimates.ComplexBranchDifferentialBound.Taylor2.aeval_smul_of_homogeneous hQ]
    rw [hHomogEval H' hHReal, hHomogEval H hH] at e2
    rw [hHomogEval H' hHReal] at hHeight
    have hTauPowNe : τ ^ n ≠ 0 := left_ne_zero_of_mul hHeight
    have hRelEval : evalAt4 y t * eval (evalAt s) H' = evalAt4 z t * eval (evalAt s) H := by
      apply mul_left_cancel₀ hTauPowNe
      linear_combination e2
    refine ComplexBranchEstimates.ComplexBranchDifferentialBound.ConsecutivePoleEstimates.eq_of_consecutive_pole_cross_mul_eq hy.1 hy.2 hz.1 hz.2 hyw hzw
      hs hSLarge ht hTwentyLeT ?_
    apply mul_right_cancel₀ hNormAux
    change evalAt4 y s * evalAt4 z t * _ = evalAt4 y t * evalAt4 z s * _
    linear_combination evalAt4 z t * e1 - evalAt4 z s * hRelEval
  have hb := ComplexBranchEstimates.ComplexBranchDifferentialBound.AnalyticBranchBound.branch_differential_sq_bound (e + 3) hδ G hG hGProperty m hm hPartial evalAt hDiffOn4
    hEvalZero20 hExistsGoodS i (σ.coeff 0) hEvalSpec j hlim (evalAt4 (aeval W H')) hDiffOn hNonzeroAt hinj hCovolumePos
  rw [hCoeffZero, norm_mul, norm_pow, hxi] at hb
  have hpi := Real.pi_gt_three
  have hProdNonneg : 0 ≤ ‖x‖ ^ e * ‖ρ.coeff 0‖ * m := by positivity
  have hSqBound : (‖x‖ ^ e * ‖ρ.coeff 0‖ * m) ^ 2 ≤ 40000 * ((e + 3 : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) * (1 / 20) ^ 2 * (‖ρ.coeff 0‖ * ‖x‖ ^ e) ^ 2 * m ^ 2 ≤
        Real.pi * (1 / 20) ^ 2 * (‖ρ.coeff 0‖ * ‖x‖ ^ e) ^ 2 * m ^ 2 := by
      gcongr
    nlinarith
  have hd : (3 : ℝ) ≤ ((e + 3 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  nlinarith

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
