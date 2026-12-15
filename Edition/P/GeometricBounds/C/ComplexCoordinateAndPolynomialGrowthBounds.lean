/- Reading edition
Establishes estimates for sums of squared coordinate norms, polynomial growth and
nonvanishing loci, countable ball decompositions and the exponential of the logarithmic
weight.
-/

import P.GeometricBounds.A.AnalyticAndAlgebraicEstimateDependencies

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

section Length
variable {ι : Type} [Fintype ι]

theorem sum_norm_sq_nonneg19 (v : ι → ℂ) : 0 ≤ normSq2 v := Finset.sum_nonneg fun _ _ => by positivity

theorem one_le_one_add_sum_norm_sq (v : ι → ℂ) : 1 ≤ 1 + normSq2 v := le_add_of_nonneg_right (sum_norm_sq_nonneg19 v)

theorem one_add_sum_norm_sq_pos (v : ι → ℂ) : 0 < 1 + normSq2 v := one_pos.trans_le (one_le_one_add_sum_norm_sq v)

theorem continuous_sum_norm_sq4 : Continuous (normSq2 : (ι → ℂ) → ℝ) := by
  unfold Hyperbolic2.normSq2
  fun_prop

theorem sum_norm_sq_eq_zero_iff (v : ι → ℂ) : normSq2 v = 0 ↔ v = 0 := by
  unfold Hyperbolic2.normSq2
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity]
  simp [funext_iff]

theorem norm_sq_apply_le_sum_norm_sq (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ normSq2 v :=
  Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem norm_sq_le_sum_norm_sq2 (v : ι → ℂ) : ‖v‖ ^ 2 ≤ normSq2 v := by
  rw [← Real.le_sqrt (norm_nonneg _) (sum_norm_sq_nonneg19 v), pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun i => (Real.le_sqrt (norm_nonneg _) (sum_norm_sq_nonneg19 v)).2 (norm_sq_apply_le_sum_norm_sq v i)

theorem sum_norm_sq_le_card_mul_norm_sq3 (v : ι → ℂ) : normSq2 v ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  have h : ∀ i ∈ Finset.univ, ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := fun i _ => by
    gcongr
    exact norm_le_pi_norm v i
  simpa [Hyperbolic2.normSq2] using Finset.sum_le_card_nsmul _ _ _ h

theorem sum_norm_sq_smul4 (c : ℂ) (v : ι → ℂ) : normSq2 (c • v) = ‖c‖ ^ 2 * normSq2 v := by
  simp [Hyperbolic2.normSq2, mul_pow, Finset.mul_sum]

theorem sum_norm_sq_add_le (v w : ι → ℂ) : normSq2 (v + w) ≤ 2 * normSq2 v + 2 * normSq2 w := by
  simp only [Hyperbolic2.normSq2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖(v + w) i‖ ^ 2 ≤ (‖v i‖ + ‖w i‖) ^ 2 := by
    gcongr
    exact norm_add_le _ _
  nlinarith [sq_nonneg (‖v i‖ - ‖w i‖)]

theorem one_add_sum_norm_sq_le_of_dist_le_one {v w : ι → ℂ} (h : ‖w - v‖ ≤ 1) :
    1 + normSq2 w ≤ (2 * Fintype.card ι + 2) * (1 + normSq2 v) := by
  have h1 := sum_norm_sq_add_le v (w - v)
  have h2 := sum_norm_sq_le_card_mul_norm_sq3 (w - v)
  have h3 : ‖w - v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  have h4 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [add_sub_cancel] at h1
  nlinarith [sum_norm_sq_nonneg19 v, mul_nonneg h4 (sum_norm_sq_nonneg19 v), mul_le_mul_of_nonneg_left h3 h4]

end Length

variable {n : ℕ}

theorem differentiable_mv_polynomial_eval2 (Q : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ξ : ComplexVec n => MvPolynomial.eval ξ Q := by
  simp only [MvPolynomial.eval_eq']
  fun_prop

theorem isOpen_polynomial_nonzero (Q : MvPolynomial (Fin n) ℂ) : IsOpen {ξ : ComplexVec n | MvPolynomial.eval ξ Q ≠ 0} :=
  isOpen_ne_fun (differentiable_mv_polynomial_eval2 Q).continuous continuous_const

theorem exists_eval_ne_zero_of_ne_zero {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) : ∃ ξ : ComplexVec n, MvPolynomial.eval ξ Q ≠ 0 := by
  by_contra! h
  exact hQ (MvPolynomial.funext fun ξ => by simpa using h ξ)

theorem dense_eval_ne_zero {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    Dense {ξ : ComplexVec n | MvPolynomial.eval ξ Q ≠ 0} := by
  obtain ⟨basePoint, h₀⟩ := exists_eval_ne_zero_of_ne_zero hQ
  have ha : AnalyticOnNhd ℂ (fun ξ : ComplexVec n => MvPolynomial.eval ξ Q) univ := AnalyticOnNhd.eval_mvPolynomial Q
  intro ξ
  rw [mem_closure_iff_frequently]
  intro h
  exact h₀ (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ξ)
    (h.mono fun ζ hζ => by simpa using hζ) (mem_univ basePoint))

private theorem exists_polynomial_sqrt_growth_bound (Q : MvPolynomial (Fin n) ℂ) :
    ∃ C > (0 : ℝ), ∀ ξ : ComplexVec n, ‖MvPolynomial.eval ξ Q‖ ≤ C * √(1 + normSq2 ξ) ^ Q.totalDegree := by
  refine ⟨∑ d ∈ Q.support, ‖Q.coeff d‖ + 1, by positivity, fun ξ => ?_⟩
  have h1 : 1 ≤ √(1 + normSq2 ξ) := Real.one_le_sqrt.2 (one_le_one_add_sum_norm_sq ξ)
  have h2 : ∀ i, ‖ξ i‖ ≤ √(1 + normSq2 ξ) := fun i =>
    Real.le_sqrt_of_sq_le (by linarith [norm_sq_apply_le_sum_norm_sq ξ i])
  calc ‖MvPolynomial.eval ξ Q‖ ≤ ∑ d ∈ Q.support, ‖Q.coeff d‖ * √(1 + normSq2 ξ) ^ Q.totalDegree := by
        rw [MvPolynomial.eval_eq]
        refine norm_sum_le_of_le _ fun d hd => ?_
        rw [norm_mul, norm_prod]
        gcongr
        calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ ≤ ∏ i ∈ d.support, √(1 + normSq2 ξ) ^ d i := by
              simp only [norm_pow]
              gcongr with i
              exact h2 i
          _ ≤ _ := by
              rw [Finset.prod_pow_eq_pow_sum]
              exact pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        gcongr
        linarith

theorem exists_pos_norm_eval_le (Q : MvPolynomial (Fin n) ℂ) :
    ∃ C > (0 : ℝ), ∀ ξ : ComplexVec n, ‖MvPolynomial.eval ξ Q‖ ≤ C * (1 + normSq2 ξ) ^ Q.totalDegree := by
  obtain ⟨C, hC, h⟩ := exists_polynomial_sqrt_growth_bound Q
  refine ⟨C, hC, fun ξ => (h ξ).trans ?_⟩
  gcongr
  exact Real.sqrt_le_self_iff.2 (Or.inr (one_le_one_add_sum_norm_sq ξ))

theorem exists_countable_ball_cover_eq {O : Set (ComplexVec n)} (hO : IsOpen O) :
    ∃ (c : ℕ → ComplexVec n) (r : ℕ → ℝ), ⋃ k, ball (c k) (r k) = O := by
  obtain ⟨T, hT, hU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : {z : ComplexVec n × ℝ // ball z.1 z.2 ⊆ O} => ball z.1.1 z.1.2) fun _ => isOpen_ball
  let z₀ : {z : ComplexVec n × ℝ // ball z.1 z.2 ⊆ O} := ⟨(0, 0), by simp⟩
  obtain ⟨e, he⟩ := (hT.insert z₀).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun k => (e k).1.1, fun k => (e k).1.2, subset_antisymm (iUnion_subset fun k => (e k).2) fun ξ hξ => ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO ξ hξ
  have hm : ξ ∈ ⋃ z ∈ T, ball z.1.1 z.1.2 := hU ▸ mem_iUnion.2 ⟨⟨(ξ, r), hb⟩, mem_ball_self hr⟩
  obtain ⟨z, hz, hmMem⟩ := mem_iUnion₂.1 hm
  obtain ⟨k, rfl⟩ : z ∈ range e := he ▸ mem_insert_of_mem _ hz
  exact mem_iUnion.2 ⟨k, hmMem⟩

theorem alpha_nonneg {X : Type} (U : BranchedDomain X n) (x : X) : 0 ≤ U.α x := Real.log_nonneg (one_le_one_add_sum_norm_sq _)

theorem exp_nat_mul_weight {X : Type} (U : BranchedDomain X n) (m : ℕ) (x : X) :
    Real.exp (m * U.α x) = (1 + normSq2 (U.p x)) ^ m := by
  rw [Real.exp_nat_mul, BranchedDomain.α, Real.exp_log (one_add_sum_norm_sq_pos _)]

end ArithmeticCore.MilnorWood2.ChartCover2
