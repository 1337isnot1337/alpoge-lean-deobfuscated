/- Reading edition
Computes second and exponential moments of centered real Gaussians and shows that every
real linear combination of jointly Gaussian variables is centered Gaussian with variance
given by the covariance quadratic form.
-/

module
public import P.Auxiliary.B.BivariateMgfGaussianPairs
public import P.Auxiliary.S.StandardGaussianMomentFormulas
@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.CenteredGaussianCombinations

theorem integral_sq_gaussianReal_zero (v : ℝ≥0) : ∫ t, t ^ 2 ∂gaussianReal 0 v = v := by
  have e := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral aemeasurable_id', integral_id_gaussianReal] at e
  simpa using e
theorem gaussianReal_eq_map_mul (σ : ℝ) :
    gaussianReal 0 (σ ^ 2).toNNReal = (gaussianReal 0 1).map (σ * ·) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  simp [sq_nonneg]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
section One
variable {X : Ω → ℝ} {v : ℝ≥0} (hX : Measurable X) (h : μ.map X = gaussianReal 0 v)
include hX h
theorem mem_lp_two : MemLp X 2 μ := by
  have e := memLp_id_gaussianReal' (μ := 0) (v := v) 2 ENNReal.ofNat_ne_top
  rw [← h, memLp_map_measure_iff (by fun_prop) hX.aemeasurable] at e
  exact e
theorem integral_sq_eq_variance : ∫ ω, X ω ^ 2 ∂μ = v := by
  rw [← integral_sq_gaussianReal_zero, ← h, integral_map hX.aemeasurable (by fun_prop)]
theorem integrable_exp_mul2 (t : ℝ) : Integrable (fun ω => Real.exp (t * X ω)) μ := by
  have e := integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
  rw [← h, integrable_map_measure (by fun_prop) hX.aemeasurable] at e
  exact e
theorem integral_exp_eq_exp_second_moment : ∫ ω, Real.exp (X ω) ∂μ = Real.exp ((∫ ω, X ω ^ 2 ∂μ) / 2) := by
  have e := integral_map (μ := μ) hX.aemeasurable (f := Real.exp) (by fun_prop)
  rw [h] at e
  rw [CenteredGaussianCombinations.integral_sq_eq_variance hX h, ← e]
  simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) 1
end One
theorem integral_sq_sum_mul {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (h : ∀ i, MemLp (X i) 2 μ)
    (c : ι → ℝ) :
    ∫ ω, (∑ i, c i * X i ω) ^ 2 ∂μ = ∑ i, ∑ k, c i * c k * ∫ ω, X i ω * X k ω ∂μ := by
  have int : ∀ i k, Integrable (fun ω => c i * X i ω * (c k * X k ω)) μ :=
    fun i k => ((h i).const_mul (c i)).integrable_mul ((h k).const_mul (c k))
  simp_rw [sq, Finset.sum_mul_sum, ← integral_const_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => int i k]
  refine Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun k _ => int i k).trans ?_
  exact Finset.sum_congr rfl fun k _ => by congr 1; funext ω; ring

theorem gaussian_pair_of_nonneg_coeffs (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (h : ∀ a b : ℝ≥0, ∃ v : ℝ≥0, ν.map (fun p => (a : ℝ) * p.1 + b * p.2) = gaussianReal 0 v)
    (s t : ℝ) :
    ∃ v : ℝ≥0, ν.map (fun p => s * p.1 + t * p.2) = gaussianReal 0 v := by
  have hMeasurableLin : ∀ a b : ℝ, Measurable fun p : ℝ × ℝ => a * p.1 + b * p.2 := fun a b => by fun_prop
  have law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∃ v : ℝ≥0, ν.map (fun p => a * p.1 + b * p.2) = gaussianReal 0 v := fun a b ha hb => by
    simpa [ha, hb] using h a.toNNReal b.toNNReal
  have all : HasAllExponentialMoments ν := all_exp_moments_of_marginals
    (fun τ => (law 1 0 zero_le_one le_rfl).elim fun _ hWitness => by
      simpa using CenteredGaussianCombinations.integrable_exp_mul2 (hMeasurableLin 1 0) hWitness τ)
    (fun τ => (law 0 1 le_rfl zero_le_one).elim fun _ hWitness => by
      simpa using CenteredGaussianCombinations.integrable_exp_mul2 (hMeasurableLin 0 1) hWitness τ)
  have mem : ∀ i : Fin 2, MemLp (![Prod.fst, Prod.snd] i : ℝ × ℝ → ℝ) 2 ν := by
    intro i
    fin_cases i
    · simpa using (law 1 0 zero_le_one le_rfl).elim fun _ hWitness => CenteredGaussianCombinations.mem_lp_two (hMeasurableLin 1 0) hWitness
    · simpa using (law 0 1 le_rfl zero_le_one).elim fun _ hWitness => CenteredGaussianCombinations.mem_lp_two (hMeasurableLin 0 1) hWitness
  have hIntegralSqEq : ∀ a b : ℝ, ∫ p, (a * p.1 + b * p.2) ^ 2 ∂ν = a * a * ∫ p, p.1 * p.1 ∂ν
      + a * b * ∫ p, p.1 * p.2 ∂ν + (b * a * ∫ p, p.2 * p.1 ∂ν + b * b * ∫ p, p.2 * p.2 ∂ν) :=
    fun a b => by simpa [Fin.sum_univ_two] using integral_sq_sum_mul mem ![a, b]
  have hExpIntegralEq : ∀ a > 0, ∀ b > 0,
      bivariateMgf ν a b = Real.exp ((∫ p, (a * p.1 + b * p.2) ^ 2 ∂ν) / 2) := fun a ha b hb =>
    (law a b ha.le hb.le).elim fun _ hWitness => CenteredGaussianCombinations.integral_exp_eq_exp_second_moment (hMeasurableLin a b) hWitness
  have paired_results_of_combined_input : ∀ a b, bivariateMgf ν a b = Real.exp ((∫ p, (a * p.1 + b * p.2) ^ 2 ∂ν) / 2) := by
    intro a b
    have hEventuallyOneAddMulPos : ∀ u : ℝ, ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < 1 + τ * u := fun u =>
      (by fun_prop : Continuous fun τ : ℝ => 1 + τ * u).continuousAt.eventually
        (lt_mem_nhds (by simp))
    have eq := (all.analytic_bivariate_mgf_along_line (a - 1) (b - 1)).eq_of_eventuallyEq
      (fun τ _ => by simp only [hIntegralSqEq]; fun_prop) (z₀ := 0)
      (((hEventuallyOneAddMulPos (a - 1)).and (hEventuallyOneAddMulPos (b - 1))).mono fun τ hτ => hExpIntegralEq _ hτ.1 _ hτ.2)
    simpa using congrFun eq 1
  refine ⟨(∫ p, (s * p.1 + t * p.2) ^ 2 ∂ν).toNNReal, ?_⟩
  have e := map_eq_of_mgf_eq (μ' := gaussianReal 0 (∫ p, (s * p.1 + t * p.2) ^ 2 ∂ν).toNNReal)
    (hMeasurableLin s t) measurable_id (fun τ => by simpa only [mul_add, mul_assoc] using all (τ * s) (τ * t))
    (funext fun τ => ?_)
  · rwa [Measure.map_id] at e
  have ev := paired_results_of_combined_input (τ * s) (τ * t)
  simp only [bivariateMgf, hIntegralSqEq] at ev
  rw [mgf_id_gaussianReal, Real.coe_toNNReal _ (integral_nonneg fun p => sq_nonneg _), hIntegralSqEq]
  simp only [mgf, mul_add, ← mul_assoc, ev]
  congr 1
  ring

variable [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
  (hX : ∀ i, Measurable (X i))
  (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun ω => ∑ i, (a i : ℝ) * X i ω) = gaussianReal 0 v)
include hX h
theorem exists_gaussian_linear_combination (c : ι → ℝ) :
    ∃ v : ℝ≥0, μ.map (fun ω => ∑ i, c i * X i ω) = gaussianReal 0 v := by
  let P : Ω → ℝ × ℝ := fun ω =>
    (∑ i, ((c i).toNNReal : ℝ) * X i ω, ∑ i, ((-c i).toNNReal : ℝ) * X i ω)
  have hMeasurableP : Measurable P := by fun_prop
  have cone : ∀ a b : ℝ≥0, ∃ v : ℝ≥0,
      (μ.map P).map (fun p => (a : ℝ) * p.1 + b * p.2) = gaussianReal 0 v := fun a b => by
    obtain ⟨v, hWitness⟩ := h fun i => a * (c i).toNNReal + b * (-c i).toNNReal
    refine ⟨v, ?_⟩
    rw [Measure.map_map (by fun_prop) hMeasurableP, ← hWitness]
    congr 1; funext ω
    simp only [Function.comp_apply, P, NNReal.coe_add, NNReal.coe_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, mul_assoc]
  obtain ⟨v, hWitness⟩ := gaussian_pair_of_nonneg_coeffs (μ.map P) cone 1 (-1)
  refine ⟨v, ?_⟩
  rw [← hWitness, Measure.map_map (by fun_prop) hMeasurableP]
  congr 1; funext ω
  simp only [Function.comp_apply, P, one_mul, neg_one_mul, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib, ← sub_mul, Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]
theorem gaussian_of_nonneg_combos (c : ι → ℝ) : μ.map (fun ω => ∑ i, c i * X i ω) =
    gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ ω, X i ω * X k ω ∂μ).toNNReal := by
  classical
  have mem : ∀ i, MemLp (X i) 2 μ := fun i => by
    obtain ⟨w, hw⟩ := exists_gaussian_linear_combination hX h (Pi.single i 1)
    simpa [Pi.single_apply] using CenteredGaussianCombinations.mem_lp_two (by fun_prop) hw
  obtain ⟨v, hWitness⟩ := exists_gaussian_linear_combination hX h c
  rw [hWitness, ← integral_sq_sum_mul mem, CenteredGaussianCombinations.integral_sq_eq_variance (by fun_prop) hWitness, Real.toNNReal_coe]
end AuxiliaryTheory.CoordinateModels.CenteredGaussianCombinations
