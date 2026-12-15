/- Reading edition
Upgrades a weaker condition on a family of prime weights to the uniform shifted prime-sum
bound for exponent δ in (0, 1/2], assuming a normalization formula on the weights.
-/

module

public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import P.ZeroEstimates.K.KernelDifferenceEstimates

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology NumberField

theorem primeSumBound_of_weakBound {Γ : Type*} [Fintype Γ] {sh : Γ → ℕ → ℝ} (hShValid : isShareSystem sh)
    {𝒬 : Set ℕ} {δ : ℝ} (hδ : 0 < δ) (hOneLePairDegree : δ ≤ 1 / 2) (h : shareTruncatedKernelBound sh 𝒬 δ) :
    shareKernelBound sh 𝒬 δ := by
  obtain ⟨h0, h1, -⟩ := hShValid
  have hShareLeOne : ∀ c p, sh c p ≤ 1 := fun c p =>
    (Finset.single_le_sum (fun c' _ => h0 c' p) (Finset.mem_univ c)).trans (h1 p)
  have hLogFourNonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨A, hA, hB⟩ := h
  refine ⟨A, hA, fun B => ?_⟩
  obtain ⟨C, hC⟩ := hB B
  refine ⟨C + 36 * Real.log 4, ?_⟩
  have hε : ∀ᶠ x : ℝ in atTop, x ^ (-δ) ≤ 1 / 2 :=
    (tendsto_rpow_neg_atTop hδ).eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hC, hε, eventually_ge_atTop (2 : ℝ)] with x hCx hInvLeEps hx2 q hq hqBound11 hqProp2 c S hS
  obtain ⟨Z, hZSpec, x', hXPrimeScale, hXBound, hInd⟩ := hCx q hq hqBound11 hqProp2 c
  set ε := x ^ (-δ) with hDeltaDef4
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hx0.le _
  have hxq : x ≤ (q : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 hA
    rw [Real.rpow_one] at this
    linarith
  set X := (q : ℝ) * x with hX
  have hX1 : x ≤ X := by nlinarith
  have hOneLeQMul : 1 ≤ (q : ℝ) * (1 - ε) := by nlinarith
  have hXLeXPrime : x ≤ x' := by
    calc x ≤ x * ((q : ℝ) * (1 - ε)) := le_mul_of_one_le_right hx0.le hOneLeQMul
      _ = X * (1 - ε) := by rw [hX]; ring
      _ ≤ x' := hXPrimeScale
  have hOneLeXp : 1 ≤ x' := hx1.trans hXLeXPrime
  have hXPrimePos : 0 < x' := by linarith
  have hXPos : 0 < X := by linarith
  have hOneLeZ : 1 ≤ Z := by nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊Z⌋₊)]
  set S₁ := S.filter (fun p => p ≤ ⌊Z⌋₊) with hS1Def
  set S₂ := S.filter (fun p => ¬ p ≤ ⌊Z⌋₊) with hS2Def
  have hS₁ : ∀ p ∈ S₁, p.Prime := fun p hp => hS p (Finset.mem_filter.1 hp).1
  have hS₂ : ∀ p ∈ S₂, p.Prime := fun p hp => hS p (Finset.mem_filter.1 hp).1
  have hLargePrimeSumLe : ∑ p ∈ S₂, sh c p * Real.log p *
      (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (X / p) / X) ≤
      12 * Real.log 4 * X / Z := by
    calc ∑ p ∈ S₂, sh c p * Real.log p *
          (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (X / p) / X)
        ≤ ∑ p ∈ S₂, Real.log p *
          (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (X / p) / X) :=
          Finset.sum_le_sum fun p hp => by
            have hd := quartic_kernel_div_sub_nonneg hx1 hX1
              (p := (p : ℝ)) (by exact_mod_cast (hS₂ p hp).pos)
            rw [mul_assoc]
            exact mul_le_of_le_one_left (mul_nonneg (Real.log_natCast_nonneg p) hd) (hShareLeOne c p)
      _ = ∫ v in Set.Ioi (Real.log x),
          (weightedKernel (Real.log x) v - weightedKernel (Real.log X) v) * logWeightedRampSum S₂ v :=
          weighted_kernel_diff_sum_eq_integral (fun p hp => (hS₂ p hp).pos) hx1 hX1
      _ ≤ 12 * Real.log 4 * X / Z :=
          integral_kernel_diff_mul_le_div hx1 hX1 hOneLeZ (log_excess_sum_nonneg S₂)
            (fun v => (log_excess_sum_le_prime_sum hS₂ v).trans (prime_log_sum_exp_le_log_four_mul_exp v)) fun v hv => by
              unfold logWeightedRampSum
              refine Finset.sum_eq_zero fun p hp => ?_
              have hZLtP : Z < p := Nat.lt_of_floor_lt (not_le.1 (Finset.mem_filter.1 hp).2)
              have hlt : Real.log Z < Real.log p := Real.log_lt_log (by linarith) hZLtP
              rw [max_eq_right (by linarith), mul_zero]
  have hsplit : ∀ p ∈ S₁, sh c p * Real.log p *
      (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (X / p) / X) =
      sh c p * Real.log p *
        (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') +
      sh c p * Real.log p *
        (quarticKernelIntegral (x' / p) / x' - quarticKernelIntegral (X / p) / X) :=
    fun _ _ => by ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hSmallSum2 : ∑ p ∈ S₁, sh c p * Real.log p *
      (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh c p * Real.log p *
        (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p hp _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_Iic]
      exact ⟨(Finset.mem_filter.1 hp).2, hS₁ p hp⟩
    · have hp := (Finset.mem_filter.1 hp).2
      exact mul_nonneg (mul_nonneg (h0 c p) (Real.log_natCast_nonneg p))
        (quartic_kernel_div_sub_nonneg hx1 hXLeXPrime (by exact_mod_cast hp.pos))
  have hSmallSumX : ∑ p ∈ S₁, sh c p * Real.log p *
      (quarticKernelIntegral (x' / p) / x' - quarticKernelIntegral (X / p) / X) ≤
      12 * Real.log 4 * (X - x') / x' := by
    calc ∑ p ∈ S₁, sh c p * Real.log p *
          (quarticKernelIntegral (x' / p) / x' - quarticKernelIntegral (X / p) / X)
        ≤ ∑ p ∈ S₁, Real.log p *
          (quarticKernelIntegral (x' / p) / x' - quarticKernelIntegral (X / p) / X) :=
          Finset.sum_le_sum fun p hp => by
            have hd := quartic_kernel_div_sub_nonneg hOneLeXp hXBound
              (p := (p : ℝ)) (by exact_mod_cast (hS₁ p hp).pos)
            rw [mul_assoc]
            exact mul_le_of_le_one_left (mul_nonneg (Real.log_natCast_nonneg p) hd) (hShareLeOne c p)
      _ = ∫ v in Set.Ioi (Real.log x'),
          (weightedKernel (Real.log x') v - weightedKernel (Real.log X) v) * logWeightedRampSum S₁ v :=
          weighted_kernel_diff_sum_eq_integral (fun p hp => (hS₁ p hp).pos) hOneLeXp hXBound
      _ ≤ 12 * Real.log 4 * (X - x') / x' :=
          kernel_integral_sub_le hOneLeXp hXBound (log_excess_sum_nonneg S₁)
            fun v => (log_excess_sum_le_prime_sum hS₁ v).trans (prime_log_sum_exp_le_log_four_mul_exp v)
  have hInvLeEps : x⁻¹ ≤ ε := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hXDivZBound : 12 * Real.log 4 * X / Z ≤ 12 * Real.log 4 * ε := by
    have hXZ : X ≤ ε * Z := by
      calc X = x⁻¹ * (X * x) := by field_simp
        _ ≤ x⁻¹ * X ^ 2 := by
            gcongr
            nlinarith
        _ ≤ ε * Z := mul_le_mul hInvLeEps hZSpec (sq_nonneg _) hε0
    rw [mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by linarith)]
    exact hXZ
  have hGapDivXPrimeBound : 12 * Real.log 4 * (X - x') / x' ≤ 24 * Real.log 4 * ε := by
    rw [div_le_iff₀ hXPrimePos]
    have h2 : X - x' ≤ 2 * ε * x' := by nlinarith
    nlinarith
  have hEpsilonDistrib : (C + 36 * Real.log 4) * ε = C * ε + 36 * Real.log 4 * ε := by ring
  linarith

end ZeroEstimates
