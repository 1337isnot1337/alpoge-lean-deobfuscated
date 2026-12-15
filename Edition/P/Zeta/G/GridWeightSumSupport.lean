/- Reading edition
Shows grid weight sums are measurable and vanish outside the shell supports, shell right
endpoints lie in their shells, and bundles window hypotheses into bounded shift and prime
size facts.
-/

module

public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.GridWeightSumFacts
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

theorem grid_intervals_disjoint (g : ExtendedGridPoint) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.schemeTensor i) (g.schemeTensor j) := by
  have key : ∀ {a b : ℕ}, a < b → Disjoint (g.schemeTensor a) (g.schemeTensor b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro μ ha hb
    have h1 : μ ≤ g.β * Real.exp ((a + 1) * g.η) := ha.2
    have h2 : g.β * Real.exp (b * g.η) < μ := hb.1
    have h3 : ((a : ℝ) + 1) * g.η ≤ b * g.η := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.etaPos.le
    have h4 : g.β * Real.exp ((a + 1) * g.η) ≤ g.β * Real.exp (b * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) g.betaPos.le
    linarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact key h
  · exact (key h).symm

theorem grid_value_le_of_forall_le (g : ExtendedGridPoint) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) (μ : ℝ) : gridWeightSum g f μ ≤ n := by
  classical
  unfold gridWeightSum
  by_cases h : ∃ i ∈ Finset.range g.K, μ ∈ g.schemeTensor i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi fun j _ hji => if_neg fun hjEq =>
      Set.disjoint_left.1 (grid_intervals_disjoint g hji) hjEq hμ]
    rw [if_pos hμ]
    exact hf i
  · push_neg at h
    rw [Finset.sum_eq_zero fun i hi => if_neg (h i hi)]
    exact Nat.zero_le n

theorem measurable_gridWeightSum2 (g : ExtendedGridPoint) (f : ℕ → ℕ) : Measurable (gridWeightSum g f) := by
  unfold gridWeightSum
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (by exact measurableSet_Ioc) measurable_const measurable_const

theorem gridWeightSum_eq_zero_off (g : ExtendedGridPoint) {f : ℕ → ℕ} {U : Set ℝ} (ht : ∀ i, f i ≠ 0 → g.schemeTensor i ⊆ U) {μ : ℝ}
    (hμ : μ ∉ U) : gridWeightSum g f μ = 0 := by
  classical
  unfold gridWeightSum
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hMuCell : μ ∈ g.schemeTensor i
  · rw [if_pos hMuCell]
    by_contra hfi
    exact hμ (ht i hfi hMuCell)
  · exact if_neg hMuCell

theorem right_endpoint_mem_shell (g : ExtendedGridPoint) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.schemeTensor i := by
  refine ⟨?_, le_rfl⟩
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) g.betaPos
  nlinarith [g.etaPos]

theorem window_hypotheses_bundle (hField4 : ZeroEstimates.StandardWindowConventions) {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} (hc : 2 ≤ c) (hW : GridParameters c sc g sc.T)
    {Θ : ℝ} {r : ℕ}
    (hrAux4 : (r : ℝ) ≤ Θ) (hThetaLeT : Θ ≤ sc.T) (hYNormBound : sc.n * Real.log sc.Y ≤ Θ) {ϖ : ℝ≥0} {i₀ : ℕ}
    (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K) (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)))
    {f : ℕ → ℕ} (hf : ∀ i, f i ≤ sc.n)
    (ht : ∀ i, f i ≠ 0 → i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) :
    (sc.n : ℝ) ≤ Θ ∧ 0 < ϖ ∧ ∀ P ∈ sc.ω.S, r < (P : ℕ) ∧ IsSaturated2.AdmissibleBandProfile P sc.n ϖ (gridWeightSum g f) ∧
      ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + ⌈Real.log 2 / g.η⌉₊ := by
  obtain ⟨_, hExpLe, hBetaT, hlo, _, hScaleSpec, hThin, _⟩ := hW
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hBetaPos := g.betaPos
  have hEtaPos := g.etaPos
  have hTSqLeTPow : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT hc
  have hβ : sc.T ^ 2 ≤ g.β := hTSqLeTPow.trans hBetaT
  have hTSqGe : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hOneLeBeta : (1 : ℝ) ≤ g.β := by linarith
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hBetaTSqLeLo : (g.β * sc.T) ^ 2 ≤ sc.lo := (pow_le_pow_right₀ hOneLeBetaMulT hc).trans hlo
  have hx : (10000 : ℝ) ≤ g.β * sc.T := by
    have : g.β ≤ g.β * sc.T := le_mul_of_one_le_right hBetaPos.le hOneLeT
    linarith
  have hxx : g.β * sc.T ≤ (g.β * sc.T) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by linarith) hOneLeBetaMulT
  have hTLeBetaT : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hOneLeBeta
  have hLoLtPrime : ∀ P ∈ sc.ω.S, sc.lo < ((P : ℕ) : ℝ) := by
    intro P hP
    have h1 : ⌊sc.lo⌋₊ < (P : ℕ) := (hThin P hP).1
    have h2 : ((⌊sc.lo⌋₊ : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [← hScaleSpec] at h2
  have hS : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.weightSum3
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := hS
  have hY : sc.lo < sc.Y := (hLoLtPrime P₀ hP₀).trans_le (sc.bounded2 P₀ hP₀).2
  have hOneLeLogY : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hn : (sc.n : ℝ) ≤ Θ := by
    have h0 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hOneLeLogY h0
    linarith
  have hOneLeExp : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have hVarpiPos : (0 : ℝ) < ϖ := by rw [hϖ]; positivity
  have hi0LeK : i₀ ≤ g.K := le_trans (Nat.le_add_right _ _) hK
  have hExpLeT : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 ?_) hExpLe
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi0LeK) hEtaPos.le
  have hSupport : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + ⌈Real.log 2 / g.η⌉₊ := by
    intro i hfi
    have hmem := (ht i hfi).2 (right_endpoint_mem_shell g i)
    rw [hϖ] at hmem
    obtain ⟨hi0LeI, hiLtEnd⟩ := hmem
    have hsplit : Real.exp ((i + 1) * g.η) = Real.exp (((i : ℝ) + 1 - i₀) * g.η) * Real.exp (i₀ * g.η) := by
      rw [← Real.exp_add]
      ring_nf
    have hExpPos : 0 < Real.exp (i₀ * g.η) := Real.exp_pos _
    have hBetaExpPos : 0 < g.β * Real.exp (i₀ * g.η) := mul_pos hBetaPos hExpPos
    constructor
    · by_contra hlt
      push_neg at hlt
      have h1 : ((i : ℝ) + 1 - i₀) * g.η ≤ 0 := by
        have : (i : ℝ) + 1 ≤ i₀ := by exact_mod_cast hlt
        nlinarith
      have h2 : Real.exp (((i : ℝ) + 1 - i₀) * g.η) ≤ 1 := Real.exp_le_one_iff.2 h1
      rw [hsplit] at hi0LeI
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hExpPos.le) hBetaPos.le
      linarith
    · rw [hsplit] at hiLtEnd
      have h1 : Real.exp (((i : ℝ) + 1 - i₀) * g.η) < 2 := by
        by_contra hSumLe23
        push_neg at hSumLe23
        have := mul_le_mul_of_nonneg_right hSumLe23 hBetaExpPos.le
        linarith
      have h2 : ((i : ℝ) + 1 - i₀) * g.η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 h1
      have h3 : (i : ℝ) + 1 - i₀ < Real.log 2 / g.η := (lt_div_iff₀ hEtaPos).2 h2
      have h4 : (i : ℝ) + 1 < i₀ + (⌈Real.log 2 / g.η⌉₊ : ℕ) := by
        have := Nat.le_ceil (Real.log 2 / g.η)
        linarith
      have h5 : i + 1 < i₀ + ⌈Real.log 2 / g.η⌉₊ := by exact_mod_cast h4
      omega
  have hIoo : ∀ P ∈ sc.ω.S, Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) ⊆ Set.Ioo 1 ((P : ℕ) : ℝ) := by
    intro P hP μ hμ
    rw [hϖ] at hμ
    have hP := hLoLtPrime P hP
    constructor
    · have : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right hBetaPos.le hOneLeExp
      linarith [hμ.1]
    · have h1 := mul_le_mul_of_nonneg_left hExpLeT hBetaPos.le
      have h2 : 8 / 5 * (g.β * sc.T) < (g.β * sc.T) ^ 2 := by nlinarith
      linarith [hμ.2]
  refine ⟨hn, hVarpiPos, fun P hP => ⟨?_, ?_, hSupport⟩⟩
  · have h1 : ((r : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by linarith [hLoLtPrime P hP]
    exact_mod_cast h1
  · exact
      { measurable := measurable_gridWeightSum2 g f
        le := grid_value_le_of_forall_le g hf
        hSupport28 := fun μ hμ => gridWeightSum_eq_zero_off g (fun i hfi => (ht i hfi).2) hμ
        intervalSubset := by
          rw [hField4.1 P]
          exact hIoo P hP }

end ZetaTheory.Full2.GridWeightSumFacts
