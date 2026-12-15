/- Reading edition
Compares scaled box budgets with level profiles and their block Gram values, then reverses
an approximation between saturated and cone evaluations with error √(4δ√Gram).
-/

module

public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
import P.Zeta.A.ApproximateOrderFromGramDeficit
import P.Zeta.S.ShiftedProfilesAndInterpolationBounds
import P.Zeta.T.TieredWeightDecreasingProfiles
import P.Zeta.P.PascalShiftMatrixAlgebra
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.P.ProjectivePairProfileConeProperties
import P.ZeroEstimates.G.GeometricGridRectangleIntegrals

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Full2.BudgetGramSwap

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

private theorem scaledBoxBudget_eq_on_low {r m k n i₀ kl logTwoSteps : ℕ} {g : ExtendedGridPoint} {f : ℕ → ℕ} (hFLe6 : ∀ μ, gridWeightSum g f μ ≤ n)
    (hSupportWindow : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + logTwoSteps) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ)
    (hij : (i : ℕ) + j < gridWeightSum g f μ) :
    scaledBandProfile r m k n g i₀ kl logTwoSteps i j μ = IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f) i j μ := by
  classical
  have hpos : gridWeightSum g f μ ≠ 0 := by omega
  obtain ⟨t, _, hft2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  have hμt : μ ∈ g.schemeTensor t := by
    by_contra hc
    exact hft2 (if_neg hc)
  have hft : f t ≠ 0 := by
    intro hc
    exact hft2 (by simp [hc])
  obtain ⟨htFirst, htSecond⟩ := hSupportWindow t hft
  have hjn : j < n := lt_of_le_of_lt (Nat.le_add_left _ _) (lt_of_lt_of_le hij (hFLe6 μ))
  have hnt : BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), i) j μ = ((m - (i : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) := by
    unfold BlockIndex3.tieredWeight
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_Ico.2 ⟨by omega, htSecond⟩)]
    · simp [if_pos htFirst, Set.indicator_of_mem hμt]
    · intro t' _ ht'
      have hno : μ ∉ g.schemeTensor t' := fun hc => Set.disjoint_left.1 (ExtendedGridPoint.grid_intervals_disjoint g ht') hc hμt
      simp [hno]
  simp only [scaledBandProfile, IsSaturated2.totalDegreeCutoffMonomialTable, if_pos hjn, if_pos hij, hnt]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp
  · have h5 : (5 * (m : ℝ≥0)) ≠ 0 := by positivity
    have hc : (5 * (m : ℝ≥0)) * (((m - (i : ℕ) - j : ℕ) : ℝ≥0) / (5 * m)) = ((m - (i : ℕ) - j : ℕ) : ℝ≥0) := by
      field_simp
    rw [hc, Nat.cast_add]

private theorem levelProfile_le_budget {r m k n i₀ kl logTwoSteps : ℕ} {g : ExtendedGridPoint} {f : ℕ → ℕ} (hFLe6 : ∀ μ, gridWeightSum g f μ ≤ n)
    (hSupportWindow : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + logTwoSteps) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ) :
    IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f) i j μ ≤ scaledBandProfile r m k n g i₀ kl logTwoSteps i j μ := by
  by_cases hij : (i : ℕ) + j < gridWeightSum g f μ
  · exact (scaledBoxBudget_eq_on_low hFLe6 hSupportWindow i j μ hij).ge
  · simp only [IsSaturated2.totalDegreeCutoffMonomialTable, if_neg hij]
    positivity

private theorem blockMinGram_budget_eq {p : ℕ} [Fact p.Prime] {r m k n i₀ kl logTwoSteps : ℕ} {g : ExtendedGridPoint} {f : ℕ → ℕ}
    (hFLe6 : ∀ μ, gridWeightSum g f μ ≤ n) (hSupportWindow : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + logTwoSteps) (i : Fin (m + 1)) :
    ZeroEstimates.Cone.blockMinGram p n (scaledBandProfile r m k n g i₀ kl logTwoSteps i) (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f) i) =
      ZeroEstimates.Cone.blockMinGram p n (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f) i) (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f) i) := by
  unfold ZeroEstimates.Cone.blockMinGram
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [AuxiliaryTheory.CoordinateModels.logInner]
  congr 1
  funext μ
  by_cases hij : (i : ℕ) + j < gridWeightSum g f μ
  · rw [show ZeroEstimates.cut2 p (scaledBandProfile r m k n g i₀ kl logTwoSteps i j) μ = ZeroEstimates.cut2 p (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f) i j) μ by
      unfold ZeroEstimates.cut2 Set.indicator
      rw [scaledBoxBudget_eq_on_low hFLe6 hSupportWindow i j μ hij]]
  · have h0 : ZeroEstimates.cut2 p (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f) i j) μ = 0 := by
      simp [ZeroEstimates.cut2, Set.indicator_apply, IsSaturated2.totalDegreeCutoffMonomialTable, hij]
    simp [h0]

theorem approx_swap_via_gram {w : ZeroEstimates.Setup2} {n : ℕ} {ϖ : ℝ≥0} {g : ExtendedGridPoint} {f : ℕ → ℕ} {r m k i₀ kl logTwoSteps : ℕ}
    (hMKLe : m + k = r) (hrn : r ≤ n) {P : Nat.Primes} [Fact (P : ℕ).Prime] (h7 : 7 ≤ (P : ℕ)) (hn : 1 ≤ n)
    (hϖ : 0 < ϖ) (hB : IsSaturated2.AdmissibleBandProfile P n ϖ (gridWeightSum g f)) (hSupportWindow : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + logTwoSteps)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ApproxLe δ (IsSaturated2.normalizedThreePointFibreInterp (w.sys P h7) n ϖ m k (gridWeightSum g f))
      (ZeroEstimates.Cone.coneSum2 (w.sys P h7) n (scaledBandProfile r m k n g i₀ kl logTwoSteps))) :
    ApproxLe (√(4 * δ * √(tableGram P n (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f)) (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f)))))
      (ZeroEstimates.Cone.coneSum2 (w.sys P h7) n (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f))) (IsSaturated2.normalizedThreePointFibreInterp (w.sys P h7) n ϖ m k (gridWeightSum g f)) := by
  classical
  have hW : ZeroEstimates.StandardWindowConventions := w.uniform_zilber_pink_of_reduction
  have hmn : m ≤ n := by omega
  have hFLe6 : ∀ μ, gridWeightSum g f μ ≤ n := hB.le
  have ha : ∀ i, ZeroEstimates.IsDecreasingProfile n (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f) i) := IsSaturated2.decreasingTable_levelTable hB
  have hb : ∀ i, ZeroEstimates.IsDecreasingProfile n (scaledBandProfile r m k n g i₀ kl logTwoSteps i) := fun i => by
    have hsplit : scaledBandProfile r m k n g i₀ kl logTwoSteps i = ((5 * r - k : ℕ) : ℝ≥0) • ZeroEstimates.Cone.prefixProfile n 1 +
        (5 * m : ℝ≥0) • BlockIndex3.tieredWeight g (κ := 1) i₀ kl logTwoSteps ((0 : Fin 1), i) := by
      funext j μ
      simp only [scaledBandProfile, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZeroEstimates.Cone.prefixProfile]
      split_ifs <;> simp
    rw [hsplit]
    exact ZeroEstimates.Cone.SaturatedFiltration.isDecreasingProfile_add (ConeApproximationAssembly.isDecreasingProfile_smul3 (ConeApproximationAssembly.isDecreasingProfile_truncatedRamp n) _)
      (ConeApproximationAssembly.isDecreasingProfile_smul3 (ConeApproximationAssembly.isDecreasingProfile_tieredWeight g hmn i₀ kl logTwoSteps _) _)
  have he : ∀ E : SampleDomain → Fin (m + 1) → ZMod ((P : ℕ) ^ n), Uniform2 E →
      pairing2 (ZeroEstimates.Cone.coneSum2 (w.sys P h7) n (scaledBandProfile r m k n g i₀ kl logTwoSteps) E)
               (ZeroEstimates.Cone.coneSum2 (w.sys P h7) n (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f)) E) -
        pairing2 (IsSaturated2.normalizedThreePointFibreInterp (w.sys P h7) n ϖ m k (gridWeightSum g f) E)
          (ZeroEstimates.Cone.coneSum2 (w.sys P h7) n (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f)) E) ≤ 0 := by
    intro E hE
    rw [ZeroEstimates.Cone.gram_cone_sum_eq_block_sum (w.sys P h7) hb ha hE]
    have h1 := IsSaturated2.table_gram_le_interp_gram (w.sys P h7) hW h7 hn hϖ hB hMKLe hE
    have h2 : finiteShellPoint (w.sys P h7) n (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f)) E 0 =
        ZeroEstimates.Cone.coneSum2 (w.sys P h7) n (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f)) E := by
      unfold finiteShellPoint
      congr 1
      funext ω
      simp [binomialMatrix, pascalShiftMatrix_zero]
    rw [h2] at h1
    have h3 : ∑ α, ZeroEstimates.Cone.blockMinGram P n (scaledBandProfile r m k n g i₀ kl logTwoSteps α) (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f) α) =
        tableGram P n (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f)) (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f)) := by
      unfold tableGram
      exact Finset.sum_congr rfl fun α _ => blockMinGram_budget_eq hFLe6 hSupportWindow α
    rw [h3]
    linarith
  have key := IsSaturated2.approx_le_of_gram_deficit (w.sys P h7) hW ha hb (fun i j μ _ => levelProfile_le_budget hFLe6 hSupportWindow i j μ)
    (IsSaturated2.three_point_interp_equivariant (w.sys P h7) hW h7 hn hϖ hB) hδ h he
  have hfin : (2 : ℝ) * 0 + 4 * δ * √(∑ α, ZeroEstimates.Cone.blockMinGram P n (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f) α)
      (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f) α)) = 4 * δ * √(tableGram P n (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f)) (IsSaturated2.totalDegreeCutoffMonomialTable r m k (gridWeightSum g f))) := by
    simp only [tableGram, mul_zero, zero_add]
  rwa [hfin] at key

end ZetaTheory.Full2.BudgetGramSwap
