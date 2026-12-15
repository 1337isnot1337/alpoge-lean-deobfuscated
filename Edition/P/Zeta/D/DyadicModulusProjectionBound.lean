/- Reading edition
Assuming band and perturbation hypotheses, proves a squared-distance bound C·n/T for
projecting reductions modulo dyadic moduli 2ᵏ in a suitable range.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.D.DigitTruncationGramBound
public import P.ZeroEstimates.V.VanishingWeightGramEstimates
public import P.Zeta.P.PartitionSplittingProjectionBound
public import P.Zeta.F.FullWindowProfileAndFlatTower
public import P.Zeta.D.DyadicLowHighSplit

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem proj_dist_sq_le_of_dyadic_modulus (hH : BandApproximantExists) (hR : PerturbationDistanceBound) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint),
    ScaleConditions2 c sc g → 2 * (1 - 3 / sc.T) ≤ Real.exp (g.K * g.η) →
    Real.exp (g.K * g.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : ℕ, sc.n ≤ k → sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ (2 : ℝ) ^ k →
      (2 : ℝ) ^ k ≤ Real.exp sc.T →
    ∀ (J : w.VanishingWeights sc (2 ^ k)
        (ZeroEstimates.Cone.prefixProfile sc.n fun μ => ∑ i ∈ Finset.range g.K, (g.schemeTensor i).indicator 1 μ))
      (B : SampleDomain → ZMod (2 ^ k)), Uniform2 B →
      dist (stabilizerProj (fun o => ((B o).val : ZMod (2 ^ sc.n)))
          (J.Y B ⊞₂ (sc.T ^ 2).toNNReal • partitionValue w.A.toEquivariantModel fun o => (B o).val / 2 ^ sc.n))
        (partitionValue w.A.toEquivariantModel fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 ≤ C * sc.n / sc.T := by
  obtain ⟨cF, hF⟩ := ZeroEstimates.uniform_bound_of_band_approximant hH hR
  refine ⟨400, max cF 6, ?_⟩
  intro w sc g hApply h3 h1 k hk hKAux hKBound J B hB
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hHarmonicBalanceSix : ScaleConditions2 6 sc g := ScaleConditions2.mono (le_max_right _ _) hApply
  have hApplyCF : ScaleConditions2 cF sc g := ScaleConditions2.mono (le_max_left _ _) hApply
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hELeInvSixth : sc.e ≤ (sc.T ^ 6)⁻¹ := hHarmonicBalanceSix.1.1
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
  set W := w.A.toEquivariantModel with hW
  let q₀ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hQZeroCastEqTwo : ((q₀ : ℕ) : ℝ) = 2 := by show ((2 : ℕ) : ℝ) = 2; norm_num
  have hTSixLeBeta : sc.T ^ 6 ≤ g.β := hHarmonicBalanceSix.2.2.2.1
  have hOneLeBetaT : 1 ≤ g.β * sc.T := by
    have hOneLeTSixth : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have hYNonneg : 0 ≤ sc.Y := by linarith [sc.seven_le_Y]
  have hYBetaProductLe : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k := by
    rw [hQZeroCastEqTwo]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaT
      (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg hYNonneg _)) hKAux
  have hTruncAux := FullWindowProfiles.constantTower_toBoundedStep g sc.n
  have key : ∀ (a : ℕ → ℝ → ℝ≥0), a = ((FullWindowProfiles.constantTower g sc.n).trunc (FullWindowProfiles.constantTower g sc.n).n).toBoundedStep →
      ∀ J' : w.VanishingWeights sc ((q₀ : ℕ) ^ k) a,
        pairing2 (J'.Y B) (partitionValue W fun o => (B o).val / (q₀ : ℕ) ^ sc.n) ≤ 1 / sc.T := by
    intro a ha J'
    subst ha
    exact hF w sc g hApplyCF q₀ (by rw [hQZeroCastEqTwo]; linarith) g.K (FullWindowProfiles.constantTower g sc.n)
      (FullWindowProfiles.constantTower_depth_le g sc.n) (by rw [hQZeroCastEqTwo]; exact h1) k sc.n (FullWindowProfiles.constantTower_depth_le g sc.n) hk
      hYBetaProductLe (by rw [hQZeroCastEqTwo]; exact hKBound) J' B hB
  have hDivPartitionInnerLe : pairing2 (J.Y B) (partitionValue W fun o => (B o).val / 2 ^ sc.n) ≤ 1 / sc.T :=
    key (FullWindowProfiles.fullWindowProfile g sc.n) hTruncAux.symm J
  have hu := DyadicSplit.nondegenerate_split_family hk hB
  have hPartitionAux := DyadicSplit.partition_element_split_dyadic W hk B
  have hF0 := ZeroEstimates.partition_digit_quotient_eq W hk B
  have hρ : 0 < (sc.T ^ 2).toNNReal := Real.toNNReal_pos.2 (by positivity)
  have hInnerEstimate := PartitionSplitting.dist_proj_sq_le_gram (W := W) hu (J.Y B) hρ
  rw [hPartitionAux, Real.coe_toNNReal _ (by positivity)] at hInnerEstimate
  rw [hF0]
  refine hInnerEstimate.trans ?_
  rw [← hF0]
  have hA := (nondegenerate_pair_iff.1 hu).1
  have hModPartitionNormSq : norm2 (partitionValue W fun o => ((B o).val : ZMod (2 ^ sc.n))) ^ 2 = sc.n * Real.log 2 := by
    rw [normFromZero_partitionElement_sq hA.1, hA.H, ZMod.card, Nat.cast_pow, Real.log_pow]
    push_cast; ring
  have hg2 := Setup2.VanishingWeights.normSq_sub_crossEnergy_le w J hB
  have hip := Setup2.VanishingWeights.gram_partition_near_totalWeight w J hB
  have e1 := FullWindowProfiles.crossEnergy_fullWindowProfile g sc.n
  have e2 := FullWindowProfiles.totalWeight_fullWindowProfile g sc.n
  erw [e1] at hg2
  erw [e2] at hip
  set M := (g.K : ℝ) * g.η with hM
  have hMNonneg : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) g.etaPos.le
  have hMLeLogTwo : M ≤ Real.log 2 := by
    have h2 : Real.exp M ≤ 2 := le_trans h1 (by
      have : 0 ≤ 1 / sc.T := by positivity
      linarith)
    rw [← Real.log_exp M]
    exact Real.log_le_log (Real.exp_pos _) h2
  have hLogTwoSubLeM : Real.log 2 - 6 / sc.T ≤ M := by
    have hx0 : 0 < 1 - 3 / sc.T := by
      have : 3 / sc.T ≤ 3 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hHundredLeT
      linarith
    have hl := Real.log_le_log (by positivity) h3
    rw [Real.log_exp, Real.log_mul (by norm_num) hx0.ne'] at hl
    have hb := Real.one_sub_inv_le_log_of_pos hx0
    have hinv : (1 - 3 / sc.T)⁻¹ = sc.T / (sc.T - 3) := by
      field_simp
    have hq : sc.T / (sc.T - 3) - 1 ≤ 6 / sc.T := by
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) hTPos]
      nlinarith
    rw [hinv] at hb
    linarith
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  set u := 1 / sc.T with hu'
  have hu0 : 0 ≤ u := by positivity
  have hE : sc.e * sc.T ≤ u := by
    have hOneLeTFourth : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ (by linarith)
    have hETSixthLeOne : sc.e * sc.T ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hELeInvSixth (by positivity : (0 : ℝ) ≤ sc.T ^ 6)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    rw [hu', le_div_iff₀ hTPos]
    nlinarith
  have hULeNU : u ≤ sc.n * u := le_mul_of_one_le_left hu0 hn1
  have hNLogGapLe : (sc.n : ℝ) * (Real.log 2 - M) ≤ sc.n * (6 * u) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hSixDivTEq : 6 / sc.T = 6 * u := by rw [hu']; ring
    linarith [hLogTwoSubLeM, hSixDivTEq]
  set g2 := norm2 (J.Y B) ^ 2 with hG2Def
  have hGTwoUpper : g2 ≤ sc.n * M + 100 * (sc.e * sc.T) := by linarith [(abs_le.1 hg2).2]
  have hInnerLowerBound : sc.n * M - 100 * (sc.e * sc.T) ≤ pairing2 (J.Y B) (partitionValue W B) := by linarith [(abs_le.1 hip).1]
  have hGTwoNonneg : 0 ≤ g2 := by positivity
  have hGTwoLeNSucc : g2 ≤ sc.n + 1 := by
    have : (sc.n : ℝ) * M ≤ sc.n := mul_le_of_le_one_right (by positivity) (hMLeLogTwo.trans hLogTwoLeOne)
    have : 100 * (sc.e * sc.T) ≤ 1 := by
      have : u ≤ 1 / 100 := by rw [hu']; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hHundredLeT
      linarith
    linarith
  have hGTwoDivTSqLe : g2 / sc.T ^ 2 ≤ sc.n * u + u := by
    rw [show (sc.n : ℝ) * u + u = (sc.n + 1) / sc.T by rw [hu']; ring, div_le_div_iff₀ (by positivity) hTPos]
    have hTLeSq : sc.T ≤ sc.T ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    calc g2 * sc.T ≤ (sc.n + 1) * sc.T := mul_le_mul_of_nonneg_right hGTwoLeNSucc hTPos.le
      _ ≤ (sc.n + 1) * sc.T ^ 2 := mul_le_mul_of_nonneg_left hTLeSq (by positivity)
  rw [hModPartitionNormSq]
  have hgoal : ((400 : ℕ) : ℝ) * sc.n / sc.T = 400 * (sc.n * u) := by rw [hu']; push_cast; ring
  rw [hgoal]
  linarith [hDivPartitionInnerLe, hGTwoDivTSqLe, hGTwoUpper, hInnerLowerBound, hNLogGapLe, hE, hULeNU]

end ZetaTheory.Filter
