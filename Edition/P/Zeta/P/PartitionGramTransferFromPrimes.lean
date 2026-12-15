/- Reading edition
Transfers a Gram inequality against a partition from most good primes to the combined
approximant, with an explicit error depending on the number of coordinates.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
public import P.ZeroEstimates.N.NondegenerateModularWitnesses
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.P.PartitionPathApproximationBounds
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.E.EntropyAndCenteredConeSumBounds
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.ZeroEstimates.E.ExplicitApproximationErrorEstimates
public import P.Zeta.A.ApproximantComparisonAcrossPrimes

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.PrimeReductionTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable (w : ZeroEstimates.Setup2) {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem gram_partition_le_of_prime_bounds {sc : InfiniteDepthScaling} {q : σ → ℕ} [∀ α, NeZero (q α)] {s : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.VanishingWeights sc (q α) (s α)) {B : ∀ α, SampleDomain → ZMod (q α)} (hB : Uniform2 fun ω α => B α ω)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) {Γ : Type} {V : SampleDomain → Γ}
    (hV : Loc V) (hHeightLe36 : H V ≤ sc.T) (x : w.A.M.F) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hP : sc.ω.ForMostGoodPrimes (1 / 4) fun P =>
      ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun ω α => E α ω) →
        (∀ α, prob (fun ω => E α ω ≠ project2 _ (lift2 (B α)) ω) ≤ sc.τ) →
        pairing2 (w.A.restrictValue P x) (partitionValue (w.A.res P) V) ≤
          A * pairing2 (coneSum Finset.univ fun α => w.cone2 P sc.n (s α) (E α)) (partitionValue (w.A.res P) V) + δ) :
    pairing2 x (partitionValue w.A.toEquivariantModel V) ≤
      A * pairing2 (w.combinedApproximant J B) (partitionValue w.A.toEquivariantModel V) + δ + 100 * A * sc.e * sc.T * Fintype.card σ := by
  classical
  set N := Fintype.card σ with hNDef5
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have he : 0 < sc.e := sc.tPowInvPos
  have hELeOneDivT : sc.e ≤ 1 / sc.T := sc.power_bound
  have he1 : sc.e ≤ 1 / 100 := hELeOneDivT.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hG : 100 ≤ sc.G := hT.trans hTLeG
  have hSqrtTSq : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have hSqrtTNonneg : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have hOneLeSqrtT : 1 ≤ √sc.T := by nlinarith only [hSqrtTSq, hSqrtTNonneg, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [hOneLeSqrtT, hSqrtTNonneg, hSqrtTSq]
  set f := partitionValue w.A.toEquivariantModel V with hfDef
  have hNormSqEqH : norm2 f ^ 2 = H V := normFromZero_partitionElement_sq hV
  have hNormNonneg : 0 ≤ norm2 f := normOf_nonneg f
  have hNormLeSqrtT : norm2 f ≤ √sc.T := by nlinarith only [hNormSqEqH, hHeightLe36, hSqrtTSq, hNormNonneg, hSqrtTNonneg]
  have hGramLeReducedGram : ∀ (P : Nat.Primes) (a b : w.A.M.F), pairing2 a b ≤ pairing2 (w.A.restrictValue P a) (w.A.restrictValue P b) := by
    intro P a b
    have h1 := dist_sq_eq_norm_sq_sub_inner a b
    have h2 := dist_sq_eq_norm_sq_sub_inner (w.A.restrictValue P a) (w.A.restrictValue P b)
    rw [ArithmeticModel.norm_reduce, ArithmeticModel.norm_reduce] at h2
    have h3 := w.reduceFiltration_dist_le P a b
    have h4 := dist_nonneg (x := w.A.restrictValue P a) (y := w.A.restrictValue P b)
    nlinarith
  have hExistsNondegenerateE : ∀ P ∈ sc.ω.S, ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun ω α => E α ω) ∧
      ∀ α, prob (fun ω => E α ω ≠ project2 _ (lift2 (B α)) ω) ≤ sc.τ := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have hPPowBound : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 hPLeY _
    have hYPowNonneg : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hPPowBound
    have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * q α := fun α => by
      have := (J α).hat
      linarith
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h1 := hle α
      have hQNonneg2 : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
      have hTauBound := sc.tauPos
      have hτ1 : sc.τ ≤ 1 := by
        have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith)
        have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        exact sc.tauBound2.trans (pow_le_one₀ h0 h1)
      have h2 : sc.τ * q α ≤ q α := by nlinarith
      have h3 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ q α := h1.trans h2
      exact_mod_cast h3
    obtain ⟨E, hEProperty2, hEBound15⟩ := exists_reduction_close hB hm
    refine ⟨E, hEProperty2, fun α => (hEBound15 α).trans ?_⟩
    have hQNonneg2 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_le_iff₀ hQNonneg2]
    exact hle α
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have hCombinedEqZero : w.combinedApproximant J B = 0 := by
      unfold Setup2.combinedApproximant coneSum
      simp [Finset.univ_eq_empty]
    obtain ⟨P, hPMem5, hPrimeProperty⟩ := PrimeWeights2.ForMostGoodPrimes.exists sc.ω hP (by norm_num)
    obtain ⟨E, hEProperty2, hEBound15⟩ := hExistsNondegenerateE P hPMem5
    have hBoxSumEqZero : (coneSum Finset.univ fun α => w.cone2 P sc.n (s α) (E α)) = 0 := by
      unfold coneSum
      simp [Finset.univ_eq_empty]
    have h1 := hPrimeProperty E hEProperty2 hEBound15
    rw [hBoxSumEqZero] at h1
    have h2 : pairing2 (0 : (w.A.res P).M.F) (partitionValue (w.A.res P) V) = 0 := by simp
    have h3 : pairing2 (0 : w.A.M.F) f = 0 := by simp
    have h4 : pairing2 x f ≤ pairing2 (w.A.restrictValue P x) (partitionValue (w.A.res P) V) := by
      rw [← reduce_partitionElement P hV]
      exact hGramLeReducedGram P x f
    have hNCastEqZero : (N : ℝ) = 0 := by simp [hNDef5, Fintype.card_eq_zero]
    rw [hCombinedEqZero, h3, hNCastEqZero]
    rw [h2] at h1
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  have hELeNE : sc.e ≤ N * sc.e := le_mul_of_one_le_left he.le hN1
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left hELeOneDivT (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hTenNLeG : 10 * (N : ℝ) ≤ sc.G := hN.trans hTLeG
  have hBNondegenerate : ∀ α, Uniform2 (B α) := nondegenerate_component3 hB
  obtain ⟨hSumSpec, hcomm⟩ := w.weighted_box_sum_path_approx Finset.univ (N := N) le_rfl Fintype.card_pos
    (fun α => (J α).Y (B α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (hBNondegenerate α)) (fun α _ => (J α).approx _ (hBNondegenerate α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he (by linarith) (by positivity) rfl
    (log_scale_cost_le_lambda hG he he1 hN1 hTenNLeG sc.lambdaLe)
  simp only [one_smul] at hSumSpec hcomm
  obtain ⟨combinedBound, hCombinedBoundDef⟩ : ∃ b : ℝ, b = (N : ℝ) * sc.G + 2000 * N * (N * (sc.G + 2)) *
      Real.log (2 * (N * (sc.G + 2)) / sc.e) := ⟨_, rfl⟩
  have hCombinedControl : w.PathApproximation (w.combinedApproximant J B) (2 * (N * (sc.G + 2))) combinedBound (20 * N * sc.e) := by
    rw [hCombinedBoundDef]
    exact hSumSpec
  obtain ⟨normBound, hBf⟩ : ∃ b : ℝ, b = 2000 * (√sc.T + 1) := ⟨_, rfl⟩
  have hf : w.PathApproximation f (10 * √sc.T ^ 2 / sc.e) normBound sc.e := by
    rw [hBf]
    exact pathApprox_partitionElement w hV hOneLeSqrtT he (by linarith) (by rw [hSqrtTSq]; exact hHeightLe36)
  have hCombinedNormLe : norm2 (w.combinedApproximant J B) ≤ 2 * N * √sc.T := by
    have h1 := ZeroEstimates.PrimeDivisors.norm_finsetBoxSum_le Finset.univ fun α => (J α).Y (B α)
    have h2 : ∑ α ∈ Finset.univ, norm2 ((J α).Y (B α)) ≤ ∑ _α ∈ Finset.univ, 2 * √sc.T :=
      Finset.sum_le_sum fun α _ => (J α).norm_le_of_boundedBy w (hBNondegenerate α)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNDef5] at h2
    have h3 : norm2 (w.combinedApproximant J B) = norm2 (coneSum Finset.univ fun α => (J α).Y (B α)) := rfl
    linarith
  obtain ⟨u, huDef⟩ : ∃ u, u = sc.G / sc.e := ⟨_, rfl⟩
  have hUMulEEqG : u * sc.e = sc.G := by rw [huDef, div_mul_cancel₀ _ he.ne']
  have hu : 10 ^ 4 ≤ u := by rw [huDef, le_div_iff₀ he]; linarith only [he1, hG]
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hΛ : u ^ 20 ≤ sc.ω.Λ := by rw [huDef]; exact sc.lambdaLe
  have hHundredGLeU : 100 * sc.G ≤ u := by nlinarith [hUMulEEqG, he1, hu0]
  have hu2 : 10 ^ 8 ≤ u ^ 2 := by nlinarith [hu]
  have hNMulGAddTwoLeGSq : (N : ℝ) * (sc.G + 2) ≤ sc.G * sc.G := by
    have h1 := mul_le_mul (show (N : ℝ) ≤ sc.G / 10 by linarith) (show sc.G + 2 ≤ 2 * sc.G by linarith)
      (by linarith) (by linarith)
    have h2 := mul_self_nonneg sc.G
    linarith
  have hGMulGLeUSq : sc.G * sc.G ≤ u ^ 2 := by
    have hGLeU : sc.G ≤ u := by linarith
    have h1 := mul_le_mul hGLeU hGLeU (by linarith) (by linarith)
    nlinarith only [h1]
  have hNMulGAddTwoLeUSq : (N : ℝ) * (sc.G + 2) ≤ u ^ 2 := hNMulGAddTwoLeGSq.trans hGMulGLeUSq
  obtain ⟨scale, hSp⟩ : ∃ S : ℝ, S = 3 * u ^ 2 := ⟨_, rfl⟩
  obtain ⟨delta, hDeltaDef⟩ : ∃ d : ℝ, d = sc.e / 100 := ⟨_, rfl⟩
  have hDeltaPos : 0 < delta := by rw [hDeltaDef]; positivity
  have hS1 : 2 * (N * (sc.G + 2)) + 2 * delta ≤ scale := by rw [hSp, hDeltaDef]; linarith
  have hTenSqrtTSqDivELeTenU : 10 * √sc.T ^ 2 / sc.e ≤ 10 * u := by
    rw [hSqrtTSq, huDef, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hTLeG he.le) (by norm_num)
  have hS2 : 10 * √sc.T ^ 2 / sc.e + 2 * delta ≤ scale := by
    have h1 := mul_le_mul_of_nonneg_left hu hu0.le
    have h2 : u * u = u ^ 2 := by ring
    rw [hSp, hDeltaDef]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hrp⟩ := w.exists_box_sum_approx hCombinedControl hf hDeltaPos hS1 hS2
  obtain ⟨K, hKDef⟩ : ∃ K : ℝ, K = sc.e / (8 * scale) := ⟨_, rfl⟩
  have hScalePos : 0 < scale := by rw [hSp]; positivity
  have hK : 0 < K := by rw [hKDef]; positivity
  have hEightScaleKEqE : 8 * scale * K = sc.e := by rw [hKDef]; field_simp
  have hRatioLeTenth : (combinedBound + normBound + 2000 * scale * (2 * scale / delta)) / (K * sc.ω.Λ) ≤ 1 / 10 := by
    have hpos : 0 < 2 * (N * (sc.G + 2)) / sc.e := by positivity
    have hLogLeSubOne := Real.log_le_sub_one_of_pos hpos
    have hLogRatioNonneg : 0 ≤ Real.log (2 * (N * (sc.G + 2)) / sc.e) :=
      Real.log_nonneg (by
        have h1 := mul_le_mul hN1 hG (by norm_num) (by linarith)
        rw [le_div_iff₀ he]; linarith)
    have hUCubeEEqUSqG : u ^ 3 * sc.e = u ^ 2 * sc.G := by rw [← hUMulEEqG]; ring
    have hA : 2 * (N * (sc.G + 2)) / sc.e ≤ 2 * u ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg u)
      rw [div_le_iff₀ he]; linarith
    have hNLeU : (N : ℝ) ≤ u := by linarith
    have hB1 : 2000 * N * (N * (sc.G + 2)) * Real.log (2 * (N * (sc.G + 2)) / sc.e) ≤
        2000 * u * u ^ 2 * (2 * u ^ 3) := by
      have a1 : 2000 * (N : ℝ) ≤ 2000 * u := by linarith
      have a2 : 2000 * (N : ℝ) * (N * (sc.G + 2)) ≤ 2000 * u * u ^ 2 :=
        mul_le_mul a1 hNMulGAddTwoLeUSq (by positivity) (by positivity)
      exact mul_le_mul a2 (by linarith) hLogRatioNonneg (by positivity)
    have hNGLeUSq : (N : ℝ) * sc.G ≤ u ^ 2 := by
      have h0 : (0 : ℝ) ≤ N := by positivity
      linarith
    have hCombinedBoundLe : combinedBound ≤ u ^ 2 + 4000 * u ^ 6 := by
      rw [hCombinedBoundDef]
      have : 2000 * u * u ^ 2 * (2 * u ^ 3) = 4000 * u ^ 6 := by ring
      linarith
    have hNormBoundLe : normBound ≤ 4000 * u := by rw [hBf]; linarith
    have hq3 : 2 * scale / delta ≤ 600 * u ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg u)
      rw [div_le_iff₀ hDeltaPos, hSp, hDeltaDef]; linarith
    have hScaleTermLeUFifth : 2000 * scale * (2 * scale / delta) ≤ 3600000 * u ^ 5 := by
      have := mul_le_mul_of_nonneg_left hq3 (by positivity : (0 : ℝ) ≤ 2000 * scale)
      have hScaleProdEqUFifth : 2000 * (3 * u ^ 2) * (600 * u ^ 3) = 3600000 * u ^ 5 := by ring
      rw [hSp] at this ⊢
      linarith
    have hp2 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hp1 : u ^ 1 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hUFifthLeSixth : u ^ 5 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [pow_one] at hp1
    have hHs : combinedBound + normBound + 2000 * scale * (2 * scale / delta) ≤ 10 ^ 7 * u ^ 6 := by linarith
    have hKUPowLeKLambda : K * u ^ 20 ≤ K * sc.ω.Λ := mul_le_mul_of_nonneg_left hΛ hK.le
    have hKUPowTwentyEq : K * u ^ 20 = sc.G * u ^ 17 / 24 := by
      rw [hKDef, hSp, ← hUMulEEqG]; field_simp; ring
    have hTenPowEightLeUEleven : 10 ^ 8 ≤ u ^ 11 := by
      have := pow_le_pow_left₀ (by norm_num) hu 11
      norm_num at this
      linarith
    have hUSixthNonneg : 0 ≤ u ^ 6 := by positivity
    have hScaledUSixthLeSeventeen : u ^ 6 * 10 ^ 8 ≤ u ^ 17 := by
      have := mul_le_mul_of_nonneg_left hTenPowEightLeUEleven hUSixthNonneg
      have hUSixthMulElevenEq : u ^ 6 * u ^ 11 = u ^ 17 := by ring
      linarith
    have hHundredUPowLeGUPow : 100 * u ^ 17 ≤ sc.G * u ^ 17 := mul_le_mul_of_nonneg_right hG (by positivity)
    rw [div_le_iff₀ (mul_pos hK (lt_of_lt_of_le (by positivity) hΛ))]
    linarith
  have hMostPrimesAllIndices : sc.ω.ForMostGoodPrimes (∑ _α ∈ Finset.univ, sc.e) fun P => ∀ α ∈ Finset.univ,
      ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 (B α)) →
        dist (w.A.restrictValue P ((J α).Y (B α))) (w.cone2 P sc.n (s α) E) ≤ sc.e :=
    PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω Finset.univ (fun _ => sc.e)
      (fun α P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 (B α)) →
        dist (w.A.restrictValue P ((J α).Y (B α))) (w.cone2 P sc.n (s α) E) ≤ sc.e)
      fun α _ => (J α).names (B α) (hBNondegenerate α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNDef5] at hMostPrimesAllIndices
  have hMostPrimesCombined := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hP hMostPrimesAllIndices) hcomm)
    (PrimeWeights2.ForMostGoodPrimes.mono sc.ω (hrp sc.ω K hK) hRatioLeTenth fun _ _ h => h)
  obtain ⟨P, hPMem5, ⟨⟨hPrimeProperty, hPPowBound⟩, hPc⟩, hPrimeFinalCondition⟩ := PrimeWeights2.ForMostGoodPrimes.exists sc.ω hMostPrimesCombined (by linarith)
  obtain ⟨E, hEProperty2, hEBound15⟩ := hExistsNondegenerateE P hPMem5
  set reducedF := partitionValue (w.A.res P) V with hPartitionDef
  have hrf : w.A.restrictValue P f = reducedF := reduce_partitionElement P hV
  have hReducedFNormEq : norm2 reducedF = norm2 f := by rw [← hrf, ArithmeticModel.norm_reduce]
  set pop := w.combinedApproximant J B with hPopDef
  set C := coneSum Finset.univ fun α => w.cone2 P sc.n (s α) (E α) with hCDef
  set reducedSum := coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y (B α)) with hSumDef3
  have s1 : pairing2 x f ≤ pairing2 (w.A.restrictValue P x) reducedF := by rw [← hrf]; exact hGramLeReducedGram P x f
  have s2 : pairing2 (w.A.restrictValue P x) reducedF ≤ A * pairing2 C reducedF + δ := hPrimeProperty E hEProperty2 hEBound15
  have hDistCReducedSumLe : dist C reducedSum ≤ N * sc.e := by
    have h1 := ZetaTheory.ApproximantComparison.dist_finset_box_sum_le4 Finset.univ
      (fun α => w.cone2 P sc.n (s α) (E α)) (fun α => w.A.restrictValue P ((J α).Y (B α)))
    have h2 : ∑ α ∈ Finset.univ, dist (w.cone2 P sc.n (s α) (E α)) (w.A.restrictValue P ((J α).Y (B α))) ≤
        ∑ _α ∈ Finset.univ, sc.e := Finset.sum_le_sum fun α hα => by
      rw [dist_comm]
      exact hPPowBound α hα (E α) ⟨nondegenerate_component3 hEProperty2 α, hEBound15 α⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNDef5] at h2
    linarith only [h1, h2]
  have hDistReducedSumPopLe : dist reducedSum (w.A.restrictValue P pop) ≤ 20 * N * sc.e + sc.e / 4 := by
    rw [dist_comm]; exact hPc
  have hDistCReducedPopLe : dist C (w.A.restrictValue P pop) ≤ 22 * (N * sc.e) := by
    refine (dist_triangle C reducedSum (w.A.restrictValue P pop)).trans ((add_le_add hDistCReducedSumLe hDistReducedSumPopLe).trans ?_)
    linarith only [hELeNE, he]
  have hGramCLeReducedPop : pairing2 C reducedF ≤ pairing2 (w.A.restrictValue P pop) reducedF + norm2 reducedF * dist C (w.A.restrictValue P pop) := by
    have h1 := inner_sub_le_norm_mul_dist reducedF C (w.A.restrictValue P pop)
    rw [inner_comm reducedF, inner_comm reducedF] at h1
    exact sub_le_iff_le_add'.mp h1
  have hd := hPrimeFinalCondition.2
  rw [hEightScaleKEqE] at hd
  have u1 : pairing2 (w.A.restrictValue P pop) reducedF ≤
      pairing2 (w.A.restrictValue P y) reducedF + norm2 reducedF * dist (w.A.restrictValue P pop) (w.A.restrictValue P y) := by
    have h1 := inner_sub_le_norm_mul_dist reducedF (w.A.restrictValue P pop) (w.A.restrictValue P y)
    rw [inner_comm reducedF, inner_comm reducedF] at h1
    exact sub_le_iff_le_add'.mp h1
  have hGramReducedYFLe : pairing2 (w.A.restrictValue P y) reducedF ≤
      pairing2 (w.A.restrictValue P y) (w.A.restrictValue P z) + norm2 (w.A.restrictValue P y) * dist reducedF (w.A.restrictValue P z) := by
    have h1 := inner_sub_le_norm_mul_dist (w.A.restrictValue P y) reducedF (w.A.restrictValue P z)
    exact sub_le_iff_le_add'.mp h1
  have hReducedGramYZLe : pairing2 (w.A.restrictValue P y) (w.A.restrictValue P z) ≤ pairing2 y z + sc.e / 2 := by
    have h1 := dist_sq_eq_norm_sq_sub_inner y z
    have h2 := dist_sq_eq_norm_sq_sub_inner (w.A.restrictValue P y) (w.A.restrictValue P z)
    rw [ArithmeticModel.norm_reduce, ArithmeticModel.norm_reduce] at h2
    linarith only [h1, h2, hd]
  have u4 : pairing2 y z ≤ pairing2 pop z + norm2 z * dist y pop := by
    have h1 := inner_sub_le_norm_mul_dist z y pop
    rw [inner_comm z, inner_comm z] at h1
    exact sub_le_iff_le_add'.mp h1
  have hGramPopZLe : pairing2 pop z ≤ pairing2 pop f + norm2 pop * dist z f := by
    have h1 := inner_sub_le_norm_mul_dist pop z f
    exact sub_le_iff_le_add'.mp h1
  have hNLeNT : (N : ℝ) ≤ N * sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have hNELeNDivHundred : (N : ℝ) * sc.e ≤ N / 100 := by
    have := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ N)
    linarith only [this]
  have hDistYPopLe : dist y pop ≤ 21 * (N * sc.e) := by rw [hDeltaDef] at hy; exact hy.trans (by linarith only [hELeNE, he])
  have hε2 : dist z f ≤ 2 * sc.e := by rw [hDeltaDef] at hz; exact hz.trans (by linarith only [he])
  have hb1 : dist (w.A.restrictValue P pop) (w.A.restrictValue P y) ≤ 21 * (N * sc.e) := by
    rw [dist_comm]; exact (w.reduceFiltration_dist_le P y pop).trans hDistYPopLe
  have hb2 : dist reducedF (w.A.restrictValue P z) ≤ 2 * sc.e := by
    rw [← hrf]; exact (w.reduceFiltration_dist_le P f z).trans (by rw [dist_comm]; exact hε2)
  have hNormPopLeTwoNT : norm2 pop ≤ 2 * N * sc.T := by
    have : 2 * (N : ℝ) * √sc.T ≤ 2 * N * sc.T := mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith only [this, hCombinedNormLe]
  have hny : norm2 (w.A.restrictValue P y) ≤ 3 * N * sc.T := by
    rw [ArithmeticModel.norm_reduce]
    have h1 := dist_triangle y pop 0
    have h2 : norm2 y = dist y 0 := rfl
    have h3 : norm2 pop = dist pop 0 := rfl
    linarith only [h1, h2, h3, hNormPopLeTwoNT, hDistYPopLe, hNELeNDivHundred, hNLeNT, hN1]
  have hnz : norm2 z ≤ 2 * sc.T := by
    have h1 := dist_triangle z f 0
    have h2 : norm2 z = dist z 0 := rfl
    have h3 : norm2 f = dist f 0 := rfl
    linarith only [h1, h2, h3, hNormLeSqrtT, hε2, hsq, he1, hT]
  have hNormReducedFLeT : norm2 reducedF ≤ sc.T := by rw [hReducedFNormEq]; linarith only [hNormLeSqrtT, hsq]
  have hTNonneg : 0 ≤ sc.T := by linarith only [hT]
  have hNormFDistCPopLe : norm2 reducedF * dist C (w.A.restrictValue P pop) ≤ 22 * (N * sc.e * sc.T) := by
    have := mul_le_mul hNormReducedFLeT hDistCReducedPopLe dist_nonneg hTNonneg
    linarith only [this]
  have hNormFDistPopYLe : norm2 reducedF * dist (w.A.restrictValue P pop) (w.A.restrictValue P y) ≤ 21 * (N * sc.e * sc.T) := by
    have := mul_le_mul hNormReducedFLeT hb1 dist_nonneg hTNonneg
    linarith only [this]
  have hNormReducedYDistFZLe : norm2 (w.A.restrictValue P y) * dist reducedF (w.A.restrictValue P z) ≤ 6 * (N * sc.e * sc.T) := by
    have := mul_le_mul hny hb2 dist_nonneg (by positivity)
    linarith only [this]
  have hNormZDistYPopLe : norm2 z * dist y pop ≤ 42 * (N * sc.e * sc.T) := by
    have := mul_le_mul hnz hDistYPopLe dist_nonneg (by positivity)
    linarith only [this]
  have hNormPopDistZFLe : norm2 pop * dist z f ≤ 4 * (N * sc.e * sc.T) := by
    have := mul_le_mul hNormPopLeTwoNT hε2 dist_nonneg (by positivity)
    linarith only [this]
  have hHalfELeNET : sc.e / 2 ≤ N * sc.e * sc.T := by
    have : N * sc.e ≤ N * sc.e * sc.T := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith only [this, hELeNE, he]
  have hchain : pairing2 C reducedF ≤ pairing2 pop f + 100 * (N * sc.e * sc.T) := by
    have h0 : 0 ≤ N * sc.e * sc.T := by positivity
    linarith only [hGramCLeReducedPop, u1, hGramReducedYFLe, hReducedGramYZLe, u4, hGramPopZLe, hNormFDistCPopLe, hNormFDistPopYLe, hNormReducedYDistFZLe, hNormZDistYPopLe, hNormPopDistZFLe, hHalfELeNET, h0]
  have hA' := mul_le_mul_of_nonneg_left hchain hA
  linarith only [s1, s2, hA']

end ZetaTheory.SelectedCoordinatePairs.PrimeReductionTransfer
