/- Reading edition
Assuming band approximants exist, bounds below the log-weighted sum over primes of local
pairings between stacked outputs and indicator outputs, minus profile masses, by a small
negative error.
-/

module

public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.L.LogWeightedPrimePairingLowerBound
public import P.Zeta.T.ThresholdLayerDecomposition
public import P.Zeta.A.AveragedFamilyApproximation
public import P.Zeta.F.FamilySumPathApproximation
public import P.Zeta.W.WeightedSupportBoxSumLower
public import P.Zeta.F.FamilySumMomentFacts
public import P.Zeta.S.ScalePowerInequalities
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone FamilySumApprox ScalePowerBounds

set_option maxHeartbeats 800000 in
theorem summed_localPairing_lower_bound (hH : BandApproximantExists) : ∃ c₂ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (A : Finset σ) (Ps : Finset Nat.Primes),
      (∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T) →
    ∀ X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1), Uniform2 (fun ω k => X k ω) →
      -(2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β * S ^ c₂) -
          (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 3 ≤
        ∑ P ∈ Ps, Real.log P * (w.localPairing2 P (w.stackedOutput N J X) (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω P A X) -
          N * ∑ α ∈ A, (totalProfileMass sc.n (a α) - g.β / z ^ 2)) := by
  obtain ⟨ceG, c₀, hG⟩ := prime_sum_pairing_excess_lower_bound hH
  obtain ⟨scaleExponent2, cN, hScaleBound⟩ := familySum_pathApproximation hH 10
  obtain ⟨boundConst, hBound⟩ := exists_averaged_family_approx hH c₀ cN
  refine ⟨ceG + 2 * scaleExponent2 + 33, boundConst + c₀ + cN + 1, ?_⟩
  intro c' hc' w hiso sc g S z hM σ _ _ N a q Ω _ hF J A Ps hPs X hX
  have hHundredLeS : (100 : ℝ) ≤ S := hM.logBound2.trans hM.valLeOne
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPowLeBeta : sc.T ^ c' ≤ g.β := hM.width_params_exist.2.2.2.1
  have hOneLeBeta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ (by linarith)) hTPowLeBeta
  have hLogPrimeNonneg : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hLogSumNonneg3 : 0 ≤ ∑ P ∈ Ps, Real.log P := Finset.sum_nonneg fun P _ => hLogPrimeNonneg P
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    subst hA
    have hc : Fintype.card σ = 0 := Fintype.card_eq_zero
    have h0 : ∀ P : Nat.Primes, w.localPairing2 P (w.stackedOutput N J X) (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω P ∅ X) = 0 := by
      intro P
      rw [familySum_of_isEmpty w N J X]
      exact busemann_zero_left w P _
    simp [h0, hc]
  obtain ⟨α₀⟩ := hσ
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hF.alphaSizeBound
  have hOneLeN : 1 ≤ N := by exact_mod_cast hN1
  have hNLeT : (N : ℝ) ≤ sc.T := hF.hNLeTwoTheta.trans (by
    calc sc.T ^ (1 / 10 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hOneLeCardSigma : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨α₀⟩
  set M : ℝ := ((Fintype.card σ * N : ℕ) : ℝ) with hMDef
  have hMEqCardMulN : M = (Fintype.card σ : ℝ) * N := by rw [hMDef]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ M := by rw [hMEqCardMulN]; nlinarith
  have hNM : (N : ℝ) ≤ M := by rw [hMEqCardMulN]; nlinarith
  have hCardAMulNLeM : (A.card : ℝ) * N ≤ M := by
    rw [hMEqCardMulN]
    have : (A.card : ℝ) ≤ Fintype.card σ := by exact_mod_cast Finset.card_le_univ A
    nlinarith
  have hLogTLeZ : Real.log sc.T ≤ z := by
    have hOneLeOmega : (1 : ℝ) ≤ Ω α₀ := by
      have hOmegaNeZero : Ω α₀ ≠ 0 := fun h => by
        have hd := hF.omegaDvdQ α₀
        rw [h, zero_dvd_iff] at hd
        exact NeZero.ne (q α₀) hd
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hOmegaNeZero
    have hTLeQ : sc.T ≤ q α₀ := calc
      sc.T = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ c' := pow_le_pow_right₀ (by linarith) (by omega)
      _ = sc.T ^ c' * 1 := (mul_one _).symm
      _ ≤ sc.T ^ c' * Ω α₀ := by gcongr
      _ ≤ q α₀ := hF.qLower α₀
    exact (Real.log_le_log (by linarith) hTLeQ).trans (hF.qCondition α₀)
  have hZLeS : z ≤ S := hM.valLeOne
  have hHundredLeZ : (100 : ℝ) ≤ z := hM.logBound2
  have hnz : (sc.n : ℝ) ≤ z := hM.scaled_linear_term_le_fourth_pow
  have hExpKEtaLeTwo : Real.exp (g.K * g.η) ≤ 2 := hM.scaled_bound_le
  have hEtaLeInvZCube : g.η ≤ (z ^ 3)⁻¹ := hM.etaLe
  set L : ℕ := ⌈S ^ 7⌉₊ with hLDef
  have hSPowSevenLeL : S ^ 7 ≤ L := Nat.le_ceil _
  have hOneLeSPowSeven : (1 : ℝ) ≤ S ^ 7 := one_le_pow₀ hS1
  have hL2 : (L : ℝ) ≤ 2 * S ^ 7 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 7 by positivity)
    linarith
  have hSPowSixLeL : S ^ 6 ≤ (L : ℝ) := (pow_le_pow_right₀ hS1 (by norm_num)).trans hSPowSevenLeL
  have hOneLeLReal : (1 : ℝ) ≤ L := hOneLeSPowSeven.trans hSPowSevenLeL
  have hLPos : (0 : ℝ) < L := by linarith
  have hOneLeL : 1 ≤ L := by exact_mod_cast hOneLeLReal
  obtain ⟨sc', hn', hT', hY', hMBound, hMN, hPointwise, hApproxDist⟩ := hBound c' (by omega) w sc g S z hM σ N a q Ω hF J L hSPowSevenLeL hL2
  set t := heightScale5 sc g with htDef2
  have htNonneg : 0 ≤ t := by
    simp only [htDef2, heightScale5]
    have := g.betaPos
    positivity
  have htLeTwoZBeta : t ≤ 2 * z * g.β := by
    simp only [htDef2, heightScale5]
    have := g.betaPos
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 := by gcongr
      _ = 2 * z * g.β := by ring
  have hθ : ∀ l : Fin L, (0 : ℝ) ≤ (((l : ℕ) : ℝ) + 1) / L := fun l => by positivity
  have hStepProps : ∀ (l : Fin L) α, IsDecreasingProfile sc.n (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep ∧
      g.IsBandConstant (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep ∧
      ∀ m μ, (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep m μ ≤ 1 :=
    fun l α => thresholdRectangle_step_props (J α).toBoundedStep (hF.tiles α) (hθ l)
  have hqc : ∀ k : ℕ, k ≤ c' → ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ q α := by
    intro k hk α
    have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
    have hBetaTPowLe : (g.β * sc.T) ^ k ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hOneLeBetaMulT hk
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hYPowNonneg5 | hYPowNonneg5
    · exact le_trans (mul_le_mul_of_nonneg_left hBetaTPowLe hYPowNonneg5) (hF.hYPowLeQ2 α)
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hYPowNonneg5.le (by positivity)
      exact this.trans (Nat.cast_nonneg _)
  have hStepFrame : ∀ l : Fin L,
      Frame c' sc' g S z N (fun α => (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep) q Ω :=
    fun l => ⟨hF.card_le, hF.alphaSizeBound, by rw [hT']; exact hF.hNLeTwoTheta, fun α => (hStepProps l α).2.1,
      by rw [hY', hn', hT']; exact hF.hYPowLeQ2, hF.qCondition, hF.omegaDvdQ, by rw [hT']; exact hF.qLower,
      by rw [hT']; exact hF.hQBound32⟩
  have htd : heightScale5 sc' g = t := by simp only [htDef2, heightScale5, hn']
  have hPrimeBounds : ∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc'.T := by rw [hT']; exact hPs
  let ν : ArithmeticModel.LocalPointData w.A := ⟨Ps, fun P => (w.A.pl P).nu2 (w.residueQuotientPartitionSum N t Ω P A X),
    fun P => ((w.A.pl P).center_properties (w.residueQuotientPartitionSum N t Ω P A X) (w.residueQuotientPartitionSum N t Ω P A X)).2.1⟩
  have hbs : ∀ y : w.A.M.F, weightedSum7 ν y = ∑ P ∈ Ps, Real.log P * w.localPairing2 P y (w.residueQuotientPartitionSum N t Ω P A X) :=
    fun y => rfl
  set logPrimeSum := ∑ P ∈ Ps, Real.log P with hLogPrimeSum
  have hStepLower : ∀ l : Fin L, -(2 * M * g.β * S ^ ceG) - logPrimeSum * M * g.β / S ^ 4 ≤
      weightedSum7 ν (w.stackedOutput N (fun α => hPointwise α l) X) -
        logPrimeSum * (N * ∑ α ∈ A, (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weightedRectangleSum) := by
    intro l
    have h := hG c' (by omega) w hiso sc' g S z hMBound σ N
      (fun α => thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)) q Ω (hStepFrame l) (fun α i => rfl)
      (fun α i => by rw [hn']; exact thresholdRectangle_f_le _ _ _ _ _) (fun α => hPointwise α l) A Ps hPrimeBounds X hX
    rw [htd] at h
    have e : ∑ P ∈ Ps, Real.log P * (w.localPairing2 P (w.stackedOutput N (fun α => hPointwise α l) X) (w.residueQuotientPartitionSum N t Ω P A X) -
        N * ∑ α ∈ A, (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weightedRectangleSum) =
        weightedSum7 ν (w.stackedOutput N (fun α => hPointwise α l) X) -
          logPrimeSum * (N * ∑ α ∈ A, (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weightedRectangleSum) := by
      rw [hbs, hLogPrimeSum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun P _ => by ring
    linarith
  have hStepSumBound : ∀ l : Fin L, w.PathApproximation (w.stackedOutput N (fun α => hPointwise α l) X) (2 * N * S ^ scaleExponent2)
      (2 * N * g.β * S ^ scaleExponent2) (2 * Real.sqrt N * (S ^ 10)⁻¹) := by
    intro l
    exact hScaleBound w sc' g S z hMN σ hF.card_le _ (fun α => (hStepProps l α).2.1) q
      (by rw [hY', hn', hT']; exact hqc cN (by omega)) hF.qCondition (fun α => hPointwise α l) N hOneLeN
      (by rw [hT']; exact hNLeT) X hX
  have hZPos : (0 : ℝ) < z := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hBetaPos : (0 : ℝ) < g.β := g.betaPos
  have hIndicatorMoments : ∀ P ∈ Ps, (w.residueQuotientPartitionSum N t Ω P A X).mean2 = 0 ∧
      norm2 (w.residueQuotientPartitionSum N t Ω P A X) ≤ 4 * S ^ 2 * g.β * Real.sqrt M := by
    intro P hP
    obtain ⟨h0, h1⟩ := indicatorSum_moment_and_norm_bound w N htNonneg Ω P A X hX hF.qCondition
    refine ⟨h0, h1.trans ?_⟩
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
    have hLogPLeZ : Real.log P ≤ z := (Real.log_le_log (by linarith) (hPs P hP).2).trans hLogTLeZ
    have hCardLogSumBound : (N : ℝ) * A.card * (Real.log P + z) ≤ M * (2 * S) := by
      have h2 : Real.log P + z ≤ 2 * S := by linarith
      have h3 : 0 ≤ Real.log P + z := by linarith [hLogPrimeNonneg P]
      calc (N : ℝ) * A.card * (Real.log P + z) = (A.card * N) * (Real.log P + z) := by ring
        _ ≤ M * (2 * S) := mul_le_mul hCardAMulNLeM h2 h3 (by linarith)
    have hSqrtTwoSLe : Real.sqrt (2 * S) ≤ 2 * S := by
      calc Real.sqrt (2 * S) ≤ Real.sqrt ((2 * S) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * S := Real.sqrt_sq (by linarith)
    calc t * Real.sqrt (N * A.card * (Real.log P + z)) ≤ (2 * z * g.β) * Real.sqrt (M * (2 * S)) :=
          mul_le_mul htLeTwoZBeta (Real.sqrt_le_sqrt hCardLogSumBound) (Real.sqrt_nonneg _) (by positivity)
      _ = (2 * z * g.β) * (Real.sqrt M * Real.sqrt (2 * S)) := by rw [Real.sqrt_mul (by linarith)]
      _ ≤ (2 * S * g.β) * (Real.sqrt M * (2 * S)) :=
          mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_left hSqrtTwoSLe (Real.sqrt_nonneg _))
            (by positivity) (by positivity)
      _ = 4 * S ^ 2 * g.β * Real.sqrt M := by ring
  have hNuBound : supportWeight ν ≤ logPrimeSum * (4 * S ^ 2 * g.β * Real.sqrt M) := by
    have hNuEqLogDistSum : supportWeight ν = ∑ P ∈ Ps, Real.log P * dist ((w.A.pl P).nu2 (w.residueQuotientPartitionSum N t Ω P A X)) ImportedChain.o := by
      simp only [supportWeight, ν]
    rw [hNuEqLogDistSum, hLogPrimeSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun P hP => ?_
    have hd : dist ((w.A.pl P).nu2 (w.residueQuotientPartitionSum N t Ω P A X)) ImportedChain.o = norm2 (w.residueQuotientPartitionSum N t Ω P A X) := by
      rw [(w.A.pl P).dist_center_origin, center_eq_self_of_firstMoment_zero (hIndicatorMoments P hP).1]
    rw [hd]
    exact mul_le_mul_of_nonneg_left (hIndicatorMoments P hP).2 (hLogPrimeNonneg P)
  have hNuNonneg : 0 ≤ supportWeight ν := supportWeight_nonneg ν
  have hInvSPowTenPos : (0 : ℝ) < (S ^ 10)⁻¹ := by positivity
  have hδ1 : (S ^ 10)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hR1 : (1 : ℝ) ≤ 2 * N * S ^ scaleExponent2 := by
    have h1 : (1 : ℝ) ≤ N * S ^ scaleExponent2 := one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hS1)
    linarith
  have hsplit := weightedSupportSum_finsetBoxSum_lower w (Finset.univ : Finset (Fin L)) (N := L) (by simp)
    (fun l => w.stackedOutput N (fun α => hPointwise α l) X) (fun l _ => firstMoment_familySum_eq_zero w N _ X hX)
    (fun _ => 2 * N * g.β * S ^ scaleExponent2) (fun _ => 2 * Real.sqrt N * (S ^ 10)⁻¹) (fun l _ => hStepSumBound l)
    hInvSPowTenPos hδ1 hR1 ν
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsplit
  obtain ⟨Y', hYPrimeDef⟩ : ∃ Y', Y' = coneSum Finset.univ fun l : Fin L => (L : ℝ≥0)⁻¹ • w.stackedOutput N (fun α => hPointwise α l) X :=
    ⟨_, rfl⟩
  obtain ⟨weightedSum, hWeightedSumDef⟩ : ∃ weightedSum, weightedSum = weightedSum7 ν (coneSum Finset.univ fun l : Fin L => w.stackedOutput N (fun α => hPointwise α l) X) :=
    ⟨_, rfl⟩
  have hWeightedSupportEq : weightedSum7 ν Y' = (L : ℝ)⁻¹ * weightedSum := by
    have hYPrimeEqSmulSum : Y' = (L : ℝ≥0)⁻¹ • coneSum Finset.univ (fun l : Fin L => w.stackedOutput N (fun α => hPointwise α l) X) := by
      rw [hYPrimeDef]; exact (ZeroEstimates.smul_box_sum _ _ _).symm
    rw [hYPrimeEqSmulSum, hWeightedSumDef, hbs, hbs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have h := (w.A.pl P).busemann_smul_shift ((L : ℝ≥0)⁻¹) 0
      (coneSum Finset.univ (fun l : Fin L => w.stackedOutput N (fun α => hPointwise α l) X)) ((w.A.pl P).nu2 (w.residueQuotientPartitionSum N t Ω P A X))
    rw [Filtration2.translate_zero] at h
    simp only [Setup2.localPairing2]
    rw [h]
    push_cast
    ring
  have hJFirstMomentZero : (w.stackedOutput N J X).mean2 = 0 := firstMoment_familySum_eq_zero w N J X hX
  have hYPrimeFirstMomentZero : Y'.mean2 = 0 := by
    rw [hYPrimeDef]; exact firstMoment_smul_sum_eq_zero w _ _ _ (fun l _ => firstMoment_familySum_eq_zero w N _ X hX)
  have hlip : weightedSum7 ν Y' - weightedSum7 ν (w.stackedOutput N J X) ≤ dist (w.stackedOutput N J X) Y' * supportWeight ν := by
    rw [hbs, hbs, ← Finset.sum_sub_distrib]
    show _ ≤ _ * ∑ P ∈ Ps, Real.log P * dist ((w.A.pl P).nu2 (w.residueQuotientPartitionSum N t Ω P A X)) ImportedChain.o
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun P _ => ?_
    have h := abs_pairing_sub_le_dist_left (w.A.pl P) hJFirstMomentZero hYPrimeFirstMomentZero (ν.volume3 P)
    have h' := (abs_le.mp h).1
    simp only [Setup2.localPairing2]
    have hl := hLogPrimeNonneg P
    calc Real.log P * (w.A.pl P).b Y' ((w.A.pl P).nu2 (w.residueQuotientPartitionSum N t Ω P A X)) -
          Real.log P * (w.A.pl P).b (w.stackedOutput N J X) ((w.A.pl P).nu2 (w.residueQuotientPartitionSum N t Ω P A X)) =
          Real.log P * ((w.A.pl P).b Y' ((w.A.pl P).nu2 (w.residueQuotientPartitionSum N t Ω P A X)) -
            (w.A.pl P).b (w.stackedOutput N J X) ((w.A.pl P).nu2 (w.residueQuotientPartitionSum N t Ω P A X))) := by ring
      _ ≤ Real.log P * (dist (w.stackedOutput N J X) Y' * dist ((w.A.pl P).nu2 (w.residueQuotientPartitionSum N t Ω P A X)) ImportedChain.o) :=
          mul_le_mul_of_nonneg_left (by rw [← neg_sub]; exact neg_le.mpr h') hl
      _ = dist (w.stackedOutput N J X) Y' * (Real.log P * dist ((w.A.pl P).nu2 (w.residueQuotientPartitionSum N t Ω P A X)) ImportedChain.o) := by ring
  have hnr : dist (w.stackedOutput N J X) Y' ≤ Real.sqrt M / S ^ 6 := by
    have := hApproxDist X hX
    rw [← hYPrimeDef] at this
    rw [hMEqCardMulN]
    exact this
  have hEtaNonneg : 0 ≤ g.η := g.etaPos.le
  have hOneSubEtaNonneg : 0 ≤ 1 - g.η := by linarith [g.etaLe]
  have hExpKEtaSubOneNonneg : 0 ≤ Real.exp (g.K * g.η) - 1 := by
    have h1 := Real.add_one_le_exp (g.K * g.η)
    have h2 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) hEtaNonneg
    linarith
  have hPointwiseLower : ∀ α, (L : ℝ) * (totalProfileMass sc.n (a α) - g.β / z ^ 2 - 2 * z * g.β / S ^ 6) ≤
      ∑ l : Fin L, (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weightedRectangleSum := by
    intro α
    have hd := totalMass_le_threshold_average (g := g) (J α).toBoundedStep (hF.tiles α) (J α).le_one hOneLeL
    have hTileEstimate := totalMass_le_of_bandConstant (g := g) (J α).toBoundedStep (hF.tiles α) (J α).le_one
    rw [← Fin.sum_univ_eq_sum_range
      (fun l : ℕ => totalProfileMass sc.n (thresholdRectangle g sc.n (a α) (((l : ℝ) + 1) / L)).toBoundedStep) L] at hd
    have hfg : (1 - g.η) * ∑ l : Fin L, totalProfileMass sc.n (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep ≤
        ∑ l : Fin L, (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weightedRectangleSum := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => RectangleRepresentation.one_sub_eta_mul_mass_le_sum _ _
    have hBetaMulExpNonneg : 0 ≤ g.β * Real.exp (g.K * g.η) := mul_nonneg hBetaPos.le (Real.exp_pos _).le
    have hε : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L ≤ 2 * z * g.β / S ^ 6 := by
      rw [div_le_div_iff₀ hLPos (pow_pos hS0 6)]
      have h1 : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) ≤ z * (g.β * 2) :=
        mul_le_mul hnz (mul_le_mul_of_nonneg_left hExpKEtaLeTwo hBetaPos.le) hBetaMulExpNonneg hZPos.le
      calc (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) * S ^ 6 ≤ z * (g.β * 2) * S ^ 6 :=
            mul_le_mul_of_nonneg_right h1 (pow_pos hS0 6).le
        _ ≤ z * (g.β * 2) * L := mul_le_mul_of_nonneg_left hSPowSixLeL (mul_nonneg hZPos.le (by linarith))
        _ = 2 * z * g.β * L := by ring
    have hValueLeZBeta : totalProfileMass sc.n (a α) ≤ z * g.β := by
      have h1 : (sc.n : ℝ) * (g.β * (Real.exp (g.K * g.η) - 1)) ≤ z * (g.β * 1) :=
        mul_le_mul hnz (mul_le_mul_of_nonneg_left (by linarith) hBetaPos.le) (mul_nonneg hBetaPos.le hExpKEtaSubOneNonneg) hZPos.le
      linarith
    have hEtaMulValueBound : g.η * totalProfileMass sc.n (a α) ≤ g.β / z ^ 2 := by
      calc g.η * totalProfileMass sc.n (a α) ≤ g.η * (z * g.β) := mul_le_mul_of_nonneg_left hValueLeZBeta hEtaNonneg
        _ ≤ (z ^ 3)⁻¹ * (z * g.β) := mul_le_mul_of_nonneg_right hEtaLeInvZCube (mul_nonneg hZPos.le hBetaPos.le)
        _ = g.β / z ^ 2 := by field_simp
    have hε0 : 0 ≤ (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) hBetaMulExpNonneg) hLPos.le
    set s := ∑ l : Fin L, totalProfileMass sc.n (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep with hs
    set D := totalProfileMass sc.n (a α) with hD
    set ε := (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L with hDeltaDef4
    have hLMulDiffLeS : (L : ℝ) * (D - ε) ≤ s := by
      have h1 := mul_le_mul_of_nonneg_left hd hLPos.le
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hLPos.ne', one_mul] at h1
      linarith
    have h2 : (1 - g.η) * ((L : ℝ) * (D - ε)) ≤ (1 - g.η) * s := mul_le_mul_of_nonneg_left hLMulDiffLeS hOneSubEtaNonneg
    have h4 : (L : ℝ) * (g.η * D) ≤ L * (g.β / z ^ 2) := mul_le_mul_of_nonneg_left hEtaMulValueBound hLPos.le
    have h5 : (L : ℝ) * ε ≤ L * (2 * z * g.β / S ^ 6) := mul_le_mul_of_nonneg_left hε hLPos.le
    have hLEtaEpsNonneg : 0 ≤ (L : ℝ) * (g.η * ε) := mul_nonneg hLPos.le (mul_nonneg hEtaNonneg hε0)
    linarith
  have hStepSumEstimate : ∑ l : Fin L, logPrimeSum * (N * ∑ α ∈ A, (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weightedRectangleSum) -
      L * (2 * M * g.β * S ^ ceG + logPrimeSum * M * g.β / S ^ 4) ≤ ∑ l : Fin L, weightedSum7 ν (w.stackedOutput N (fun α => hPointwise α l) X) := by
    have h := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin L))) => hStepLower l
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith
  have hswap : ∑ l : Fin L, logPrimeSum * (N * ∑ α ∈ A, (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weightedRectangleSum) =
      logPrimeSum * (N * ∑ α ∈ A, ∑ l : Fin L, (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weightedRectangleSum) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  rw [hswap] at hStepSumEstimate
  have hA : (L : ℝ) * ∑ α ∈ A, (totalProfileMass sc.n (a α) - g.β / z ^ 2) - L * (A.card * (2 * z * g.β / S ^ 6)) ≤
      ∑ α ∈ A, ∑ l : Fin L, (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).weightedRectangleSum := by
    have h := Finset.sum_le_sum fun α (_ : α ∈ A) => hPointwiseLower α
    have e : ∑ α ∈ A, (L : ℝ) * (totalProfileMass sc.n (a α) - g.β / z ^ 2 - 2 * z * g.β / S ^ 6) =
        L * ∑ α ∈ A, (totalProfileMass sc.n (a α) - g.β / z ^ 2) - L * (A.card * (2 * z * g.β / S ^ 6)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hLogPrimeSumMulNNonneg : 0 ≤ logPrimeSum * N := mul_nonneg hLogSumNonneg3 (Nat.cast_nonneg N)
  have hMulA := mul_le_mul_of_nonneg_left hA hLogPrimeSumMulNNonneg
  have hScaledCardErrorBound : logPrimeSum * N * (A.card * (2 * z * g.β / S ^ 6)) ≤ 2 * (logPrimeSum * M * g.β / S ^ 5) := by
    calc logPrimeSum * N * (A.card * (2 * z * g.β / S ^ 6)) = logPrimeSum * (A.card * N) * (2 * z * g.β / S ^ 6) := by ring
      _ ≤ logPrimeSum * M * (2 * S * g.β / S ^ 6) := by gcongr
      _ = 2 * (logPrimeSum * M * g.β / S ^ 5) := by field_simp; try ring
  have hMulLower := mul_le_mul_of_nonneg_left hScaledCardErrorBound hLPos.le
  have hSqrtMMulSelf : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by linarith)
  have hOneLeSqrtM : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
  have hSqrtNLeSqrtM : Real.sqrt N ≤ Real.sqrt M := Real.sqrt_le_sqrt hNM
  have hdt : dist (w.stackedOutput N J X) Y' * supportWeight ν ≤ 4 * (logPrimeSum * M * g.β / S ^ 4) := by
    calc dist (w.stackedOutput N J X) Y' * supportWeight ν ≤ (Real.sqrt M / S ^ 6) * (logPrimeSum * (4 * S ^ 2 * g.β * Real.sqrt M)) :=
          mul_le_mul hnr hNuBound hNuNonneg (by positivity)
      _ = 4 * (logPrimeSum * (Real.sqrt M * Real.sqrt M) * g.β / S ^ 4) := by field_simp; try ring
      _ = 4 * (logPrimeSum * M * g.β / S ^ 4) := by rw [hSqrtMMulSelf]
  have hWeightedErrorBound2 : 2 * (L * (2 * Real.sqrt N * (S ^ 10)⁻¹) + 4 * L * (S ^ 10)⁻¹) * supportWeight ν ≤
      L * (48 * (logPrimeSum * M * g.β / S ^ 8)) := by
    have hk : 2 * Real.sqrt N + 4 ≤ 6 * Real.sqrt M := by linarith
    have hpre : 0 ≤ 2 * (L : ℝ) * (S ^ 10)⁻¹ := by positivity
    calc 2 * (L * (2 * Real.sqrt N * (S ^ 10)⁻¹) + 4 * L * (S ^ 10)⁻¹) * supportWeight ν =
          (2 * L * (S ^ 10)⁻¹) * (2 * Real.sqrt N + 4) * supportWeight ν := by ring
      _ ≤ (2 * L * (S ^ 10)⁻¹) * (6 * Real.sqrt M) * (logPrimeSum * (4 * S ^ 2 * g.β * Real.sqrt M)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk hpre) hNuBound hNuNonneg (by positivity)
      _ = L * (48 * (logPrimeSum * (Real.sqrt M * Real.sqrt M) * g.β / S ^ 8)) := by field_simp; try ring
      _ = L * (48 * (logPrimeSum * M * g.β / S ^ 8)) := by rw [hSqrtMMulSelf]
  have hScaledEstimate := mul_le_mul_of_nonneg_left (log_factor_bound_le_scale_pow scaleExponent2 hHundredLeS hN1 hNLeT hLogTLeZ hZLeS hOneLeLReal hL2) hLPos.le
  have hLMulWeightedSupport : (L : ℝ) * weightedSum7 ν Y' = weightedSum := by rw [hWeightedSupportEq, ← mul_assoc, mul_inv_cancel₀ hLPos.ne', one_mul]
  rw [← hWeightedSumDef] at hsplit
  have hExponentEstimate := sum_scale_powers_le_combined ceG scaleExponent2 hHundredLeS (Nat.cast_nonneg N) hNM hOneLeBeta
  have hLogPrimeSumEstimate := inverse_scale_sum_le_inv_cube (Λ := logPrimeSum) (M := M) (β := g.β) hHundredLeS (by positivity)
  have hLogWeightedSum : ∑ P ∈ Ps, Real.log P * (w.localPairing2 P (w.stackedOutput N J X) (w.residueQuotientPartitionSum N t Ω P A X) -
      N * ∑ α ∈ A, (totalProfileMass sc.n (a α) - g.β / z ^ 2)) =
      weightedSum7 ν (w.stackedOutput N J X) - logPrimeSum * (N * ∑ α ∈ A, (totalProfileMass sc.n (a α) - g.β / z ^ 2)) := by
    rw [hbs, hLogPrimeSum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  rw [hLogWeightedSum]
  have hScaledLip := mul_le_mul_of_nonneg_left (hlip.trans hdt) hLPos.le
  have hScaledAddBound := mul_le_mul_of_nonneg_left (add_le_add hExponentEstimate hLogPrimeSumEstimate) hLPos.le
  have key : (L : ℝ) * (-(2 * M * g.β * S ^ (ceG + 2 * scaleExponent2 + 33)) - logPrimeSum * M * g.β / S ^ 3) ≤
      L * (weightedSum7 ν (w.stackedOutput N J X) - logPrimeSum * (N * ∑ α ∈ A, (totalProfileMass sc.n (a α) - g.β / z ^ 2))) := by
    linarith
  exact le_of_mul_le_mul_left key hLPos

end ZetaTheory

end
