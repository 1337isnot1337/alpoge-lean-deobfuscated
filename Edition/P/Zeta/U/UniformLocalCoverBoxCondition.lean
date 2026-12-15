/- Reading edition
States, under the band approximation hypothesis, uniform existence of parameters such that
for sufficiently large x every supported cover point and bounded step family meets the
required box conditions.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.I.IndexedProfilePairingBound
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.N.NormalizedModelIdentities
public import P.Zeta.F.FlattenedStepFunctionBounds
public import P.Zeta.C.CoverThresholdParameterBounds
public import P.Zeta.S.SingleDepthLevelSetEstimates
public import P.Zeta.P.PiSuffixNormBound
public import P.Zeta.D.DisjointProfileSqrtSum
public import P.Zeta.E.EventualErrorTermDecay
public import P.Zeta.H.HeightLogEstimates

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.LocalCoverAssembly

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem local_cover_box_condition_uniform (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (k' : ℕ) (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ (p : R.supp) (b : Fin Support2.I) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ), (∀ V j, 0 ≤ σ V j) →
      (∀ V j, σ V j ≤ ((Support2.exponentBound / 2 : ℕ) : ℝ) * (2 * Support2.a₀) / (R.L' p).P) →
    haveI := Support2.qNeZero
    ∀ X : SampleDomain → ResidueVector Support2.w.D Support2.q, Uniform2 X →
      (Real.sqrt (R.L' p).N₁)⁻¹ * ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b}, ∑ τ, ∑ j ∈ Finset.range (R.L' p).index7,
          norm2 ((R.L' p).ℛ.evalOrZero ((R.L' p).weightLevelSet (ZeroDensityData2.singleDepth τ j ((R.L' p).flat Support2.a₀ (R.S k.1) τ j))) Support2.q X) *
            norm2 ((R.L' p).piSuffixProd (σ ((R.L' p).frobeniusNormalize (τ, j))) (Support2.exponentBound / 2) X) +
        (R.L' p).g.β * ((R.L' p).Z ^ k')⁻¹ ≤ Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) / 2 := by
  classical
  intro k' β₀ A a K₀ Q cH
  obtain ⟨cBound, hR⟩ := SingleDepthEstimates.exists_gather_norm_sq_bound (L := L)
  obtain ⟨c₁, h₁⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := eventual_parameter_bounds (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max cBound 3) (max c₁ c₂), fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ bound5 (le_trans (by omega) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, hx₂⟩ := h₂ bound5 (le_trans (by omega) hc) windowProfileFamily2 upperExponent c B
  by_cases ha : 0 ≤ a
  swap
  · exact ⟨0, fun Support2 R => absurd R.ha0_2 ha⟩
  obtain ⟨x₃, hXThreeBound, hx₃⟩ := ErrorTermThresholds.exists_threshold_error_terms_small a ((a + 12) * cH + 10 * (a + 8))
    (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ha
    (by positivity) (by positivity) (by positivity)
  refine ⟨max (max x₁ x₂) x₃, fun Support2 R hx p b σ hbSigma hσ X hX => ?_⟩
  have hx1 : x₁ ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ Support2.x := le_trans (le_max_right _ _) hx
  have hTwoLeX : (2 : ℝ) ≤ Support2.x := le_trans hXThreeBound hx3
  obtain ⟨hXLarge, hXAux, -, -, hAdm, -, -, -, -, -, hComponentBound, -⟩ := hx₁ Support2 R hx1
  obtain ⟨hm1, hmLe, -, -, hpc⟩ := hx₂ Support2 R hx2 p
  obtain ⟨hA1, hA2, hABound⟩ := hx₃ Support2.x hx3
  haveI := Support2.qNeZero
  set E := R.L' p with hE
  have hWithinBoundsSq : E.withinBounds cBound := ZeroDensityData2.withinBounds.mono (le_trans (by omega) hc) (R.hPlanWithinBounds p.1 p.2)
  have hWithinBounds3 : E.withinBounds 3 := ZeroDensityData2.withinBounds.mono (le_trans (by omega) hc) (R.hPlanWithinBounds p.1 p.2)
  have hmn : Support2.exponentBound ≤ E.sc.n := by exact_mod_cast hmLe.trans E.hZLeNPrime
  have hOneLeQMem : 1 ≤ Support2.exponentBound := le_trans hm1 (Nat.div_le_self _ _)
  have hM : ∀ (τ : L ≃ₐ[ℚ] L) (u : ℝ), ∑ i ∈ Finset.range (E.index7 + 1),
      ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b}, R.S k.1 (E.Frame2 ^ i * τ) (u + i * Real.log E.P) ≤
        (Support2.exponentBound : ℝ) / 2 := by
    intro τ u
    calc _ = ∑ i ∈ Finset.range (E.index7 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.pieceBlock k = b),
          R.S k (E.Frame2 ^ i * τ) (u + i * Real.log E.P) :=
          Finset.sum_congr rfl fun i _ => (FlattenedStepBounds.sum_filter_eq_sum_fiber R.pieceBlock b
            (fun k => R.S k (E.Frame2 ^ i * τ) (u + i * Real.log E.P))).symm
      _ ≤ _ := hXAux p b τ u
  have hHalfNonneg : (0 : ℝ) ≤ (Support2.exponentBound : ℝ) / 2 := by positivity
  have hFlatSpec : ∀ (k : {k : R.ComponentIndex2 // R.pieceBlock k = b}) (τ : L ≃ₐ[ℚ] L) (j : ℕ),
      E.flat Support2.a₀ (R.S k.1) τ j ≤ Support2.exponentBound / 2 := by
    intro k τ j
    have h : (E.flat Support2.a₀ (R.S k.1) τ j : ℝ) ≤ (Support2.exponentBound : ℝ) / 2 :=
      FlattenedStepBounds.flat_le_of_shifted_sum_le (hXLarge p b) hHalfNonneg hM k τ j
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : (E.flat Support2.a₀ (R.S k.1) τ j : ℝ) * 2 ≤ Support2.exponentBound)
  have hdisj : ∀ k k' : {k : R.ComponentIndex2 // R.pieceBlock k = b}, k ≠ k' → ∀ τ j,
      E.flat Support2.a₀ (R.S k.1) τ j = 0 ∨ E.flat Support2.a₀ (R.S k'.1) τ j = 0 := by
    intro k k' hkDistinct τ j
    by_cases h : E.flat Support2.a₀ (R.S k.1) τ j = 0
    · exact Or.inl h
    · exact Or.inr (FlattenedStepBounds.flat_eq_zero_of_disjoint_support (hXLarge p b) hkDistinct τ j h)
  have hx0 : (0 : ℝ) < Support2.x := by linarith
  have hOneLeX : (1 : ℝ) ≤ Support2.x := by linarith
  have hh : 0 < Support2.h := lt_of_lt_of_le (pow_pos (by linarith [R.hundred_le]) _) R.hZPowLeH
  have ha₀ : 0 < Support2.a₀ := by
    show 0 < Support2.h * Support2.x
    positivity
  have hFiveLeP : 5 ≤ E.P := E.primeBound
  have hPPos : (0 : ℝ) < E.P := by exact_mod_cast (by omega : 0 < E.P)
  have hOneLeLogP : 1 ≤ Real.log E.P := by
    rw [Real.le_log_iff_exp_le hPPos]
    have h5 : (5 : ℝ) ≤ E.P := by exact_mod_cast hFiveLeP
    linarith [Real.exp_one_lt_d9]
  have hOneLeQ : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.one_lt.le
  have hβ : E.g.β = Support2.a₀ / (R.q₀ : ℝ) ^ 3 := by
    rw [show E.g.β = R.β from R.hPlanBetaEq p.1 p.2, R.β_eq]
    rfl
  have hPLeQ0Sq : (E.P : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by
    have hmem := (R.mem_supp p.1).1 p.2
    have hP : (E.P : ℕ) ≤ R.q₀ ^ 2 := by
      rcases hmem with h | h
      · exact h.2
      · have h1 := R.hQK0
        have h2 := R.hKZeroLtQZero
        have h3 : R.q₀ ≤ R.q₀ ^ 2 := Nat.le_self_pow (by norm_num) _
        show (p.1.1.P : ℕ) ≤ R.q₀ ^ 2
        omega
    exact_mod_cast hP
  have hη : 0 < E.g.η := E.g.etaPos
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hFiberCondition
  have hNEtaPos : 0 < (E.N₁ : ℝ) * E.g.η := by positivity
  have hXPowLeN : Support2.x ^ (2 * (a + 30)) ≤ E.N₁ := by
    rw [show E.N₁ = ⌈Support2.x ^ (2 * (a + 30))⌉₊ from R.hPlanNOneEq p.1 p.2]
    exact Nat.le_ceil _
  have hm₁ : (E.m₁ : ℝ) ≤ Real.log E.P * Support2.x ^ (a + 30) + 1 := by
    rw [show E.m₁ = ⌈Real.log (p.1.1.P : ℕ) * Support2.x ^ (a + 30)⌉₊ from R.hPlanMOneEq p.1 p.2]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨hBoundA, hEstimateRight⟩ := HeightLogEstimates.inv_sqrt_product_bounds hOneLeX ha hXPowLeN hm₁ hOneLeLogP E.clippedFloor
  have hLogQ0Le : Real.log (2 * (R.q₀ : ℝ) ^ 3) ≤ 3 + 3 * ((a + 12) * cH + 10 * (a + 8)) * Real.log Support2.x :=
    HeightLogEstimates.log_two_mul_cube_le hOneLeX hOneLeQ R.hLogQBound5
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hXPowLeZ4 : Support2.x ^ (120 : ℝ) ≤ E.Z := by
    have h1 : Support2.x ^ (120 : ℝ) ≤ Support2.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeX (by linarith)
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ hOneLeQ
    have h3 := R.hZLower
    have h4 : 0 ≤ Support2.x ^ (4 * (a + 30)) := by positivity
    show Support2.x ^ (120 : ℝ) ≤ R.Z
    nlinarith
  have hLogZLe : Real.log E.Z ≤
      40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log Support2.x := by
    have h := Real.log_le_log hZPos R.hZLe9
    rwa [Real.log_rpow hx0] at h
  have hLogXNonneg : 0 ≤ Real.log Support2.x := Real.log_nonneg hOneLeX
  have hCardLogLe : (Fintype.card E.w.D : ℝ) * Real.log Support2.q ≤
      2 * (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) * Support2.x ^ 2 *
        Real.log Support2.x := by
    have hD : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
      have h := Real.log_le_log (by positivity) E.pow_le
      rwa [Real.log_pow] at h
    have hD1 : (Fintype.card E.w.D : ℝ) ≤ Real.log E.Z := by
      have h0 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
      exact le_trans (le_mul_of_one_le_right h0 hOneLeLogP) hD
    have hQAux := Support2.log_two_mul_cube_le
    have hLogQNonneg : 0 ≤ Real.log Support2.q := le_trans (by positivity) Support2.xsq_le_log
    have h0 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
    calc (Fintype.card E.w.D : ℝ) * Real.log Support2.q ≤ Fintype.card E.w.D * (2 * Support2.x ^ 2) :=
          mul_le_mul_of_nonneg_left hQAux h0
      _ ≤ (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log Support2.x) *
            (2 * Support2.x ^ 2) := mul_le_mul_of_nonneg_right (hD1.trans hLogZLe) (by positivity)
      _ = _ := by ring
  have hOneLeHalf : (1 : ℝ) ≤ ((Support2.exponentBound / 2 : ℕ) : ℝ) := by exact_mod_cast hm1
  have hHalfLe : ((Support2.exponentBound / 2 : ℕ) : ℝ) ≤ Support2.x * Real.log Support2.x ^ 2 + 1 := by
    have h1 : ((Support2.exponentBound / 2 : ℕ) : ℝ) ≤ Support2.exponentBound := by exact_mod_cast Nat.div_le_self _ _
    have h2 : (Support2.exponentBound : ℝ) ≤ Support2.x * Real.log Support2.x ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith
  have hs : ((Support2.exponentBound / 2 : ℕ) : ℝ) * (2 * Support2.a₀) / E.P ≤ Support2.scaledWeightPerPrime p.1 := by
    have h2 : ((Support2.exponentBound / 2 : ℕ) : ℝ) * 2 ≤ Support2.exponentBound := by exact_mod_cast Nat.div_mul_le_self Support2.exponentBound 2
    show _ ≤ (Support2.exponentBound : ℝ) * Support2.a₀ / E.P
    rw [div_le_div_iff_of_pos_right hPPos, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 ha₀.le
  have hWidthNonneg : 0 ≤ Support2.scaledWeightPerPrime p.1 := by
    show 0 ≤ (Support2.exponentBound : ℝ) * Support2.a₀ / E.P
    positivity
  have hZCubeLeT : E.Z ^ 3 ≤ E.sc.T := hWithinBounds3.2.1
  have hTPos : 0 < E.sc.T := lt_of_lt_of_le (by positivity) hZCubeLeT
  obtain ⟨Pm, hPmDef⟩ : ∃ Pm : ℝ, Pm = ((Support2.exponentBound / 2 : ℕ) : ℝ) * (((Support2.exponentBound / 2 : ℕ) : ℝ) * (2 * Support2.a₀) / E.P) *
      Real.sqrt (Fintype.card E.w.D * Real.log Support2.q) := ⟨_, rfl⟩
  have hπ : ∀ (τ : L ≃ₐ[ℚ] L) (j : ℕ), norm2 (E.piSuffixProd (σ (E.frobeniusNormalize (τ, j))) (Support2.exponentBound / 2) X) ≤ Pm := fun τ j =>
    hPmDef ▸ PiSuffixNormBound.norm_piSuffixProd_le E _ (hbSigma _) (hσ _) X hX
  have hP0 : 0 ≤ Pm := le_trans (normOf_nonneg _) (hπ 1 0)
  have hy : ∀ (k : {k : R.ComponentIndex2 // R.pieceBlock k = b}) (τ : L ≃ₐ[ℚ] L) (j : ℕ),
      norm2 (E.ℛ.evalOrZero (E.weightLevelSet (ZeroDensityData2.singleDepth τ j (E.flat Support2.a₀ (R.S k.1) τ j))) Support2.q X) ≤
        Real.sqrt (E.flat Support2.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) + (E.sc.T)⁻¹ := by
    intro k τ j
    have hSizeAt : E.SizeParams Support2.exponentBound (E.weightLevelSet (ZeroDensityData2.singleDepth τ j (E.flat Support2.a₀ (R.S k.1) τ j))) Support2.q := by
      refine ⟨hOneLeQMem, hmn, hmLe, ZeroDensityData2.SliceDecomposition.hMapLevels E (fun τ' j' => ?_), hAdm⟩
      unfold ZeroDensityData2.singleDepth
      split_ifs
      · exact (hFlatSpec k τ j).trans (Nat.div_le_self _ _)
      · exact Nat.zero_le _
    have h := hR E hWithinBoundsSq Support2.exponentBound Support2.q τ j _ X hSizeAt hX
    have hu : (Real.sqrt (E.flat Support2.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η)) ^ 2 =
        (E.flat Support2.a₀ (R.S k.1) τ j : ℝ) * (E.N₁ * E.g.η) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hNEtaPos.le]
    have hInvSq : ((E.sc.T)⁻¹) ^ 2 = (E.sc.T ^ 2)⁻¹ := inv_pow _ _
    have hu0 : 0 ≤ Real.sqrt (E.flat Support2.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) := by positivity
    have hInvTNonneg : 0 ≤ (E.sc.T)⁻¹ := inv_nonneg.2 hTPos.le
    have hy0 := normOf_nonneg (E.ℛ.evalOrZero (E.weightLevelSet (ZeroDensityData2.singleDepth τ j (E.flat Support2.a₀ (R.S k.1) τ j))) Support2.q X)
    calc _ = Real.sqrt (norm2 (E.ℛ.evalOrZero (E.weightLevelSet (ZeroDensityData2.singleDepth τ j (E.flat Support2.a₀ (R.S k.1) τ j))) Support2.q X) ^ 2) :=
          (Real.sqrt_sq hy0).symm
      _ ≤ Real.sqrt ((Real.sqrt (E.flat Support2.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) + (E.sc.T)⁻¹) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [add_sq, hu, hInvSq]
          linarith [mul_nonneg hu0 hInvTNonneg]
      _ = _ := Real.sqrt_sq (add_nonneg hu0 hInvTNonneg)
  have hsum : ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b}, ∑ τ, ∑ j ∈ Finset.range E.index7,
      norm2 (E.ℛ.evalOrZero (E.weightLevelSet (ZeroDensityData2.singleDepth τ j (E.flat Support2.a₀ (R.S k.1) τ j))) Support2.q X) *
        norm2 (E.piSuffixProd (σ (E.frobeniusNormalize (τ, j))) (Support2.exponentBound / 2) X) ≤
      (∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.index7,
          Real.sqrt (E.flat Support2.a₀ (R.S k.1) τ j)) * (Real.sqrt (E.N₁ * E.g.η) * Pm) +
        (Fintype.card {k : R.ComponentIndex2 // R.pieceBlock k = b} : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          ((E.index7 : ℝ) * ((E.sc.T)⁻¹ * Pm))) := by
    calc _ ≤ ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.index7,
          (Real.sqrt (E.flat Support2.a₀ (R.S k.1) τ j) * (Real.sqrt (E.N₁ * E.g.η) * Pm) + (E.sc.T)⁻¹ * Pm) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => ?_
          have h := mul_le_mul (hy k τ j) (hπ τ j) (normOf_nonneg _)
            (add_nonneg (by positivity) (inv_nonneg.2 hTPos.le))
          exact h.trans (le_of_eq (by ring))
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_range,
          Finset.card_univ, nsmul_eq_mul]
  have hq3 : (1 : ℝ) ≤ 2 * (R.q₀ : ℝ) ^ 3 := by
    have := one_le_pow₀ (n := 3) hOneLeQ
    linarith
  have hRatioNonneg : 0 ≤ Real.log (2 * (R.q₀ : ℝ) ^ 3) / (E.N₁ * E.g.η) :=
    div_nonneg (Real.log_nonneg hq3) hNEtaPos.le
  have hClosureBound := SqrtProfileSum.sum_sqrt_disjoint_profiles_le (G := L ≃ₐ[ℚ] L) E.index7 (Support2.exponentBound / 2)
    (fun (k : {k : R.ComponentIndex2 // R.pieceBlock k = b}) τ j => E.flat Support2.a₀ (R.S k.1) τ j) _ hFlatSpec hdisj
    (fun k τ j h => HeightLogEstimates.index_succ_le_log_ratio E hβ ha₀ (by linarith) (hpc k.1 τ j h).2) hRatioNonneg
  have hcard : (Fintype.card {k : R.ComponentIndex2 // R.pieceBlock k = b} : ℝ) ≤ E.Z :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hComponentBound
  have hClosureLeZ : (E.index7 : ℝ) ≤ E.Z := by
    have h1 : (E.g.K : ℝ) ≤ E.Z := E.hKLe12
    have h2 : (E.g.K : ℝ) = E.N₁ * E.index7 := by exact_mod_cast E.primeField
    have h3 : (0 : ℝ) ≤ E.index7 := Nat.cast_nonneg _
    rw [h2] at h1
    exact le_trans (le_mul_of_one_le_left h3 (by linarith)) h1
  have hInvSqrtNonneg : 0 ≤ (Real.sqrt E.N₁)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hSqrtPos : 0 < Real.sqrt (E.N₁ * E.g.η) := Real.sqrt_pos.2 hNEtaPos
  have hs0 : 0 ≤ ((Support2.exponentBound / 2 : ℕ) : ℝ) * (2 * Support2.a₀) / E.P :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hPPos.le
  have hsF : Real.sqrt ((Support2.exponentBound / 2 : ℕ) : ℝ) ≤ ((Support2.exponentBound / 2 : ℕ) : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith : ((Support2.exponentBound / 2 : ℕ) : ℝ) ≤ ((Support2.exponentBound / 2 : ℕ) : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by linarith))
  have hSqrtComparison2 := Real.sqrt_le_sqrt hCardLogLe
  have hBoundMain := HeightLogEstimates.scaled_product_le_of_factor_bounds (iN := (Real.sqrt E.N₁)⁻¹) (cN := Real.sqrt (E.N₁ * E.g.η)) (Pm := Pm)
    (Sf := ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.index7,
      Real.sqrt (E.flat Support2.a₀ (R.S k.1) τ j))
    (J := Real.log (2 * (R.q₀ : ℝ) ^ 3) / (E.N₁ * E.g.η)) (L₀ := Real.log (2 * (R.q₀ : ℝ) ^ 3))
    hInvSqrtNonneg hSqrtPos hClosureBound (by rw [Real.mul_self_sqrt hNEtaPos.le]) hBoundA (Nat.cast_nonneg _) (Real.log_nonneg hq3) hLogQ0Le
    (Real.sqrt_nonneg _) hsF hHalfLe hPmDef hs0 hs (Real.sqrt_nonneg _) hSqrtComparison2 hA1
  have hInvZLe : E.Z⁻¹ ≤ Support2.x ^ (-120 : ℝ) := by
    rw [Real.rpow_neg hx0.le]
    exact inv_anti₀ (by positivity) hXPowLeZ4
  have hBoundAux := HeightLogEstimates.scaled_product_le (iN := (Real.sqrt E.N₁)⁻¹)
    (fiberCard := (Fintype.card {k : R.ComponentIndex2 // R.pieceBlock k = b} : ℝ)) (index7 := (E.index7 : ℝ)) (Pm := Pm)
    hInvSqrtNonneg hEstimateRight (Nat.cast_nonneg _) hcard (Nat.cast_nonneg _) (Nat.cast_nonneg _) hClosureLeZ hOneLeZ hZCubeLeT hInvZLe hPmDef
      (by linarith) hHalfLe hs0 hs (Real.sqrt_nonneg _) hSqrtComparison2 hA2
  have hBetaZLe : E.g.β * (E.Z ^ k')⁻¹ ≤ Support2.scaledWeightPerPrime p.1 * (Support2.x ^ (-8 : ℝ) / 8) := by
    have hz : (E.Z ^ k')⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeZ)
    have hBetaNonneg : 0 ≤ E.g.β := E.g.betaPos.le
    have hQ0Pos : (0 : ℝ) < R.q₀ := by linarith
    have h80 : ((R.q₀ : ℝ))⁻¹ ≤ Support2.x ^ (-80 : ℝ) := by
      rw [Real.rpow_neg hx0.le]
      apply inv_anti₀ (by positivity)
      have hc0 : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
      have h1 : Support2.x ^ (80 : ℝ) ≤ Support2.x ^ ((a + 12) * cH + 10 * (a + 8)) :=
        Real.rpow_le_rpow_of_exponent_le hOneLeX (by linarith)
      exact h1.trans R.hqZeroLower
    have hAZeroDivSqLe : Support2.a₀ / (R.q₀ : ℝ) ^ 2 ≤ Support2.scaledWeightPerPrime p.1 := by
      show _ ≤ (Support2.exponentBound : ℝ) * Support2.a₀ / E.P
      have hm : (1 : ℝ) ≤ Support2.exponentBound := by exact_mod_cast hOneLeQMem
      calc Support2.a₀ / (R.q₀ : ℝ) ^ 2 ≤ Support2.a₀ / E.P := div_le_div_of_nonneg_left ha₀.le hPPos hPLeQ0Sq
        _ ≤ (Support2.exponentBound : ℝ) * Support2.a₀ / E.P := by
          rw [mul_div_assoc]
          exact le_mul_of_one_le_left (div_nonneg ha₀.le hPPos.le) hm
    have heq : E.g.β = Support2.a₀ / (R.q₀ : ℝ) ^ 2 * (R.q₀ : ℝ)⁻¹ := by
      rw [hβ]
      field_simp
      try ring
    calc E.g.β * (E.Z ^ k')⁻¹ ≤ E.g.β * 1 := mul_le_mul_of_nonneg_left hz hBetaNonneg
      _ = Support2.a₀ / (R.q₀ : ℝ) ^ 2 * (R.q₀ : ℝ)⁻¹ := by rw [mul_one, heq]
      _ ≤ Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-80 : ℝ) := mul_le_mul hAZeroDivSqLe h80 (inv_nonneg.2 hQ0Pos.le) hWidthNonneg
      _ ≤ Support2.scaledWeightPerPrime p.1 * (Support2.x ^ (-8 : ℝ) / 8) := mul_le_mul_of_nonneg_left hABound hWidthNonneg
  have hWidthXNonneg : 0 ≤ Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) := mul_nonneg hWidthNonneg (Real.rpow_nonneg hx0.le _)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hsum hInvSqrtNonneg) le_rfl) ?_
  rw [mul_add]
  linarith

end ZetaTheory.LocalCoverAssembly

end
