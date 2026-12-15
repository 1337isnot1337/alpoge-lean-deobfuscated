/- Reading edition
States three variants of a lower bound for the Gram pairing between a filtration element
and opposite-cell approximants under the level induction hypotheses.
-/

module
public import P.Zeta.O.OppositeCellStability
public import P.Zeta.E.EndomorphismOrderSumBounds
public import P.Zeta.S.ShiftedFamilyLogarithmicGramBound
public import P.Zeta.S.ShearedBoxFibreGramEstimate
public import P.Zeta.A.AddedBoxGramLowerBound
public import P.Zeta.O.OppositeCellGramBounds
public import P.Zeta.O.OppositeCellLogarithmicErrorBounds
public import P.Zeta.P.ProfileEnergyBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

theorem gram_lower_bound_filtration (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (denominator3 : ℝ), 2 ≤ denominator3 → scaleGap e N 1 denominator3 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : SampleDomain → Box N), Uniform2 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : LocalModels.Data2 w.A.M k, (∀ u, D.g u = shear6 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ≤ e₀) →
      k * σ' * totalSelfEnergy sc.n st - levelMassDrop e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := GradedFamilies2.shifted_family_gram_lower_log_error hS (c₁ + 1)
  obtain ⟨modelInst, hB⟩ := GradedFamilies2.opposite_cell_gram_lower hS (c₁ + 1)
  obtain ⟨cBound2, hDataZ⟩ := GradedFamilies2.opposite_cell_gram_lower_log_error hS c₁
  refine ⟨max cH (max modelInst cBound2), ?_⟩
  intro c hc w sc g hSizeLe17 hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh denominator3 hLiftValid hEval13 Θ hmLeTheta hThetaSpec10 J k ν hν hk hKBound15 hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLe4 hΛ Z hZNondeg e₀ he₀ s hSLe5 hSNotNu D hGEq15 hDz
  have hCHLe : cH ≤ c := (le_max_left _ _).trans hc
  have hDegLe22 : modelInst ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hFixedC3 : cBound2 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases hEventually17 : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact hDataZ c hFixedC3 w sc g hSizeLe17 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh denominator3 hLiftValid hEval13 Θ hmLeTheta hThetaSpec10 J ν hν hk hKBound15 hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLe4
      hΛ hEventually17 Z hZNondeg e₀ he₀ s hSLe5 hSNotNu D hGEq15 hDz
  push_neg at hEventually17
  obtain ⟨B', hB'⟩ := EnergyBounds.exists_nondegenerate_pair_left Q Z hZNondeg
  have hTPowLower4 : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.baseLeT]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans hSizeLe17.2.2.2.1
  have hLower19 : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with hRDef
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have hRLower5 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have hRLeGPow2 : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have hOneLeSigmaPrime : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have hHiGNonneg : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have hProductLeU : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have hSigmaG : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right hSigmaG (by positivity)
    have hOneLeGPow2 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hLower19
    have hGCubeLeSeventh : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ hLower19 (by norm_num)
    have hOneLeGCube : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ hLower19
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr hTPowLower4
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have hKSigmaPrimeNonneg : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv hKSigmaPrimeNonneg
  have hHiPos : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                             linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hHiPos (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have hOneLeCardD2 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have hExpand9 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have hExpand10 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : LocalModels.Data2 w.A.M k :=
    { g := D.g, det := D.det, pairwise_first_rows_independent := D.pairwise_first_rows_independent, z := fun u => LocalModels.normalizeTrunc R (σ' • (GradedFamilies2.reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z)),
      R := fun _ => R, int := fun _ => LocalModels.boundedBy_rounded_truncation R _ }
  have h1 := hH c hCHLe w sc g hSizeLe17 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh denominator3 hLiftValid hEval13 Θ hmLeTheta hThetaSpec10 J ν hν hk hKBound15 hNuAbsLe2 σ' hσ1
    hSigmaLeLo hFourHiLe4 hΛ R hR1 hRLower5 hRLeGPow2 B' Z hB' s hSLe5 hSNotNu D₁ hGEq15 (fun _ => rfl) (fun _ => rfl)
  have h2 := hB c hDegLe22 w sc g hSizeLe17 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ hmLeTheta hThetaSpec10 J ν hν hk hKBound15 hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLe4 R
    hR1 hRLower5 hRLeGPow2 B' Z hB' e₀ he₀ s hSLe5 hSNotNu D D₁ hGEq15 hGEq15 hDz (fun _ => rfl) (fun _ => rfl)
  linarith


theorem gram_lower_bound_variant (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (denominator3 : ℝ), 2 ≤ denominator3 → scaleGap e N 1 denominator3 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : SampleDomain → Box N), Uniform2 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : LocalModels.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = shear6 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = shear6 v →
      dist (D.z (Fin.last k)) (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v Z)) ≤ e₀ →
      k * σ' * totalSelfEnergy sc.n st - levelMassDrop e sc.n st + lo * upperTotalWeight e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := GradedFamilies2.sheared_box_fibre_gram_lower hS (c₁ + 1)
  obtain ⟨modelInst, hB⟩ := GradedFamilies2.generic_fibre_opposite_gram_bound hS (c₁ + 1)
  obtain ⟨cBound2, hDataZ⟩ := GradedFamilies2.opposite_cell_log_gram_bound hS c₁
  refine ⟨max cH (max modelInst cBound2), ?_⟩
  intro c hc w sc g hSizeLe17 hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh denominator3 hLiftValid hEval13 Θ hmLeTheta hThetaSpec10 J k ν hν hk hKBound15 hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLe4 hΛ Z hZNondeg e₀ he₀ s hSLe5 hSNotNu v hv hValAux hSqrtPos D hGEq15 hDz hTransferAux2 hPartitionAux2
  have hCHLe : cH ≤ c := (le_max_left _ _).trans hc
  have hDegLe22 : modelInst ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hFixedC3 : cBound2 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases hEventually17 : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact hDataZ c hFixedC3 w sc g hSizeLe17 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh denominator3 hLiftValid hEval13 Θ hmLeTheta hThetaSpec10 J ν hν hk hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLe4
      hΛ hEventually17 Z hZNondeg e₀ he₀ s hSLe5 hSNotNu v hv hValAux hSqrtPos D hGEq15 hDz hTransferAux2 hPartitionAux2
  push_neg at hEventually17
  obtain ⟨B', hB'⟩ := EnergyBounds.exists_nondegenerate_pair_left Q Z hZNondeg
  have hTPowLower4 : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.baseLeT]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans hSizeLe17.2.2.2.1
  have hLower19 : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with hRDef
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have hRLower5 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have hRLeGPow2 : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have hOneLeSigmaPrime : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have hHiGNonneg : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have hProductLeU : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have hSigmaG : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right hSigmaG (by positivity)
    have hOneLeGPow2 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hLower19
    have hGCubeLeSeventh : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ hLower19 (by norm_num)
    have hOneLeGCube : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ hLower19
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr hTPowLower4
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have hKSigmaPrimeNonneg : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv hKSigmaPrimeNonneg
  have hHiPos : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                             linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hHiPos (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have hOneLeCardD2 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have hExpand9 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have hExpand10 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : LocalModels.Data2 w.A.M (k + 1) :=
    { g := D.g, det := D.det, pairwise_first_rows_independent := D.pairwise_first_rows_independent,
      z := fun u => LocalModels.normalizeTrunc R (Fin.lastCases (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v Z) ⊞₂ lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v B')) (fun u' => σ' • (GradedFamilies2.reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u') N).Y (pair2 B' Z)) u),
      R := fun _ => R, int := fun _ => LocalModels.boundedBy_rounded_truncation R _ }
  have hZCastSucc2 : ∀ u : Fin k, D₁.z u.castSucc = LocalModels.normalizeTrunc R (σ' • (GradedFamilies2.reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z)) := fun u => by
    simp only [D₁, Fin.lastCases_castSucc]
  have hz2 : D₁.z (Fin.last k) = LocalModels.normalizeTrunc R (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v Z) ⊞₂ lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v B')) := by
    simp only [D₁, Fin.lastCases_last]
  have h1 := hH c hCHLe w sc g hSizeLe17 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh denominator3 hLiftValid hEval13 Θ hmLeTheta hThetaSpec10 J ν hν hk hKBound15 hNuAbsLe2 σ' hσ1
    hSigmaLeLo hFourHiLe4 hΛ R hR1 hRLower5 hRLeGPow2 B' Z hB' s hSLe5 hSNotNu v hv hValAux hSqrtPos D₁ hGEq15 (fun _ => rfl) hZCastSucc2 hTransferAux2 hz2
  have h2 := hB c hDegLe22 w sc g hSizeLe17 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ hmLeTheta hThetaSpec10 J ν hν hk hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLe4 R
    hR1 hRLower5 hRLeGPow2 B' Z hB' e₀ he₀ s hSLe5 hSNotNu v hv hValAux hSqrtPos D D₁ hGEq15 hGEq15 hTransferAux2 hTransferAux2 hDz hPartitionAux2 (fun _ => rfl) hZCastSucc2 hz2
  linarith


theorem gram_lower_bound_assembled (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (denominator3 : ℝ), 2 ≤ denominator3 → scaleGap e N 1 denominator3 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : SampleDomain → Box N), Uniform2 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : LocalModels.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = shear6 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = LocalModels.chartMatrix OnePoint.infty →
      dist (D.z (Fin.last k)) (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z)) ≤ e₀ →
      k * σ' * totalSelfEnergy sc.n st + hi * lowerTotalWeight e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := GradedFamilies2.added_box_family_gram_lower hS (c₁ + 1)
  obtain ⟨modelInst, hB⟩ := GradedFamilies2.opposite_cell_gram_lower_with_error hS (c₁ + 1)
  obtain ⟨cBound2, hDataZ⟩ := GradedFamilies2.fibre_opposite_gram_lower_log_error hS c₁
  refine ⟨max cH (max modelInst cBound2), ?_⟩
  intro c hc w sc g hSizeLe17 hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh denominator3 hLiftValid hEval13 Θ hmLeTheta hThetaSpec10 J k ν hν hk hKBound15 hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLe4 hΛ Z hZNondeg e₀ he₀ s hSLe5 hSNotNu D hGEq15 hDz hTransferAux2 hPartitionAux2
  have hCHLe : cH ≤ c := (le_max_left _ _).trans hc
  have hDegLe22 : modelInst ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have hFixedC3 : cBound2 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases hEventually17 : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact hDataZ c hFixedC3 w sc g hSizeLe17 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh denominator3 hLiftValid hEval13 Θ hmLeTheta hThetaSpec10 J ν hν hk hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLe4
      hΛ hEventually17 Z hZNondeg e₀ he₀ s hSLe5 hSNotNu D hGEq15 hDz hTransferAux2 hPartitionAux2
  push_neg at hEventually17
  obtain ⟨B', hB'⟩ := EnergyBounds.exists_nondegenerate_pair_left Q Z hZNondeg
  have hTPowLower4 : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.baseLeT]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans hSizeLe17.2.2.2.1
  have hLower19 : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with hRDef
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have hRLower5 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have hRLeGPow2 : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have hOneLeSigmaPrime : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have hHiGNonneg : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have hProductLeU : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have hSigmaG : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right hSigmaG (by positivity)
    have hOneLeGPow2 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hLower19
    have hGCubeLeSeventh : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ hLower19 (by norm_num)
    have hOneLeGCube : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ hLower19
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr hTPowLower4
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have hKSigmaPrimeNonneg : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv hKSigmaPrimeNonneg
  have hHiPos : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                             linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hHiPos (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have hOneLeCardD2 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have hExpand9 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have hExpand10 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : LocalModels.Data2 w.A.M (k + 1) :=
    { g := D.g, det := D.det, pairwise_first_rows_independent := D.pairwise_first_rows_independent,
      z := fun u => LocalModels.normalizeTrunc R (Fin.lastCases (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂ hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e B')) (fun u' => σ' • (GradedFamilies2.reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u') N).Y (pair2 B' Z)) u),
      R := fun _ => R, int := fun _ => LocalModels.boundedBy_rounded_truncation R _ }
  have hZCastSucc2 : ∀ u : Fin k, D₁.z u.castSucc = LocalModels.normalizeTrunc R (σ' • (GradedFamilies2.reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z)) := fun u => by
    simp only [D₁, Fin.lastCases_castSucc]
  have hz2 : D₁.z (Fin.last k) = LocalModels.normalizeTrunc R (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂ hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e B')) := by
    simp only [D₁, Fin.lastCases_last]
  have h1 := hH c hCHLe w sc g hSizeLe17 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh denominator3 hLiftValid hEval13 Θ hmLeTheta hThetaSpec10 J ν hν hk hKBound15 hNuAbsLe2 σ' hσ1
    hSigmaLeLo hFourHiLe4 hΛ R hR1 hRLower5 hRLeGPow2 B' Z hB' s hSLe5 hSNotNu D₁ hGEq15 (fun _ => rfl) hZCastSucc2 hTransferAux2 hz2
  have h2 := hB c hDegLe22 w sc g hSizeLe17 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ hmLeTheta hThetaSpec10 J ν hν hk hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLe4 R
    hR1 hRLower5 hRLeGPow2 B' Z hB' e₀ he₀ s hSLe5 hSNotNu D D₁ hGEq15 hGEq15 hTransferAux2 hTransferAux2 hDz hPartitionAux2 (fun _ => rfl) hZCastSucc2 hz2
  linarith


end ZetaTheory.IsAdmissibleZeta
