/- Reading edition
Establishes opposite cell Gram lower bounds incorporating a logarithmic square root term
and an additional error proportional to the square root of the coordinate count.
-/

module

public import P.Zeta.O.OppositeCellStability
public import P.Zeta.E.EndomorphismOrderSumBounds
public import P.Zeta.O.OppositeCellNormAndGramBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.GradedFamilies2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.OppositeCellBounds

theorem opposite_cell_gram_lower_log_error (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (denominator3 : ℝ), 2 ≤ denominator3 → scaleGap e N 1 denominator3 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : SampleDomain → Box N), Uniform2 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : LocalModels.Data2 w.A.M k, (∀ u, D.g u = shear6 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ≤ e₀) →
      k * σ' * totalSelfEnergy sc.n st - levelMassDrop e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) := by
  obtain ⟨c₀, -, hC0Spec⟩ := opposite_cell_and_partition_bounds hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hSizeLe17 hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh denominator3 hLiftValid hEval13 Θ hmLeTheta hThetaSpec10 J k ν hν hk
    hKBound15 hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLe4 hΛ hEventually17 Z hZNondeg e₀ he₀ s hSLe5 hSNotNu D hGEq15 hDz
  obtain ⟨hZeroTerm, hε, hb, -⟩ := hC0Spec c hc w sc g hSizeLe17 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ hThetaSpec10 J σ' hSigmaLeLo hEventually17 Z hZNondeg
  obtain ⟨hsq, third_joint_of_generation_and_bounds, -, -⟩ := four_quantities_zero_of_profiles_zero e sc.n hZeroTerm
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeSigma2 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hHiPos : 0 ≤ hi := by linarith
  have hkAux4 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, norm2 (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    have h1 : ∑ u, norm2 (D.z u) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => norm_le_of_dist_smul_le (hDz u) (hε _ (hNuAbsLe2 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [mul_nonneg hHiPos (by linarith : (0 : ℝ) ≤ sc.T)]
  have key := generic_fiber_gram_lower_bound D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (inv_pow_succ_mul_self (by linarith) c₁) hkAux4 (hε s hSLe5)
    (hb s hSLe5) hHiPos hFourHiLe4 hS
  rw [hsq, third_joint_of_generation_and_bounds]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hHiPos (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, sub_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

theorem opposite_cell_log_gram_bound (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (denominator3 : ℝ), 2 ≤ denominator3 → scaleGap e N 1 denominator3 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : SampleDomain → Box N), Uniform2 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : LocalModels.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = shear6 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = shear6 v →
      dist (D.z (Fin.last k)) (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v Z)) ≤ e₀ →
      k * σ' * totalSelfEnergy sc.n st - levelMassDrop e sc.n st + lo * upperTotalWeight e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) := by
  obtain ⟨c₀, -, hC0Spec⟩ := opposite_cell_and_partition_bounds hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hSizeLe17 hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh denominator3 hLiftValid hEval13 Θ hmLeTheta hThetaSpec10 J k ν hν hk
    hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLe4 hΛ hEventually17 Z hZNondeg e₀ he₀ s hSLe5 hSNotNu v hWitness hValAux4 hSqrtPos D hGEq15 hDz hTransferAux2 hPartitionAux2
  obtain ⟨hZeroTerm, hε, hb, hPartitionBound3⟩ := hC0Spec c hc w sc g hSizeLe17 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ hThetaSpec10 J σ' hSigmaLeLo hEventually17 Z hZNondeg
  obtain ⟨hsq, third_joint_of_generation_and_bounds, affine_height_linear_forms_le_add_const, hDerivEst⟩ := four_quantities_zero_of_profiles_zero e sc.n hZeroTerm
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeSigma2 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hLoPos3 : 0 ≤ lo := by linarith
  have hHiPos : 0 ≤ hi := by linarith
  have hkAux4 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, norm2 (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, norm2 (D.z u.castSucc) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => norm_le_of_dist_smul_le (hDz u) (hε _ (hNuAbsLe2 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := norm_le_of_dist_smul_le hPartitionAux2 (hPartitionBound3 (fun z π => e.shearMatrix v z (e.up π)))
    rw [Real.coe_toNNReal _ hLoPos3] at h2
    have h3 : lo * sc.T ≤ hi * sc.T := mul_le_mul_of_nonneg_right hlh (by linarith)
    linarith
  have key := generic_fiber_gram_lower_bound D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (inv_pow_succ_mul_self (by linarith) c₁) hkAux4 (hε s hSLe5)
    (hb s hSLe5) hHiPos hFourHiLe4 hS
  rw [hsq, third_joint_of_generation_and_bounds, affine_height_linear_forms_le_add_const]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hHiPos (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, sub_zero, add_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

theorem fibre_opposite_gram_lower_log_error (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (denominator3 : ℝ), 2 ≤ denominator3 → scaleGap e N 1 denominator3 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : SampleDomain → Box N), Uniform2 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : LocalModels.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = shear6 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = LocalModels.chartMatrix OnePoint.infty →
      dist (D.z (Fin.last k)) (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z)) ≤ e₀ →
      k * σ' * totalSelfEnergy sc.n st + hi * lowerTotalWeight e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) := by
  obtain ⟨c₀, -, hC0Spec⟩ := opposite_cell_and_partition_bounds hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hSizeLe17 hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh denominator3 hLiftValid hEval13 Θ hmLeTheta hThetaSpec10 J k ν hν hk
    hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLe4 hΛ hEventually17 Z hZNondeg e₀ he₀ s hSLe5 hSNotNu D hGEq15 hDz hTransferAux2 hPartitionAux2
  obtain ⟨hZeroTerm, hε, hb, hPartitionBound3⟩ := hC0Spec c hc w sc g hSizeLe17 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ hThetaSpec10 J σ' hSigmaLeLo hEventually17 Z hZNondeg
  obtain ⟨hsq, third_joint_of_generation_and_bounds, affine_height_linear_forms_le_add_const, hDerivEst⟩ := four_quantities_zero_of_profiles_zero e sc.n hZeroTerm
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeSigma2 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hLoPos3 : 0 ≤ lo := by linarith
  have hHiPos : 0 ≤ hi := by linarith
  have hkAux4 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, norm2 (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, norm2 (D.z u.castSucc) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => norm_le_of_dist_smul_le (hDz u) (hε _ (hNuAbsLe2 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := norm_le_of_dist_smul_le hPartitionAux2 (hPartitionBound3 (fun z x => z (lowerIndex e x)))
    rw [Real.coe_toNNReal _ hHiPos] at h2
    have h3 : hi * sc.T ≤ hi * sc.T := mul_le_mul_of_nonneg_right le_rfl (by linarith)
    linarith
  have key := generic_fiber_gram_lower_bound D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (inv_pow_succ_mul_self (by linarith) c₁) hkAux4 (hε s hSLe5)
    (hb s hSLe5) hHiPos hFourHiLe4 hS
  rw [hsq, hDerivEst]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hHiPos (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log denominator3 / denominator3) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, add_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

end ZetaTheory.IsAdmissibleZeta.GradedFamilies2
