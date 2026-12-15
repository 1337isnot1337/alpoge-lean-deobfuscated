/- Reading edition
Establishes lower bounds for the Gram pairing of a generic fibre with an opposite cell,
allowing errors depending on the coordinate count and approximation tolerance.
-/

module

public import P.Zeta.O.OppositeCellStability
public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.Zeta.E.EndomorphismOrderSumBounds
public import P.Zeta.S.StabilizerAndSumHelpers
public import P.Zeta.G.GenericFibreStabilizerComparison

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.GradedFamilies2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem opposite_cell_gram_lower (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D D₁ : LocalModels.Data2 w.A.M k, (∀ u, D.g u = shear6 (ν u)) → (∀ u, D₁.g u = shear6 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ≤ e₀) → (∀ u, D₁.R u = R) →
      (∀ u, D₁.z u = LocalModels.normalizeTrunc R (σ' • (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z))) →
        pairing2 (D₁.supportFiltration.eval2 ((s : ℚ), 1)) ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) := by
  obtain ⟨c₀, -, hSetEq8⟩ := ScaledTruncationBounds.exists_truncation_scale_bounds hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hSizeLe17 hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ hmLeTheta hThetaSpec10 J k ν hν hk
    hKBound15 hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLe4 R hR1 hRLeGPow2 hRAux3 B' Z hNondegPair11 e₀ he₀ s hSLe5 hs D D₁ hGEq15 hGCast hDz hChartAux2 hCastEq5
  obtain ⟨hU, hA1, hA2, hABound8, hBBound8, hF, hNormN, hNormQ, hEpsAux, hLoLe8, hCBound7, hT, hε0, hkAux4⟩ :=
    hSetEq8 c hc w sc g hSizeLe17 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ hmLeTheta hThetaSpec10 J σ' hσ1 hSigmaLeLo R hRLeGPow2 B' Z hNondegPair11
  have hDataZ : Uniform2 Z := Uniform2.comp hNondegPair11 (TransferCertificate.snd_isBalanced (Φ := Box Q) (Γ := Box N))
  have hB : Uniform2 B' := Uniform2.comp hNondegPair11 (TransferCertificate.fst_isBalanced (Γ := Box Q) (Φ := Box N))
  obtain ⟨hUMem7, hWitnessMem, hUSpec5, -⟩ := hU s hSLe5
  have hOneLeSigma3 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hOneLe29 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hSigmaNonneg8 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : norm2 ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))) ≤
      norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := NormEstimates.norm_le_norm_add_box_dist ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o)))
      ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) (partitionValue w.A.toEquivariantModel B')
    linarith
  have hFixedSmul3 : Invariant2 B' (σ' • partitionValue w.A.toEquivariantModel B') := (stabilizer_fixed_closed_subcone B').1.smul σ' _ (partitionElement_fixedByStabilizer hB.1)
  have hCover18 : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z ⊞₂ σ' • partitionValue w.A.toEquivariantModel B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      norm2 y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := StabilizerAndSumHelpers.normFromZero_le_add_dist y (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z ⊞₂ σ' • partitionValue w.A.toEquivariantModel B')
    have e2 := NormEstimates.normFromZero_boxAdd_le (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) (σ' • partitionValue w.A.toEquivariantModel B')
    rw [normOf_smul, normOf_smul] at e2
    have hExpEqPow2 := mul_le_mul_of_nonneg_left (hU u hu).2.1 hSigmaNonneg8
    have hMulEq12 := mul_le_mul_of_nonneg_left hF hSigmaNonneg8
    linarith
  have hKSigmaPrimeNonneg : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left hEpsAux hKSigmaPrimeNonneg
  have h1 : ∀ u, dist (D₁.z u) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z ⊞₂ σ' • partitionValue w.A.toEquivariantModel B') ≤
      1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ := fun u => by
    rw [hCastEq5 u]; exact (hU (ν u) (hNuAbsLe2 u)).2.2.2
  have core := GenericFiberPerturbationBound.gram_genericFiber_perturbed_le (δ₁ := fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) hν hs hNondegPair11 D D₁ hGEq15 hGCast
    (fun u => σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) (fun _ => σ' • partitionValue w.A.toEquivariantModel B')
    (fun u => (stabilizer_fixed_closed_subcone Z).1.smul σ' _ ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).fix Z hDataZ)) (fun _ => hFixedSmul3) hDz h1
    ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))) ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z)
    ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).fix Z hDataZ) ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).mean Z hDataZ) hUMem7
  have hsum : ∑ _u : Fin k, (1 + 3 * (σ' : ℝ) * (sc.T ^ (c₁ + 3))⁻¹) = k + 3 * k * σ' * (sc.T ^ (c₁ + 3))⁻¹ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hGenericFiberNormLe : norm2 (D₁.supportFiltration.eval2 ((s : ℚ), 1)) ≤
      ∑ _u : Fin k, (1 + 3 * (σ' : ℝ) * (sc.T ^ (c₁ + 3))⁻¹) + 3 * k * σ' * sc.T := by
    have e1 := NormEstimates.genericFiber_norm_le_sum D₁ hp0
    have e2 : ∑ u, norm2 (D₁.z u) ≤ ∑ _u : Fin k, ((1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T) :=
      Finset.sum_le_sum fun u _ => hCover18 (ν u) (hNuAbsLe2 u) _ (h1 u)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e2 ⊢
    have hExpEqPow2 : (k : ℝ) * (2 * σ' * sc.T) ≤ 3 * k * σ' * sc.T := by nlinarith [hT]
    linarith
  have hKey19 := GenericFiberPerturbationBound.perturbation_error_sum_le (k := k) (K := k) (M := Fintype.card σ) (c := c) (e₀ := e₀) (D := 3)
    hOneLe29 (Nat.cast_nonneg k) (by linarith) (normOf_nonneg _) hWitnessMem hUSpec5 hA1 hA2 hABound8 hBBound8 hCBound7 hε0.le hkAux4 hOneLeSigma3 hT he₀
    (by norm_num) (by norm_num) (normOf_nonneg _) hnx (by rw [hsum]) hGenericFiberNormLe
  linarith

theorem generic_fibre_opposite_gram_bound (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D D₁ : LocalModels.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = shear6 (ν u)) →
      (∀ u : Fin k, D₁.g u.castSucc = shear6 (ν u)) → D.g (Fin.last k) = shear6 v → D₁.g (Fin.last k) = shear6 v →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ≤ e₀) →
      dist (D.z (Fin.last k)) (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v Z)) ≤ e₀ → (∀ u, D₁.R u = R) →
      (∀ u : Fin k, D₁.z u.castSucc = LocalModels.normalizeTrunc R (σ' • (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z))) →
      D₁.z (Fin.last k) = LocalModels.normalizeTrunc R (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v Z) ⊞₂
        lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v B')) →
        pairing2 (D₁.supportFiltration.eval2 ((s : ℚ), 1)) ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) := by
  obtain ⟨c₀, -, hSetEq8⟩ := ScaledTruncationBounds.exists_truncation_scale_bounds hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hSizeLe17 hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ hmLeTheta hThetaSpec10 J k ν hν hk
    hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLe4 R hR1 hRLeGPow2 hRAux3 B' Z hNondegPair11 e₀ he₀ s hSLe5 hs v hWitness hValAux4 hSqrtPos D D₁ hGEq15 hGCast hTransferAux2 hGPrimeLast hDz hPartitionAux2
    hChartAux2 hCastEq5 hLastEq
  obtain ⟨hU, hA1, hA2, hABound8, hBBound8, hF, hNormN, hNormQ, hEpsAux, hLoLe8, hCBound7, hT, hε0, hkAux4⟩ :=
    hSetEq8 c hc w sc g hSizeLe17 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ hmLeTheta hThetaSpec10 J σ' hσ1 hSigmaLeLo R hRLeGPow2 B' Z hNondegPair11
  have hDataZ : Uniform2 Z := Uniform2.comp hNondegPair11 (TransferCertificate.snd_isBalanced (Φ := Box Q) (Γ := Box N))
  have hB : Uniform2 B' := Uniform2.comp hNondegPair11 (TransferCertificate.fst_isBalanced (Γ := Box Q) (Φ := Box N))
  obtain ⟨hUMem7, hWitnessMem, hUSpec5, -⟩ := hU s hSLe5
  have hOneLeSigma3 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hOneLe29 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hSigmaNonneg8 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : norm2 ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))) ≤
      norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := NormEstimates.norm_le_norm_add_box_dist ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o)))
      ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) (partitionValue w.A.toEquivariantModel B')
    linarith
  have hFixedSmul3 : Invariant2 B' (σ' • partitionValue w.A.toEquivariantModel B') := (stabilizer_fixed_closed_subcone B').1.smul σ' _ (partitionElement_fixedByStabilizer hB.1)
  have hCover18 : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z ⊞₂ σ' • partitionValue w.A.toEquivariantModel B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      norm2 y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := StabilizerAndSumHelpers.normFromZero_le_add_dist y (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z ⊞₂ σ' • partitionValue w.A.toEquivariantModel B')
    have e2 := NormEstimates.normFromZero_boxAdd_le (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) (σ' • partitionValue w.A.toEquivariantModel B')
    rw [normOf_smul, normOf_smul] at e2
    have hExpEqPow2 := mul_le_mul_of_nonneg_left (hU u hu).2.1 hSigmaNonneg8
    have hMulEq12 := mul_le_mul_of_nonneg_left hF hSigmaNonneg8
    linarith
  have hKSigmaPrimeNonneg : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left hEpsAux hKSigmaPrimeNonneg
  have hTPos4 : (0 : ℝ) ≤ sc.T := by linarith
  have hScalarCondition : 0 ≤ lo := by linarith
  have hFourLe12 : 4 * lo ≤ k * σ' := by linarith
  have hn1 : norm2 (partitionValue w.A.toEquivariantModel (shearedUpper e v Z)) ≤ sc.T := hNormN (fun (z : Box N) π => e.shearMatrix v z (e.up π))
  have hn2 : norm2 (partitionValue w.A.toEquivariantModel (shearedUpper e v B')) ≤ sc.T := hNormQ (fun (z : Box Q) π => e.shearMatrix v z (e.up π))
  have hScaledLogLeR : ((lo.toNNReal : ℝ≥0) : ℝ) * (2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹)))) ≤ R := by
    rw [Real.coe_toNNReal _ hScalarCondition]
    have hGNonneg : 0 ≤ sc.G := by linarith [sc.threshold_le_half]
    have e1 := mul_le_mul_of_nonneg_left hLoLe8 hScalarCondition
    have e2 : lo * sc.G ≤ (σ' + hi) * sc.G := mul_le_mul_of_nonneg_right (by linarith) hGNonneg
    linarith
  have hlast := ScaledTruncationBounds.dist_trunc_scaled_partition_sum_le (StabilizerAndSumHelpers.loc_comp hDataZ.1 (fun (z : Box N) π => e.shearMatrix v z (e.up π))) (StabilizerAndSumHelpers.loc_comp hB.1 (fun (z : Box Q) π => e.shearMatrix v z (e.up π)))
    (by linarith) hε0 hkAux4 hn1 hn2 lo.toNNReal hScaledLogLeR
  obtain ⟨ν', hCastSucc, hNuLast⟩ : ∃ ν' : Fin (k + 1) → ℤ, (∀ u : Fin k, ν' u.castSucc = ν u) ∧ ν' (Fin.last k) = v :=
    ⟨Fin.lastCases (motive := fun _ => ℤ) v ν, fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hν' : Function.Injective ν' := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j => rw [hNuLast, hCastSucc] at hab; exact absurd hab.symm (hValAux4 j)
    | cast i =>
      induction b using Fin.lastCases with
      | last => rw [hNuLast, hCastSucc] at hab; exact absurd hab (hValAux4 i)
      | cast j => rw [hCastSucc, hCastSucc] at hab; rw [hν hab]
  have hs' : ∀ u, s ≠ ν' u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hNuLast]; exact hSqrtPos
    | cast j => rw [hCastSucc]; exact hs j
  have hGEq : ∀ u, D.g u = shear6 (ν' u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hNuLast]; exact hTransferAux2
    | cast j => rw [hCastSucc]; exact hGEq15 j
  have hGNuPrime : ∀ u, D₁.g u = shear6 (ν' u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hNuLast]; exact hGPrimeLast
    | cast j => rw [hCastSucc]; exact hGCast j
  obtain ⟨P, hPc, hPl⟩ : ∃ P : Fin (k + 1) → w.A.M.F,
      (∀ u : Fin k, P u.castSucc = σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ∧
      P (Fin.last k) = lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v Z) :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v Z))
      (fun u => σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨chain4, hCastSpec, hQl⟩ : ∃ chain4 : Fin (k + 1) → w.A.M.F, (∀ u : Fin k, chain4 u.castSucc = σ' • partitionValue w.A.toEquivariantModel B') ∧
      chain4 (Fin.last k) = lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v B') :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (lo.toNNReal • partitionValue w.A.toEquivariantModel (shearedUpper e v B'))
      (fun _ => σ' • partitionValue w.A.toEquivariantModel B'), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨radius4, hRadiusSpec4, hDeltaSpec5⟩ : ∃ radius4 : Fin (k + 1) → ℝ, (∀ u : Fin k, radius4 u.castSucc = 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      radius4 (Fin.last k) = 1 + 4 * lo * (sc.T ^ (c₁ + 3))⁻¹ :=
    ⟨Fin.lastCases (motive := fun _ => ℝ) (1 + 4 * lo * (sc.T ^ (c₁ + 3))⁻¹)
      (fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hP : ∀ u, Invariant2 Z (P u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact StabilizerAndSumHelpers.fixedByStabilizer_smul_partitionElem hDataZ.1 (fun (z : Box N) π => e.shearMatrix v z (e.up π)) _
    | cast j => rw [hPc j]; exact (stabilizer_fixed_closed_subcone Z).1.smul σ' _ ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν j) N).fix Z hDataZ)
  have hQ : ∀ u, Invariant2 B' (chain4 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hQl]; exact StabilizerAndSumHelpers.fixedByStabilizer_smul_partitionElem hB.1 (fun (z : Box Q) π => e.shearMatrix v z (e.up π)) _
    | cast j => rw [hCastSpec j]; exact hFixedSmul3
  have h0 : ∀ u, dist (D.z u) (P u) ≤ e₀ := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact hPartitionAux2
    | cast j => rw [hPc j]; exact hDz j
  have h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ chain4 u) ≤ radius4 u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      rw [hPl, hQl, hDeltaSpec5, hLastEq]
      refine le_trans hlast ?_
      rw [Real.coe_toNNReal _ hScalarCondition]
      linarith
    | cast j => rw [hPc j, hCastSpec j, hRadiusSpec4 j, hCastEq5 j]; exact (hU (ν j) (hNuAbsLe2 j)).2.2.2
  have core := GenericFiberPerturbationBound.gram_genericFiber_perturbed_le hν' hs' hNondegPair11 D D₁ hGEq hGNuPrime P chain4 hP hQ h0 h1
    ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))) ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z)
    ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).fix Z hDataZ) ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).mean Z hDataZ) hUMem7
  have hCastNormBound : ∀ j : Fin k, norm2 (D₁.z j.castSucc) ≤ radius4 j.castSucc + 2 * σ' * sc.T := by
    intro j
    have e1 := h1 j.castSucc
    rw [hPc j, hCastSpec j, hRadiusSpec4 j] at e1
    rw [hRadiusSpec4 j]
    exact hCover18 (ν j) (hNuAbsLe2 j) _ e1
  have hLastNormBound : norm2 (D₁.z (Fin.last k)) ≤ radius4 (Fin.last k) + 2 * lo * sc.T := by
    have e1 := StabilizerAndSumHelpers.normFromZero_le_add_dist (D₁.z (Fin.last k)) (P (Fin.last k) ⊞₂ chain4 (Fin.last k))
    have e2 := NormEstimates.normFromZero_boxAdd_le (P (Fin.last k)) (chain4 (Fin.last k))
    have hExpEqPow2 : norm2 (P (Fin.last k)) ≤ lo * sc.T := by
      rw [hPl, normOf_smul, Real.coe_toNNReal _ hScalarCondition]; exact mul_le_mul_of_nonneg_left hn1 hScalarCondition
    have hMulEq12 : norm2 (chain4 (Fin.last k)) ≤ lo * sc.T := by
      rw [hQl, normOf_smul, Real.coe_toNNReal _ hScalarCondition]; exact mul_le_mul_of_nonneg_left hn2 hScalarCondition
    linarith [h1 (Fin.last k)]
  have hRadiusBound11 := StabilizerAndSumHelpers.sum_delta_and_norm_le radius4 (fun u => norm2 (D₁.z u)) hSigmaNonneg8 hε0.le hTPos4 hScalarCondition hFourLe12 hRadiusSpec4 hDeltaSpec5 hCastNormBound hLastNormBound
  have hGenericFiberNormLe := (NormEstimates.genericFiber_norm_le_sum D₁ hp0).trans hRadiusBound11.2
  have hKey19 := GenericFiberPerturbationBound.perturbation_error_sum_le (k := k) (K := ((k + 1 : ℕ) : ℝ)) (M := Fintype.card σ) (c := c)
    (e₀ := e₀) (D := 4) hOneLe29 (Nat.cast_nonneg _) (by push_cast; exact le_refl _) (normOf_nonneg _) hWitnessMem hUSpec5 hA1 hA2
    hABound8 hBBound8 hCBound7 hε0.le hkAux4 hOneLeSigma3 hT he₀ (by norm_num) (by norm_num) (normOf_nonneg _) hnx hRadiusBound11.1 hGenericFiberNormLe
  linarith

theorem opposite_cell_gram_lower_with_error (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D D₁ : LocalModels.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = shear6 (ν u)) →
      (∀ u : Fin k, D₁.g u.castSucc = shear6 (ν u)) → D.g (Fin.last k) = LocalModels.chartMatrix OnePoint.infty →
      D₁.g (Fin.last k) = LocalModels.chartMatrix OnePoint.infty →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ≤ e₀) →
      dist (D.z (Fin.last k)) (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z)) ≤ e₀ → (∀ u, D₁.R u = R) →
      (∀ u : Fin k, D₁.z u.castSucc = LocalModels.normalizeTrunc R (σ' • (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z))) →
      D₁.z (Fin.last k) = LocalModels.normalizeTrunc R (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂
        hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e B')) →
        pairing2 (D₁.supportFiltration.eval2 ((s : ℚ), 1)) ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) := by
  obtain ⟨c₀, -, hSetEq8⟩ := ScaledTruncationBounds.exists_truncation_scale_bounds hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hSizeLe17 hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ hmLeTheta hThetaSpec10 J k ν hν hk
    hNuAbsLe2 σ' hσ1 hSigmaLeLo hFourHiLe4 R hR1 hRLeGPow2 hRAux3 B' Z hNondegPair11 e₀ he₀ s hSLe5 hs D D₁ hGEq15 hGCast hTransferAux2 hGPrimeLast hDz hPartitionAux2
    hChartAux2 hCastEq5 hLastEq
  obtain ⟨hU, hA1, hA2, hABound8, hBBound8, hF, hNormN, hNormQ, hEpsAux, hLoLe8, hCBound7, hT, hε0, hkAux4⟩ :=
    hSetEq8 c hc w sc g hSizeLe17 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ hmLeTheta hThetaSpec10 J σ' hσ1 hSigmaLeLo R hRLeGPow2 B' Z hNondegPair11
  have hDataZ : Uniform2 Z := Uniform2.comp hNondegPair11 (TransferCertificate.snd_isBalanced (Φ := Box Q) (Γ := Box N))
  have hB : Uniform2 B' := Uniform2.comp hNondegPair11 (TransferCertificate.fst_isBalanced (Γ := Box Q) (Φ := Box N))
  obtain ⟨hUMem7, hWitnessMem, hUSpec5, -⟩ := hU s hSLe5
  have hOneLeSigma3 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hOneLe29 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hSigmaNonneg8 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : norm2 ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))) ≤
      norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := NormEstimates.norm_le_norm_add_box_dist ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o)))
      ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z) (partitionValue w.A.toEquivariantModel B')
    linarith
  have hFixedSmul3 : Invariant2 B' (σ' • partitionValue w.A.toEquivariantModel B') := (stabilizer_fixed_closed_subcone B').1.smul σ' _ (partitionElement_fixedByStabilizer hB.1)
  have hCover18 : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z ⊞₂ σ' • partitionValue w.A.toEquivariantModel B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      norm2 y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := StabilizerAndSumHelpers.normFromZero_le_add_dist y (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z ⊞₂ σ' • partitionValue w.A.toEquivariantModel B')
    have e2 := NormEstimates.normFromZero_boxAdd_le (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) (σ' • partitionValue w.A.toEquivariantModel B')
    rw [normOf_smul, normOf_smul] at e2
    have hExpEqPow2 := mul_le_mul_of_nonneg_left (hU u hu).2.1 hSigmaNonneg8
    have hMulEq12 := mul_le_mul_of_nonneg_left hF hSigmaNonneg8
    linarith
  have hKSigmaPrimeNonneg : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left hEpsAux hKSigmaPrimeNonneg
  have hTPos4 : (0 : ℝ) ≤ sc.T := by linarith
  have hScalarCondition : 0 ≤ hi := by linarith
  have hFourLe12 : 4 * hi ≤ k * σ' := by linarith
  have hn1 : norm2 (partitionValue w.A.toEquivariantModel (restrictLower e Z)) ≤ sc.T := hNormN (fun (z : Box N) (x : Pl ⊕ Rest) => z (lowerIndex e x))
  have hn2 : norm2 (partitionValue w.A.toEquivariantModel (restrictLower e B')) ≤ sc.T := hNormQ (fun (z : Box Q) (x : Pl ⊕ Rest) => z (lowerIndex e x))
  have hScaledLogLeR : ((hi.toNNReal : ℝ≥0) : ℝ) * (2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹)))) ≤ R := by
    rw [Real.coe_toNNReal _ hScalarCondition]
    have hGNonneg : 0 ≤ sc.G := by linarith [sc.threshold_le_half]
    have e1 := mul_le_mul_of_nonneg_left hLoLe8 hScalarCondition
    have e2 : hi * sc.G ≤ (σ' + hi) * sc.G := mul_le_mul_of_nonneg_right (by linarith) hGNonneg
    linarith
  have hlast := ScaledTruncationBounds.dist_trunc_scaled_partition_sum_le (StabilizerAndSumHelpers.loc_comp hDataZ.1 (fun (z : Box N) (x : Pl ⊕ Rest) => z (lowerIndex e x))) (StabilizerAndSumHelpers.loc_comp hB.1 (fun (z : Box Q) (x : Pl ⊕ Rest) => z (lowerIndex e x)))
    (by linarith) hε0 hkAux4 hn1 hn2 hi.toNNReal hScaledLogLeR
  obtain ⟨P, hPc, hPl⟩ : ∃ P : Fin (k + 1) → w.A.M.F,
      (∀ u : Fin k, P u.castSucc = σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ∧
      P (Fin.last k) = hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z) :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z))
      (fun u => σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨chain4, hCastSpec, hQl⟩ : ∃ chain4 : Fin (k + 1) → w.A.M.F, (∀ u : Fin k, chain4 u.castSucc = σ' • partitionValue w.A.toEquivariantModel B') ∧
      chain4 (Fin.last k) = hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e B') :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e B'))
      (fun _ => σ' • partitionValue w.A.toEquivariantModel B'), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨radius4, hRadiusSpec4, hDeltaSpec5⟩ : ∃ radius4 : Fin (k + 1) → ℝ, (∀ u : Fin k, radius4 u.castSucc = 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      radius4 (Fin.last k) = 1 + 4 * hi * (sc.T ^ (c₁ + 3))⁻¹ :=
    ⟨Fin.lastCases (motive := fun _ => ℝ) (1 + 4 * hi * (sc.T ^ (c₁ + 3))⁻¹)
      (fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hP : ∀ u, Invariant2 Z (P u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact StabilizerAndSumHelpers.fixedByStabilizer_smul_partitionElem hDataZ.1 (fun (z : Box N) (x : Pl ⊕ Rest) => z (lowerIndex e x)) _
    | cast j => rw [hPc j]; exact (stabilizer_fixed_closed_subcone Z).1.smul σ' _ ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν j) N).fix Z hDataZ)
  have hQ : ∀ u, Invariant2 B' (chain4 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hQl]; exact StabilizerAndSumHelpers.fixedByStabilizer_smul_partitionElem hB.1 (fun (z : Box Q) (x : Pl ⊕ Rest) => z (lowerIndex e x)) _
    | cast j => rw [hCastSpec j]; exact hFixedSmul3
  have h0 : ∀ u, dist (D.z u) (P u) ≤ e₀ := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact hPartitionAux2
    | cast j => rw [hPc j]; exact hDz j
  have h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ chain4 u) ≤ radius4 u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      rw [hPl, hQl, hDeltaSpec5, hLastEq]
      refine le_trans hlast ?_
      rw [Real.coe_toNNReal _ hScalarCondition]
      linarith
    | cast j => rw [hPc j, hCastSpec j, hRadiusSpec4 j, hCastEq5 j]; exact (hU (ν j) (hNuAbsLe2 j)).2.2.2
  have core := GenericFibreComparison.translation_infty_fibre_gram_le hν hs hNondegPair11 D D₁ hGEq15 hGCast hTransferAux2 hGPrimeLast P chain4 hP hQ h0 h1
    ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))) ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).Y Z)
    ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).fix Z hDataZ) ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s N).mean Z hDataZ) hUMem7
  have hCastNormBound : ∀ j : Fin k, norm2 (D₁.z j.castSucc) ≤ radius4 j.castSucc + 2 * σ' * sc.T := by
    intro j
    have e1 := h1 j.castSucc
    rw [hPc j, hCastSpec j, hRadiusSpec4 j] at e1
    rw [hRadiusSpec4 j]
    exact hCover18 (ν j) (hNuAbsLe2 j) _ e1
  have hLastNormBound : norm2 (D₁.z (Fin.last k)) ≤ radius4 (Fin.last k) + 2 * hi * sc.T := by
    have e1 := StabilizerAndSumHelpers.normFromZero_le_add_dist (D₁.z (Fin.last k)) (P (Fin.last k) ⊞₂ chain4 (Fin.last k))
    have e2 := NormEstimates.normFromZero_boxAdd_le (P (Fin.last k)) (chain4 (Fin.last k))
    have hExpEqPow2 : norm2 (P (Fin.last k)) ≤ hi * sc.T := by
      rw [hPl, normOf_smul, Real.coe_toNNReal _ hScalarCondition]; exact mul_le_mul_of_nonneg_left hn1 hScalarCondition
    have hMulEq12 : norm2 (chain4 (Fin.last k)) ≤ hi * sc.T := by
      rw [hQl, normOf_smul, Real.coe_toNNReal _ hScalarCondition]; exact mul_le_mul_of_nonneg_left hn2 hScalarCondition
    linarith [h1 (Fin.last k)]
  have hRadiusBound11 := StabilizerAndSumHelpers.sum_delta_and_norm_le radius4 (fun u => norm2 (D₁.z u)) hSigmaNonneg8 hε0.le hTPos4 hScalarCondition hFourLe12 hRadiusSpec4 hDeltaSpec5 hCastNormBound hLastNormBound
  have hGenericFiberNormLe := (NormEstimates.genericFiber_norm_le_sum D₁ hp0).trans hRadiusBound11.2
  have hKey19 := GenericFiberPerturbationBound.perturbation_error_sum_le (k := k) (K := ((k + 1 : ℕ) : ℝ)) (M := Fintype.card σ) (c := c)
    (e₀ := e₀) (D := 4) hOneLe29 (Nat.cast_nonneg _) (by push_cast; exact le_refl _) (normOf_nonneg _) hWitnessMem hUSpec5 hA1 hA2
    hABound8 hBBound8 hCBound7 hε0.le hkAux4 hOneLeSigma3 hT he₀ (by norm_num) (by norm_num) (normOf_nonneg _) hnx hRadiusBound11.1 hGenericFiberNormLe
  linarith

end ZetaTheory.IsAdmissibleZeta.GradedFamilies2
