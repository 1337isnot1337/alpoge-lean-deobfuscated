/- Reading edition
Combines valuation bounds, derivation lifts and an adapted logarithmic Jacobian to obtain
absolute value bounds for corrections associated with a controlled test family.
-/

module
public import P.Vojta.L.LogDerivativeCorrectionStatements
import P.Vojta.E.EndpointWeightAndGermBasicsPart2
import P.Vojta.L.LogDerivativeIntegralityAndTowerSizesPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly.LogDerivativeIntegrality
open Fintype (card)

theorem log_correction_of_valuation_bounds : LogCorrectionFromValuationBounds := by
  intro hCMul hSubsetF hWeight3 hHoms hDual3 hIB hPBound2 F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ hLevelSet f hτ
    hfU hfind hPreserved w C A B
  classical
  obtain ⟨hb2, hsa, hStageBound, hMemPreimage, hbasis, -, -, -, -, hJac, -, -⟩ := hLevelSet
  have hSLeA : 𝒢.s ≤ a' := hStageBound.1
  have hALeL2 : a' ≤ L := hStageBound.2.1
  have hX : 2 ≤ X := hStageBound.2.2.1
  have hX1 : 1 ≤ X := by omega
  have haPrime : 0 < a' := one_le_of_towerSize_sq_le hb2
  have hScaleLeAPrime : elimSizeBound r a ≤ a' := towerSize_le_of_sq_le hb2
  have haLe2 : a ≤ elimSizeBound r a := le_elim_size_bound r a
  have hcard := hbasis.2
  simp only [Fintype.card_fin] at hcard
  have haPrimeSpec : r ≤ a' := by omega
  have hCardBetaLe : card β ≤ a' := by omega
  have hIotaAux2 : card ι ≤ a' := by have := hMemPreimage.1; omega
  have hFamily6 : 𝒢.GridBoundary X L v :=
    ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun b i => hbasis.1.2 (Sum.inl b) i⟩
  have huF : 𝒢.GridBoundary X L u :=
    ⟨hbasis.1.1.comp Sum.inr Sum.inr_injective, fun b i => hbasis.1.2 (Sum.inr b) i⟩
  have hDerivedEstimate := cut_weight_sum_le a' L r haPrimeSpec
  obtain ⟨c1, hc1⟩ : ∃ c, c = endpointCutWeight a' 1 := ⟨_, rfl⟩
  obtain ⟨c2, hcBound3⟩ : ∃ c, c = endpointCutWeight a' 2 := ⟨_, rfl⟩
  obtain ⟨finiteness_branch_of_auxiliary_results, hc3⟩ : ∃ c, c = endpointCutWeight a' 3 := ⟨_, rfl⟩
  obtain ⟨slotLabels, hcFour⟩ : ∃ c, c = endpointCutWeight a' 4 := ⟨_, rfl⟩
  obtain ⟨hPowerLower2, hSixAux⟩ : ∃ c, c = endpointCutWeight a' 6 := ⟨_, rfl⟩
  obtain ⟨hSizeBound8, hR1⟩ : ∃ R, R = (r + 1) * endpointCutWeight a' 1 := ⟨_, rfl⟩
  have hScaleIdentity : (r + 6) * endpointCutWeight a' 1 = hSizeBound8 + 5 * c1 := by rw [hR1, hc1]; ring
  rw [hScaleIdentity] at hDerivedEstimate
  have h21 : c1 ≤ c2 := by rw [hc1, hcBound3]; exact endpointCutWeight_mono_right a' (by norm_num)
  have h32 : c2 ≤ finiteness_branch_of_auxiliary_results := by rw [hcBound3, hc3]; exact endpointCutWeight_mono_right a' (by norm_num)
  have hFourthPower : finiteness_branch_of_auxiliary_results ≤ slotLabels := by rw [hc3, hcFour]; exact endpointCutWeight_mono_right a' (by norm_num)
  have hC1Pos : 1 ≤ c1 := by rw [hc1]; exact endpointCutWeight_pos a' 1
  rw [← hc1, ← hcBound3, ← hc3, ← hcFour, ← hSixAux] at hDerivedEstimate
  obtain ⟨hNonneg2, hLBound⟩ : ∃ L', L' = L + c1 + finiteness_branch_of_auxiliary_results := ⟨_, rfl⟩
  obtain ⟨L1, hLBound2⟩ : ∃ L', L' = hNonneg2 + c2 := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L', L' = L1 + c1 := ⟨_, rfl⟩
  obtain ⟨hCoordBounds, hCubeLower⟩ : ∃ L', L' = L2 + c1 := ⟨_, rfl⟩
  obtain ⟨IsAdmissibleHom, hLSuccEq⟩ : ∃ L', L' = L + c1 + finiteness_branch_of_auxiliary_results + c2 + (hSizeBound8 + 5 * c1) := ⟨_, rfl⟩
  have hRAux : ∀ L' k, L ≤ L' → L' + endpointCutWeight a' k ≤ L + hPowerLower2 → 𝒢.Admissible4 a' X L' k := fun L' k h1 h2 =>
    ⟨hSLeA, hALeL2.trans h1, hX, fun H hH hs => hStageBound.2.2.2 H hH
      (small_mono10 hX1 le_rfl (size_mono10 (hSixAux ▸ h2)) hs)⟩
  have hMono : ∀ {L' L'' : ℕ} {g : 𝒢.K}, L' ≤ L'' → 𝒢.weightedSimplex X L' g → 𝒢.weightedSimplex X L'' g :=
    fun h hg => 𝒢.weightedSimplex_mono2 hX1 le_rfl h hg
  have hD : ∀ (L' : ℕ) (d : Derivation ℚ 𝒢.K 𝒢.K) (g : 𝒢.K), L ≤ L' → L' + c2 ≤ L + hPowerLower2 →
      𝒢.weightedSimplex X L' g → (∀ i, 𝒢.weightedSimplex X L' (d (𝒢.T i))) → 𝒢.weightedSimplex X (L' + c2) (d g) :=
    fun L' d g h1 h2 hg hd =>
      hcBound3 ▸ (hWeight3 F 𝒢 a' X L').2.2.2.2.2.1 g d (hRAux L' 2 h1 (hcBound3 ▸ h2)) hg hd
  have hInv : ∀ (L' : ℕ) (g : 𝒢.K), L ≤ L' → L' + 1 ≤ L + hPowerLower2 → 𝒢.weightedSimplex X L' g →
      𝒢.weightedSimplex X (L' + 1) g⁻¹ :=
    fun L' g h1 h2 hg => ((hWeight3 F 𝒢 a' X L').2.2.2.2.1 g (hRAux L' 0 h1 (by simpa [endpointCutWeight] using h2))
      hg).2
  have hMul : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.weightedSimplex X L' g → 𝒢.weightedSimplex X L' g' →
      𝒢.weightedSimplex X (L' + c1) (g * g') :=
    fun L' _ _ h hg hg' => hc1 ▸ weightedSimplex_mul 𝒢 (hWeight3 F 𝒢 a' X L').2.2.2.1 hSLeA haPrime h hX hg hg'
  have hSub : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.weightedSimplex X L' g → 𝒢.weightedSimplex X L' g' →
      𝒢.weightedSimplex X (L' + c1) (g - g') :=
    fun L' _ _ h hg hg' => hc1 ▸ weighted_sub 𝒢 (hWeight3 F 𝒢 a' X L').2.2.2.1 hSLeA haPrime h hX hg hg'
  have hfA : ∀ m, f m ∈ 𝒢.z.A ∧ 𝒢.z.val (f m) ≠ 0 := fun m => ⟨(hfU.2 m).1.1, (hfU.2 m).2⟩
  have hXiMem : ∀ l, ξ l ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l) ≠ 0 := fun l => ⟨(hMemPreimage.2 l).1.1, (hMemPreimage.2 l).2⟩
  have hXiNeZero : ∀ l, ξ l ≠ 0 := fun l h => (hXiMem l).2 (by rw [h]; exact val_zero2 _)
  have hfR : ∀ m, 𝒢.weightedSimplex X hNonneg2 (f m) := fun m => hMono (by omega) ((hfU.2 m).1)
  have hXiMem2 : ∀ l, 𝒢.weightedSimplex X hNonneg2 (ξ l) := fun l => hMono (by omega) (hMemPreimage.2 l).1
  have hUfSimplex : ∀ b m, 𝒢.weightedSimplex X L1 (u b (f m)) := fun b m =>
    hLBound2 ▸ hD hNonneg2 _ _ (by omega) (by omega) (hfR m) fun i => hMono (by omega) (huF.2 b i)
  have hVXiSimplex : ∀ i l, 𝒢.weightedSimplex X L1 (v i (ξ l)) := fun i l =>
    hLBound2 ▸ hD hNonneg2 _ _ (by omega) (by omega) (hXiMem2 l) fun k => hMono (by omega) (hFamily6.2 i k)
  obtain ⟨If, hIf, hIfSpec⟩ := hSubsetF F (Fin N) β w (𝒢.z.val ∘ f) (𝒢.importedIteratedJumpAckermannBound u f) (fun m => (hfA m).2)
    hfind
  have hSimplexBound2 := linear_independent_rows_of_log_det_ne_zero 𝒢 hHoms (hRAux L1 2 (by omega) (by rw [← hcBound3]; omega))
    hIotaAux2 v ξ I hVXiSimplex hJac
  obtain ⟨xiIndices, hInterlacing, hIXiSpec⟩ := hSubsetF F ι (Fin r) w (𝒢.z.val ∘ ξ) (𝒢.importedIteratedJumpAckermannBound v ξ) (fun l => (hXiMem l).2)
    hSimplexBound2
  have hVarMem := wronskian_ne_zero_of_specialized_det 𝒢 u f If hfA (fun b m => (hUfSimplex b m).1) hIf
  have hXiAux11 := wronskian_ne_zero_of_specialized_det 𝒢 v ξ xiIndices hXiMem (fun i l => (hVXiSimplex i l).1) hInterlacing
  obtain ⟨EmbeddingCompatibility, hPEq2⟩ := hDual3 F 𝒢 a' X (L + endpointCutWeight a' 1) β (f ∘ If) u
    (hRAux _ 3 (by omega) (by rw [← hc1, ← hc3]; omega)) ⟨hCardBetaLe, fun b => hfU.2 (If b)⟩
    (𝒢.boundary_mono hX1 le_rfl (by omega) huF) hVarMem
  obtain ⟨rowInvLift, hRowInvMap, -, hFixedPrime2, -, -⟩ := hPEq2
  obtain ⟨VertexInputIndex, hPApply⟩ := hDual3 F 𝒢 a' X L (Fin r) (ξ ∘ xiIndices) v (hRAux L 3 le_rfl (by rw [← hc3]; omega))
    ⟨by simpa using haPrimeSpec, fun k => hMemPreimage.2 (xiIndices k)⟩ hFamily6 hXiAux11
  obtain ⟨xiInvLift, hXiInvMap, -, hXiFixed, hXiInvSpec, -⟩ := hPApply
  rw [← hc1, ← hc3] at rowInvLift hFixedPrime2
  rw [← hc3] at xiInvLift hXiFixed
  set rowProfile := ratioMinorMatrix (𝒢.z.val ∘ f) (𝒢.importedIteratedJumpAckermannBound u f) If with hMAux3
  set SingleStepContraction := ratioMinorMatrix (𝒢.z.val ∘ ξ) (𝒢.importedIteratedJumpAckermannBound v ξ) xiIndices with hMove
  have hMapRowInv : EmbeddingCompatibility.map 𝒢.z.val = rowProfile⁻¹ := hRowInvMap
  have hMapXiInv : VertexInputIndex.map 𝒢.z.val = SingleStepContraction⁻¹ := hXiInvMap
  set u' : β → Derivation ℚ 𝒢.K 𝒢.K := fun b => ∑ b', EmbeddingCompatibility b b' • u b' with hu'
  set periodRelation : Fin r → Derivation ℚ 𝒢.K 𝒢.K := fun k => ∑ i, VertexInputIndex k i • v i with hVecMulZero
  set W : Fin r → ι → 𝒢.K := fun k l => periodRelation k (ξ l) / ξ l with hCast2
  set h : β → ι → 𝒢.K := fun b l =>
    u' b (ξ l) / ξ l - ∑ k, u' b (ξ (xiIndices k)) / ξ (xiIndices k) * W k l with hDef2
  have hW : ∀ i l, v i (ξ l) / ξ l = ∑ k, v i (ξ (xiIndices k)) / ξ (xiIndices k) * W k l :=
    fun i l => logDeriv_expand_in_dual_basis v VertexInputIndex ξ xiIndices hXiNeZero hXiInvSpec i l
  have hUPrimeFSimplex : ∀ b m, 𝒢.weightedSimplex X L1 (u' b (f m)) := fun b m =>
    hLBound2 ▸ hD hNonneg2 _ _ (by omega) (by omega) (hfR m) fun i => hLBound ▸ hFixedPrime2.2 b i
  have hUPrimeXiSimplex : ∀ b l, 𝒢.weightedSimplex X L1 (u' b (ξ l)) := fun b l =>
    hLBound2 ▸ hD hNonneg2 _ _ (by omega) (by omega) (hXiMem2 l) fun i => hLBound ▸ hFixedPrime2.2 b i
  have hWXiSimplex : ∀ k l, 𝒢.weightedSimplex X L1 (periodRelation k (ξ l)) := fun k l =>
    hLBound2 ▸ hD hNonneg2 _ _ (by omega) (by omega) (hXiMem2 l) fun i => hMono (by omega) (hXiFixed.2 k i)
  have hfI : ∀ m, 𝒢.weightedSimplex X L1 (f m)⁻¹ := fun m =>
    hMono (by omega) (hInv hNonneg2 _ (by omega) (by omega) (hfR m))
  have hXiEval : ∀ l, 𝒢.weightedSimplex X L1 (ξ l)⁻¹ := fun l =>
    hMono (by omega) (hInv hNonneg2 _ (by omega) (by omega) (hXiMem2 l))
  have hgAux : ∀ b m, 𝒢.weightedSimplex X L2 (u' b (f m) / f m) := fun b m => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (hUPrimeFSimplex b m) (hfI m)
  have hQPos3 : ∀ b l, 𝒢.weightedSimplex X L2 (u' b (ξ l) / ξ l) := fun b l => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (hUPrimeXiSimplex b l) (hXiEval l)
  have hWAux4 : ∀ k l, 𝒢.weightedSimplex X L2 (W k l) := fun k l => by
    simp only [hCast2]; rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (hWXiSimplex k l) (hXiEval l)
  have hMemR5 : ∀ b l, 𝒢.weightedSimplex X IsAdmissibleHom (h b l) := fun b l => by
    have h1 : ∀ k, 𝒢.weightedSimplex X hCoordBounds (u' b (ξ (xiIndices k)) / ξ (xiIndices k) * W k l) := fun k => by
      rw [hCubeLower]; exact hMul L2 (by omega) (hQPos3 b (xiIndices k)) (hWAux4 k l)
    have h2 := weighted_simplex_sum_of_aeval_bound 𝒢 (fun L' => (hWeight3 F 𝒢 a' X L').2.2.2.1) hSLeA haPrime hX
      (fun k => u' b (ξ (xiIndices k)) / ξ (xiIndices k) * W k l) Finset.univ hCoordBounds (by omega)
      fun k _ => h1 k
    rw [Finset.card_univ, Fintype.card_fin, ← hR1] at h2
    have h3 := hSub (hCoordBounds + hSizeBound8) (by omega) (hMono (by omega) (hQPos3 b l)) h2
    exact hMono (by omega) h3
  have hUfMem : ∀ b m, u b (f m) ∈ 𝒢.z.A := fun b m => (hUfSimplex b m).1
  have hUXiMem : ∀ b l, u b (ξ l) ∈ 𝒢.z.A := fun b l =>
    (hLBound2 ▸ hD hNonneg2 _ _ (by omega) (by omega) (hXiMem2 l) fun i => hMono (by omega) (huF.2 b i)).1
  have hVXiMem : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l => (hVXiSimplex i l).1
  have hrf : 𝒢.importedIteratedJumpAckermannBound u' f = rowProfile⁻¹ * 𝒢.importedIteratedJumpAckermannBound u f := by
    rw [← hMapRowInv]; exact 𝒢.derivMatrix_smul_sum EmbeddingCompatibility u f (fun b b' => (rowInvLift b b').1) hUfMem
  have hUPrimeXiEq : 𝒢.importedIteratedJumpAckermannBound u' ξ = rowProfile⁻¹ * 𝒢.importedIteratedJumpAckermannBound u ξ := by
    rw [← hMapRowInv]; exact 𝒢.derivMatrix_smul_sum EmbeddingCompatibility u ξ (fun b b' => (rowInvLift b b').1) hUXiMem
  have hrv : 𝒢.importedIteratedJumpAckermannBound periodRelation ξ = SingleStepContraction⁻¹ * 𝒢.importedIteratedJumpAckermannBound v ξ := by
    rw [← hMapXiInv]; exact 𝒢.derivMatrix_smul_sum VertexInputIndex v ξ (fun k i => (xiInvLift k i).1) hVXiMem
  have hgEq : ∀ b m, 𝒢.z.val (u' b (f m) / f m) = (rowProfile⁻¹ * 𝒢.importedIteratedJumpAckermannBound u f) b m / (𝒢.z.val ∘ f) m :=
    fun b m => by
      rw [(div_mem_and_val_div3 𝒢.z 𝒢.isLocal (hUPrimeFSimplex b m).1 (hfA m).1 (hfA m).2).2, ← hrf]; rfl
  have hqv : ∀ b l, 𝒢.z.val (u' b (ξ l) / ξ l) = (rowProfile⁻¹ * 𝒢.importedIteratedJumpAckermannBound u ξ) b l / 𝒢.z.val (ξ l) :=
    fun b l => by
      rw [(div_mem_and_val_div3 𝒢.z 𝒢.isLocal (hUPrimeXiSimplex b l).1 (hXiMem l).1 (hXiMem l).2).2, ← hUPrimeXiEq]; rfl
  have hWProduct : ∀ k l, 𝒢.z.val (W k l) = (SingleStepContraction⁻¹ * 𝒢.importedIteratedJumpAckermannBound v ξ) k l / (𝒢.z.val ∘ ξ) l := fun k l => by
    simp only [hCast2]
    rw [(div_mem_and_val_div3 𝒢.z 𝒢.isLocal (hWXiSimplex k l).1 (hXiMem l).1 (hXiMem l).2).2, ← hrv]; rfl
  have hScaleEq10 : ∀ b l, 𝒢.z.val (h b l) = (rowProfile⁻¹ * 𝒢.importedIteratedJumpAckermannBound u ξ) b l / 𝒢.z.val (ξ l) -
      ∑ k, (rowProfile⁻¹ * 𝒢.importedIteratedJumpAckermannBound u ξ) b (xiIndices k) / 𝒢.z.val (ξ (xiIndices k)) *
        ((SingleStepContraction⁻¹ * 𝒢.importedIteratedJumpAckermannBound v ξ) k l / 𝒢.z.val (ξ l)) := fun b l => by
    have hm : ∀ k, u' b (ξ (xiIndices k)) / ξ (xiIndices k) * W k l ∈ 𝒢.z.A := fun k =>
      𝒢.z.A.mul_mem (hQPos3 b (xiIndices k)).1 (hWAux4 k l).1
    simp only [hDef2]
    rw [val_sub12 𝒢.z (hQPos3 b l).1 (sum_mem_and_val_sum5 𝒢.z _ _ fun k _ => hm k).1,
      (sum_mem_and_val_sum5 𝒢.z _ _ fun k _ => hm k).2, hqv]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mem_and_val_mul 𝒢.z (hQPos3 b (xiIndices k)).1 (hWAux4 k l).1, hqv, hWProduct]
    rfl
  set C' : Fin r → F := -((fun k => ((Rat.cast ∘ C) ᵥ* 𝒢.importedIteratedJumpAckermannBound u ξ) (xiIndices k) / 𝒢.z.val (ξ (xiIndices k))) ᵥ*
    SingleStepContraction⁻¹) with hC'
  have hExpansion16 : ∀ l, B C' l = ∑ b, A (If b) * 𝒢.z.val (h b l) := fun l => by
    have e := logDeriv_elimination_identity (𝒢.z.val ∘ f) (𝒢.z.val ∘ ξ) (𝒢.importedIteratedJumpAckermannBound u f) (𝒢.importedIteratedJumpAckermannBound u ξ) (𝒢.importedIteratedJumpAckermannBound v ξ) If
      xiIndices hIf (Rat.cast ∘ C) l
    simp only [Function.comp_apply] at e
    simp only [B, A, hScaleEq10]
    rw [← hMove] at e
    rw [← hMAux3] at e
    exact e
  have hgb : ∀ b m, w (𝒢.z.val (u' b (f m) / f m)) ≤ 1 := fun b m => by rw [hgEq]; exact hIfSpec b m
  have hFrame : ∀ k l, w (𝒢.z.val (W k l)) ≤ 1 := fun k l => by rw [hWProduct]; exact hIXiSpec k l
  have hValuationSubrings : ∀ O : ValuationSubring (AlgebraicClosure 𝒢.K),
      (∀ q : ℚ, (q : AlgebraicClosure 𝒢.K) ∈ O) →
      ∀ j : ℕ, 0 < j → j ≤ elimSizeBound r a → O.valuation (j : AlgebraicClosure 𝒢.K) = 1 :=
    fun O hQ j hj _ => by
      have h1 : (j : AlgebraicClosure 𝒢.K) ∈ O := by simp
      have h2 : (j : AlgebraicClosure 𝒢.K)⁻¹ ∈ O := by simpa using hQ (j : ℚ)⁻¹
      have hj0 : (j : AlgebraicClosure 𝒢.K) ≠ 0 := by exact_mod_cast hj.ne'
      have hFirst := (O.valuation_le_one_iff _).mpr h1
      have h2' := (O.valuation_le_one_iff _).mpr h2
      refine le_antisymm hFirst (not_lt.mp fun hlt => ?_)
      have := mul_lt_one_of_lt_of_le hlt h2'
      rw [← map_mul, mul_inv_cancel₀ hj0, map_one] at this
      exact lt_irrefl _ this
  refine ⟨fun d hd hA => ⟨C', fun l => ?_⟩, fun q hq hnq hna hwq hA => ⟨C', fun l => ?_⟩⟩
  ·
    have hbound : ∀ b, w (𝒢.z.val (h b l)) ≤ (X : ℝ) ^ ((d + 1) * size (IsAdmissibleHom + endpointCutWeight a' 4)) := by
      intro b
      set y' : Fin N ⊕ (Fin r × ι) → 𝒢.K :=
        Sum.elim (fun m => u' b (f m) / f m) (fun p => W p.1 p.2) with hy'
      have hint : IsIntegral (Algebra.adjoin ℚ (Set.range y')) (h b l) :=
        isIntegral_of_mem_all_valuationSubrings y' (h b l) fun O hQ hO =>
          logDeriv_residual_mem_valuationSubring 𝒢 hPreserved hXiNeZero hCMul (u' b) xiIndices W hW O (hValuationSubrings O hQ)
            (fun m => hO (Sum.inl m)) (fun k l' => hO (Sum.inr (k, l'))) l
      have hμ : card (Fin N ⊕ (Fin r × ι)) ≤ a' := by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact add_mul_le_of_towerSize_sq_le (by simpa using hfU.1) hMemPreimage.1 (by omega) hb2
      refine hIB F 𝒢 a' X IsAdmissibleHom d _ y' (h b l) w hSLeA (by omega) hX hμ ?_ (hMemR5 b l) hint hd ?_
      · rintro (m | ⟨k, l'⟩)
        · exact hMono (by omega) (hgAux b m)
        · exact hMono (by omega) (hWAux4 k l')
      · rintro (m | ⟨k, l'⟩)
        · exact hgb b m
        · exact hFrame k l'
    have hS : card β * X ^ ((d + 1) * size (IsAdmissibleHom + endpointCutWeight a' 4)) ≤
        (X ^ size (L + endpointCutWeight a' 6)) ^ (d + 1) := by
      set S := size (IsAdmissibleHom + endpointCutWeight a' 4)
      have h1 : card β ≤ X ^ S := le_pow_size_of_le hX (by rw [← hcFour]; omega)
      have h2 : 2 * S ≤ size (L + endpointCutWeight a' 6) :=
        (two_mul_size_le_size_succ _).trans (size_mono10 (by rw [← hcFour, ← hSixAux]; omega))
      calc card β * X ^ ((d + 1) * S) ≤ X ^ S * X ^ ((d + 1) * S) := Nat.mul_le_mul_right _ h1
        _ = X ^ (S + (d + 1) * S) := (pow_add _ _ _).symm
        _ ≤ X ^ ((d + 1) * size (L + endpointCutWeight a' 6)) := Nat.pow_le_pow_right (by omega) (by
          have e0 : S ≤ (d + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos d)
          have e1 : (d + 1) * (2 * S) = (d + 1) * S + (d + 1) * S := by ring
          have e2 : (d + 1) * (2 * S) ≤ (d + 1) * size (L + endpointCutWeight a' 6) := Nat.mul_le_mul_left _ h2
          omega)
        _ = (X ^ size (L + endpointCutWeight a' 6)) ^ (d + 1) := by rw [← pow_mul, mul_comm]
    rw [hExpansion16]
    calc w (∑ b, A (If b) * 𝒢.z.val (h b l)) ≤ ∑ b, w (A (If b) * 𝒢.z.val (h b l)) :=
          AbsoluteValue.sum_le _ _ _
      _ ≤ ∑ _b : β, (X : ℝ) ^ ((d + 1) * size (IsAdmissibleHom + endpointCutWeight a' 4)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [map_mul]
          exact (mul_le_of_le_one_left (w.nonneg _) (hA (If b))).trans (hbound b)
      _ = (card β : ℝ) * (X : ℝ) ^ ((d + 1) * size (IsAdmissibleHom + endpointCutWeight a' 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by exact_mod_cast hS
  ·
    obtain ⟨O, 𝒲, -, hO⟩ := hPBound2 𝒢.K F 𝒢.z (elimSizeBound r a) q 0 w 𝒢.isLocal hq (by omega) hna hwq
      (by simp)
    have hAlgMemO : ∀ g ∈ 𝒢.z.A, (w (𝒢.z.val g) ≤ 1 ↔ algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g ∈ O) :=
      fun g hg => (hO g hg).1
    have hLower : ∀ b, w (𝒢.z.val (h b l)) ≤ 1 := fun b =>
      (hAlgMemO _ (hMemR5 b l).1).mpr (logDeriv_residual_mem_valuationSubring 𝒢 hPreserved hXiNeZero hCMul (u' b) xiIndices W hW O 𝒲.nat
        (fun m => (hAlgMemO _ (hgAux b m).1).mp (hgb b m)) (fun k l' => (hAlgMemO _ (hWAux4 k l').1).mp (hFrame k l'))
        l)
    rw [hExpansion16]
    refine nonarch_sum_le_one2 w hna _ _ fun b _ => ?_
    rw [map_mul]
    exact (mul_le_mul (hA (If b)) (hLower b) (w.nonneg _) zero_le_one).trans (one_mul 1).le

end ArithmeticCore.V.AtlasAssembly
