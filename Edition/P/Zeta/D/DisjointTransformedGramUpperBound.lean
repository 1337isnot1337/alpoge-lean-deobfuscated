/- Reading edition
Computes that the option shift matrix has determinant one and lifts a disjoint-support
Gram bound to projected gathered sums under an approximate integer linear transformation.
-/

module

public import P.Zeta.S.StageChainCompatibilityPredicates
public import P.Zeta.G.GramBoundBySelfEnergySum
public import P.Zeta.S.StageChainConstructionAndExtensionality
public import P.Zeta.C.ChainEndpointProfileStability
public import P.Zeta.S.StabilityOfDominatedProfiles
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.R.ReductionAndDisjointSupportEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.StageChainGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem shift_matrix_det_eq_one (μ : Type) [Fintype μ] [DecidableEq μ] : (augmentedMatrix6 μ).det = 1 := by
  let e : Option μ ≃ μ ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit μ
  rw [← Matrix.det_reindex_self e]
  have h : Matrix.reindex e e (augmentedMatrix6 μ) = Matrix.fromBlocks 1 (Matrix.of fun _ _ => 1) 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.reindex_apply, e, augmentedMatrix6, Matrix.one_apply, Matrix.fromBlocks,
        Matrix.of_apply]
  rw [h, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

theorem gram_proj_disjoint_transform_le (hH : Quantitative2.BandApproximantExists L) (hUniformExists : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (f f' : DepthProfile L) (q : ι → ℕ) [∀ i, NeZero (q i)]
        (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
        (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.disjointSupports f f' →
        ((E.total_layout_size_le f + E.total_layout_size_le f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, IsAdmissibleExtension E.w E.sc m (q i)) →
        (∀ i, E.AdmissibleModulus m (E.total_layout_size_le f + E.total_layout_size_le f') (q i)) → E.jointlyNondegenerate X →
        pairing2 (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet f) q X)) (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet f') q X)) ≤
          (E.Z ^ k)⁻¹) :
    ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (f f' : DepthProfile L) (a c : Option μ → GaloisWeightFamily L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (W : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)), G = 1 ∨ G = augmentedMatrix6 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.disjointSupports f f' →
      ((E.total_layout_size_le f + E.total_layout_size_le f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, E.SizeParams m (a i) (q i)) → (∀ i, E.SizeParams m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.weightLevelSet f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.weightLevelSet f' τ j μ') →
      (∀ i, E.AdmissibleModulus m (E.total_layout_size_le f + E.total_layout_size_le f') (q i)) → (∀ i, E.AdmissibleModulus m (E.total_layout_size_le f + E.total_layout_size_le f') (q' i)) →
      E.jointlyNondegenerate X → E.jointlyNondegenerate W →
      (∀ i, prob (fun ω => E.upper_companion (E.total_layout_size_le f + E.total_layout_size_le f') (W i) ω ≠
        E.matrixCombine G (E.total_layout_size_le f + E.total_layout_size_le f') X i ω) ≤ E.sc.τ / 16) →
      pairing2 (E.S.reduce2 (E.combinedOutput a q X)) (E.S.reduce2 (E.combinedOutput c q' W)) ≤ (E.Z ^ k)⁻¹  := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := gram_le_constant_profile_gram_add_inv_pow (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := dist_constant_profile_le_inv_pow (L := L) κ (k + κ + 2)
  obtain ⟨k₃, c₃, h₃⟩ := profile_stability_of_le (L := L) k₁
  obtain ⟨c₄, h₄⟩ := hUniformExists κ (k + 1)
  obtain ⟨kFive, h₅⟩ := level_stability_of_chain_endpoint hH (max (max k₁ k₂) k₃)
  obtain ⟨c₆, h₆⟩ := norm_sum_gather_le (L := L) κ
  refine ⟨c₁ + c₂ + c₃ + c₄ + kFive + c₆, ?_⟩
  intro E hE μ _ _ m f f' a c G q q' _ _ X W hG hcard hm1 hMoment hmn hf hf' hT hDegree hFa hFc hac hcc hSBound hSAux hX hW
    hres
  have hWithin : ∀ c' : ℕ, c' ≤ c₁ + c₂ + c₃ + c₄ + kFive + c₆ → E.withinBounds c' := fun c' h => hE.mono h
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hinv : ∀ i j : ℕ, i ≤ j → (E.Z ^ j)⁻¹ ≤ (E.Z ^ i)⁻¹ := fun i j h =>
    inv_anti₀ (pow_pos hZPos _) (pow_le_pow_right₀ hOneLeZ h)
  have hKOneLeMax : k₁ ≤ max (max k₁ k₂) k₃ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKTwoLeMax : k₂ ≤ max (max k₁ k₂) k₃ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKThreeLeMax : k₃ ≤ max (max k₁ k₂) k₃ := le_max_right _ _
  have hSizeOf : ∀ g : DepthProfile L, (∀ τ j, g τ j ≤ m) → ∀ q₀ : ℕ, IsAdmissibleExtension E.w E.sc m q₀ → E.SizeParams m (E.weightLevelSet g) q₀ :=
    fun g hg q₀ hq => ⟨hm1, hmn, hMoment, SliceDecomposition.hMapLevels E hg, hq⟩
  have hLayoutMono : ∀ g : DepthProfile L, (∀ τ j, g τ j ≤ m) → E.total_layout_size_le g ≤ E.total_layout_size_le f + E.total_layout_size_le f' →
      E.liftStable m (E.total_layout_size_le f + E.total_layout_size_le f') (E.Z ^ max (max k₁ k₂) k₃)⁻¹ (E.weightLevelSet g) := by
    intro g hg hgt
    obtain ⟨F, hFSpec3, hFSpec⟩ := exists_maximizing_filtration E m g hg
    have hLayoutGLeZCube : (E.total_layout_size_le g : ℝ) ≤ E.Z ^ 3 :=
      le_trans (by exact_mod_cast hgt : (E.total_layout_size_le g : ℝ) ≤ ((E.total_layout_size_le f + E.total_layout_size_le f' : ℕ) : ℝ)) hDegree
    have hR := h₅ E (hWithin kFive (by omega)) m (E.total_layout_size_le g) (F (E.total_layout_size_le g)) hm1 hMoment hmn hLayoutGLeZCube ⟨F, hFSpec3, rfl⟩
    rw [class_eq_of_eventually_eq E hFSpec] at hR
    exact liftStable.mono le_rfl hgt le_rfl hR
  have hLayoutF := hLayoutMono f hf (Nat.le_add_right _ _)
  have hLayoutFPrime := hLayoutMono f' hf' (Nat.le_add_left _ _)
  have hACombinedLayout : ∀ i, E.liftStable m (E.total_layout_size_le f + E.total_layout_size_le f') (E.Z ^ k₁)⁻¹ (a i) := fun i =>
    h₃ E (hWithin c₃ (by omega)) m _ (a i) (E.weightLevelSet f) hm1 hMoment hmn (hFa i).2.2.2.1 (SliceDecomposition.hMapLevels E hf) hDegree (hac i)
      (liftStable.mono le_rfl le_rfl (hinv _ _ hKThreeLeMax) hLayoutF)
  have hCCombinedLayout : ∀ i, E.liftStable m (E.total_layout_size_le f + E.total_layout_size_le f') (E.Z ^ k₁)⁻¹ (c i) := fun i =>
    h₃ E (hWithin c₃ (by omega)) m _ (c i) (E.weightLevelSet f') hm1 hMoment hmn (hFc i).2.2.2.1 (SliceDecomposition.hMapLevels E hf') hDegree
      (hcc i) (liftStable.mono le_rfl le_rfl (hinv _ _ hKThreeLeMax) hLayoutFPrime)
  have hMono8 := liftStable.mono le_rfl le_rfl (hinv _ _ hKOneLeMax) hLayoutF
  have hMonoAlt := liftStable.mono le_rfl le_rfl (hinv _ _ hKOneLeMax) hLayoutFPrime
  have hGBinary : ∀ i j, G i j = 0 ∨ G i j = 1 := by
    rcases hG with rfl | rfl <;> intro i j
    · by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · unfold augmentedMatrix6; split_ifs <;> simp
  have hDetG : G.det = 1 := by
    rcases hG with rfl | rfl
    · exact Matrix.det_one
    · exact shift_matrix_det_eq_one μ
  have hOneBinary : ∀ i j, (1 : Matrix (Option μ) (Option μ) ℤ) i j = 0 ∨ (1 : Matrix (Option μ) (Option μ) ℤ) i j = 1 :=
    fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hWDisagreementBound : ∀ i, prob (fun ω => E.upper_companion (E.total_layout_size_le f + E.total_layout_size_le f') (W i) ω ≠
      E.matrixCombine 1 (E.total_layout_size_le f + E.total_layout_size_le f') W i ω) ≤ E.sc.τ / 16 := by
    intro i
    have h1 : ∀ ω, E.matrixCombine 1 (E.total_layout_size_le f + E.total_layout_size_le f') W i ω = E.upper_companion (E.total_layout_size_le f + E.total_layout_size_le f') (W i) ω := by
      intro ω
      simp [matrixCombine, Matrix.one_apply]
    simp only [h1, ne_eq, not_true_eq_false]
    simp only [prob, Set.setOf_false, measureReal_empty]
    exact div_nonneg E.sc.tauPos.le (by norm_num)
  have s1 := h₁ E (hWithin c₁ (by omega)) m (E.total_layout_size_le f + E.total_layout_size_le f') a c (E.weightLevelSet f) G q q' q' X W W hcard hDegree hGBinary
    hDetG hFa (fun i => hSizeOf f hf (q i) (hFa i).2.2.2.2) hFc hFc hac hACombinedLayout hMono8 hCCombinedLayout hSBound hSAux hSAux hX hW hW hres hres
  have s2 := h₂ E (hWithin c₂ (by omega)) m (E.total_layout_size_le f + E.total_layout_size_le f') (E.weightLevelSet f) G q q' X W hG hcard hDegree
    (fun i => hSizeOf f hf (q i) (hFa i).2.2.2.2) (fun i => hSizeOf f hf (q' i) (hFc i).2.2.2.2)
    (liftStable.mono le_rfl le_rfl (hinv _ _ hKTwoLeMax) hLayoutF) hSBound hSAux hX hW hres
  have hCEstimate := h₆ E (hWithin c₆ (by omega)) m c q' W hcard hFc
    (fun i => (nondegenerate_family_iff.mp (show Uniform2 (fun o i => W i o) from hW)).1 i)
  have hCNormLeZPow : norm2 (E.S.reduce2 (E.combinedOutput c q' W)) ≤ E.Z ^ (κ + 1) := by
    rw [ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict (S := E.S)]
    exact hCEstimate
  have e2 : E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 2 = (k + 1) + (κ + 1) by omega, pow_add E.Z (k + 1) (κ + 1), mul_inv, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero _ hZPos.ne'), mul_one]
  have hmid : norm2 (E.S.reduce2 (E.combinedOutput c q' W)) *
      dist (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet f) q X)) (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet f) q' W)) ≤
        (E.Z ^ (k + 1))⁻¹ := by
    rw [← e2]
    exact mul_le_mul hCNormLeZPow (by rw [dist_comm]; exact s2) dist_nonneg (by positivity)
  have s2' := AuxiliaryTheory.MetricCone.inner_sub_le_norm_mul_dist (E.S.reduce2 (E.combinedOutput c q' W)) (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet f) q X))
    (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet f) q' W))
  have hCWeightEstimate := h₁ E (hWithin c₁ (by omega)) m (E.total_layout_size_le f + E.total_layout_size_le f') c (fun _ => E.weightLevelSet f) (E.weightLevelSet f') 1 q' q' q' W W W
    hcard hDegree hOneBinary Matrix.det_one hFc (fun i => hSizeOf f' hf' (q' i) (hFc i).2.2.2.2)
    (fun i => hSizeOf f hf (q' i) (hFc i).2.2.2.2) (fun i => hSizeOf f hf (q' i) (hFc i).2.2.2.2) hcc hCCombinedLayout hMonoAlt
    (fun _ => hMono8) hSAux hSAux hSAux hW hW hW hWDisagreementBound hWDisagreementBound
  have hWEstimate := h₄ E (hWithin c₄ (by omega)) m f f' q' W hcard hm1 hMoment hmn hf hf' hT hDegree (fun i => (hFc i).2.2.2.2)
    hSAux hW
  have c1 := inner_comm (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet f) q X)) (E.S.reduce2 (E.combinedOutput c q' W))
  have c2 := inner_comm (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet f') q' W)) (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet f) q' W))
  have hε : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hFourInvZLeOne : 4 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hZPos]
      linarith [E.hundred_le]
    calc 4 * (E.Z ^ (k + 1))⁻¹ = (4 * E.Z⁻¹) * (E.Z ^ k)⁻¹ := by rw [pow_succ, mul_inv]; ring
      _ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right hFourInvZLeOne (by positivity)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith

end ZetaTheory.ZeroDensityData2.StageChainGram

end
