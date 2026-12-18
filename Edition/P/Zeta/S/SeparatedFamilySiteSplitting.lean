/- Reading edition
Defines complementary site profiles and depth functions excluding a chosen
Frobenius representative. It decomposes the fixed site weight profile into
single-site and complementary parts, with size parameters for both parts and the
whole, level set bounds, disjoint depth supports, a total depth size bound by
`E.Z ^ 3`, and class mass bounds. Warning: `index7` is an index bound, not seven.
`supportedSet` is a real scale bound, not a set. `total_layout_size_le` is a total
depth sum, not an inequality. `weight3` and `ZeroDensityData2` carry archive
suffixes.
-/

module

public import P.Zeta.C.ChainDecompositionOfDepthFunctions
public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.Zeta.F.FiberProfileGeometry
public import P.Zeta.S.SchemeFamilySumAndSizeBounds
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.Zeta.B.BlockDisjointnessAndWeightProfiles

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.SiteSplitting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]



open Classical in
def complSiteProfile (E : ZeroDensityData2 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : WeightProfile L :=
  fun τ j k => if (τ, j) = V then 0 else E.fixedSiteProfile σ r τ j k

open Classical in
def complSiteDepth (E : ZeroDensityData2 L) (F : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : DepthProfile L :=
  fun τ j => if j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) ∧ (τ, j) ≠ V then F else 0

theorem separated_family_site_split (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → DepthProfile L} {n m F : ℕ} {Λ : ℝ}
    {q : ℕ} [NeZero q] {a : ι} {τ : L ≃ₐ[ℚ] L} {i : ℕ} (hI : E.IsSeparatedFamily f n m F Λ) (hNonzero : f a τ i ≠ 0)
    (hq : IsAdmissibleExtension E.w E.sc m q) :
    E.weight3 (E.fixedSiteProfile (E.chainProfile (sumDepths f)) F) =
        E.weight3 (E.singleSiteProfile (E.chainProfile (sumDepths f) (E.frobeniusNormalize (τ, i))) F (E.frobeniusNormalize (τ, i))) +
          E.weight3 (complSiteProfile E (E.chainProfile (sumDepths f)) F (E.frobeniusNormalize (τ, i))) ∧
      E.SizeParams m (E.weight3 (E.singleSiteProfile (E.chainProfile (sumDepths f) (E.frobeniusNormalize (τ, i))) F (E.frobeniusNormalize (τ, i)))) q ∧
      E.SizeParams m (E.weight3 (complSiteProfile E (E.chainProfile (sumDepths f)) F (E.frobeniusNormalize (τ, i)))) q ∧
      E.SizeParams m (E.weight3 (E.fixedSiteProfile (E.chainProfile (sumDepths f)) F)) q ∧
      E.SizeParams m (E.weightLevelSet (singleDepth τ i (f a τ i))) q ∧
      (∀ τ' j μ, E.weight3 (E.singleSiteProfile (E.chainProfile (sumDepths f) (E.frobeniusNormalize (τ, i))) F (E.frobeniusNormalize (τ, i))) τ' j μ ≤
        E.weightLevelSet (singleDepth (E.frobeniusNormalize (τ, i)).1 (E.frobeniusNormalize (τ, i)).2 F) τ' j μ) ∧
      (∀ τ' j μ, E.weight3 (complSiteProfile E (E.chainProfile (sumDepths f)) F (E.frobeniusNormalize (τ, i))) τ' j μ ≤
        E.weightLevelSet (complSiteDepth E F (E.frobeniusNormalize (τ, i))) τ' j μ) ∧
      (∀ τ' j, singleDepth (E.frobeniusNormalize (τ, i)).1 (E.frobeniusNormalize (τ, i)).2 F τ' j ≤ m) ∧
      (∀ τ' j, complSiteDepth E F (E.frobeniusNormalize (τ, i)) τ' j ≤ m) ∧
      E.disjointSupports (singleDepth (E.frobeniusNormalize (τ, i)).1 (E.frobeniusNormalize (τ, i)).2 F) (complSiteDepth E F (E.frobeniusNormalize (τ, i))) ∧
      ((E.total_layout_size_le (singleDepth (E.frobeniusNormalize (τ, i)).1 (E.frobeniusNormalize (τ, i)).2 F) +
          E.total_layout_size_le (complSiteDepth E F (E.frobeniusNormalize (τ, i))) : ℕ) : ℝ) ≤ E.Z ^ 3 ∧
      (∀ W, E.classMass (singleDepth (E.frobeniusNormalize (τ, i)).1 (E.frobeniusNormalize (τ, i)).2 F) W ≤ F) ∧
      (∀ W, E.classMass (complSiteDepth E F (E.frobeniusNormalize (τ, i))) W ≤ F) := by
  classical
  set V := E.frobeniusNormalize (τ, i) with hVDef
  set σ := E.chainProfile (sumDepths f) with hSigmaDef
  have hiLt : i < E.index7 := by have := hI.hSupportIndexBound a τ i hNonzero; omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.index7 : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hiLt⟩
  have hFixedMem : ∀ {τ' : L ≃ₐ[ℚ] L} {j : ℕ}, j < E.index7 → E.frobeniusNormalize (τ', j) = (τ', j) → (τ', j) ∈ E.siteImage := by
    intro τ' j hj ht
    unfold ZeroDensityData2.siteImage
    exact Finset.mem_image.2 ⟨(τ', j), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩, ht⟩
  have hVFixed : E.frobeniusNormalize V = V := FieldIndex.site_projection_idempotent2 E (τ, i)
  have hV2 : V.2 < E.index7 := FieldIndex.representative_snd_lt E (x := (τ, i)) hiLt
  have hSigmaLeA : ∀ W ∈ E.siteImage, ∀ k, σ W k ≤ E.A := fun W hW k => (E.family_fiber_profile_le hI hW k).trans hI.hFLambdaDivPLeA
  have hanti : ∀ W ∈ E.siteImage, Antitone (σ W) := fun W hW => (E.fiber_profile_antitone_nonneg (sumDepths f) hW).1
  have hFLeMBound : F ≤ m := hI.hFLeM
  have hm1 : 1 ≤ m := hI.one_le_n.trans hI.n_le_m
  have hBoundLeOne : ∀ τ' j k, E.fixedSiteProfile σ F τ' j k ≤ 1 := by
    intro τ' j k
    simp only [ZeroDensityData2.fixedSiteProfile]
    split_ifs with hc
    · have h1 : σ (τ', j) k / (E.A : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (hSigmaLeA _ (hFixedMem hc.1 hc.2.1) k) E.A.coe_nonneg
      exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
    · exact zero_le_one
  have hSeqDecreasing : ∀ τ' j k, E.fixedSiteProfile σ F τ' j (k + 1) ≤ E.fixedSiteProfile σ F τ' j k := by
    intro τ' j k
    simp only [ZeroDensityData2.fixedSiteProfile]
    by_cases hc : j < E.index7 ∧ E.frobeniusNormalize (τ', j) = (τ', j) ∧ k + 1 < F
    · have hc' : j < E.index7 ∧ E.frobeniusNormalize (τ', j) = (τ', j) ∧ k < F := ⟨hc.1, hc.2.1, by omega⟩
      rw [if_pos hc, if_pos hc']
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (hanti _ (hFixedMem hc.1 hc.2.1) (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  have hSeqZeroFromF : ∀ τ' j k, F ≤ k → E.fixedSiteProfile σ F τ' j k = 0 := by
    intro τ' j k hk
    simp only [ZeroDensityData2.fixedSiteProfile]
    rw [if_neg]
    rintro ⟨-, -, h⟩
    omega
  have hSeqZeroFromM : ∀ τ' j k, m ≤ k → E.fixedSiteProfile σ F τ' j k = 0 := fun τ' j k hk => hSeqZeroFromF τ' j k (hFLeMBound.trans hk)
  have hT : ∀ τ' j k, E.singleSiteProfile (σ V) F V τ' j k = if (τ', j) = V then E.fixedSiteProfile σ F τ' j k else 0 := by
    intro τ' j k
    by_cases h : (τ', j) = V
    · have hj : j = V.2 := by rw [← h]
      have hjLt : j < E.index7 := hj ▸ hV2
      rw [if_pos h]
      simp [ZeroDensityData2.singleSiteProfile,   ZeroDensityData2.fixedSiteProfile, h, hVFixed, hjLt]
    · rw [if_neg h]
      simp [ZeroDensityData2.singleSiteProfile, h]
  have hR : ∀ τ' j k, complSiteProfile E σ F V τ' j k = if (τ', j) = V then 0 else E.fixedSiteProfile σ F τ' j k :=
    fun _ _ _ => rfl
  have hsplit : E.weight3 (E.fixedSiteProfile σ F) = E.weight3 (E.singleSiteProfile (σ V) F V) + E.weight3 (complSiteProfile E σ F V) := by
    funext τ' k μ
    simp only [ZeroDensityData2.weight3, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT, hR, ← add_mul]
    congr 1
    split_ifs <;> simp
  have hVSeqLeOne : ∀ τ' j k, E.singleSiteProfile (σ V) F V τ' j k ≤ 1 := by
    intro τ' j k; rw [hT]; split_ifs
    · exact hBoundLeOne _ _ _
    · exact zero_le_one
  have hVSeqDecreasing : ∀ τ' j k, E.singleSiteProfile (σ V) F V τ' j (k + 1) ≤ E.singleSiteProfile (σ V) F V τ' j k := by
    intro τ' j k; rw [hT, hT]; split_ifs
    · exact hSeqDecreasing _ _ _
    · exact le_rfl
  have hVSeqZeroFromM : ∀ τ' j k, m ≤ k → E.singleSiteProfile (σ V) F V τ' j k = 0 := by
    intro τ' j k hk; rw [hT]; split_ifs
    · exact hSeqZeroFromM _ _ _ hk
    · rfl
  have hAuxSeqLeOne : ∀ τ' j k, complSiteProfile E σ F V τ' j k ≤ 1 := by
    intro τ' j k; rw [hR]; split_ifs
    · exact zero_le_one
    · exact hBoundLeOne _ _ _
  have hAuxSeqDecreasing : ∀ τ' j k, complSiteProfile E σ F V τ' j (k + 1) ≤ complSiteProfile E σ F V τ' j k := by
    intro τ' j k; rw [hR, hR]; split_ifs
    · exact le_rfl
    · exact hSeqDecreasing _ _ _
  have hAuxSeqZeroFromM : ∀ τ' j k, m ≤ k → complSiteProfile E σ F V τ' j k = 0 := by
    intro τ' j k hk; rw [hR]; split_ifs
    · rfl
    · exact hSeqZeroFromM _ _ _ hk
  have hSizeParamsAtV : E.SizeParams m (E.weight3 (E.singleSiteProfile (σ V) F V)) q :=
    ⟨hm1, hI.mLeN, hI.m_le_Z, FieldIndex.bounded_profile_on_weight E hVSeqLeOne hVSeqDecreasing hVSeqZeroFromM, hq⟩
  have hSizeParamsRest : E.SizeParams m (E.weight3 (complSiteProfile E σ F V)) q :=
    ⟨hm1, hI.mLeN, hI.m_le_Z, FieldIndex.bounded_profile_on_weight E hAuxSeqLeOne hAuxSeqDecreasing hAuxSeqZeroFromM, hq⟩
  have hSizeParamsFull : E.SizeParams m (E.weight3 (E.fixedSiteProfile σ F)) q :=
    ⟨hm1, hI.mLeN, hI.m_le_Z, FieldIndex.bounded_profile_on_weight E hBoundLeOne hSeqDecreasing hSeqZeroFromM, hq⟩
  have hSizeParamsLevel : E.SizeParams m (E.weightLevelSet (singleDepth τ i (f a τ i))) q := by
    refine E.size_params_of_level_bound _ (fun τ' j => ?_) hm1 hI.mLeN hI.m_le_Z hq
    unfold singleDepth
    split_ifs
    · exact (hI.depth_le a τ i).trans hI.n_le_m
    · exact Nat.zero_le _
  have hWeightAtVLe : ∀ τ' j μ, E.weight3 (E.singleSiteProfile (σ V) F V) τ' j μ ≤ E.weightLevelSet (singleDepth V.1 V.2 F) τ' j μ := by
    refine FieldIndex.weight_le_weightLevelSet E hVSeqLeOne (fun τ' j k hk => ?_)
    rw [hT]
    split_ifs with h
    · have h1 : τ' = V.1 := by rw [← h]
      have h2 : j = V.2 := by rw [← h]
      simp only [singleDepth, h1, h2, and_self, if_true] at hk
      exact hSeqZeroFromF _ _ _ (not_lt.1 hk)
    · rfl
  have hWeightRestLe : ∀ τ' j μ, E.weight3 (complSiteProfile E σ F V) τ' j μ ≤ E.weightLevelSet (complSiteDepth E F V) τ' j μ := by
    refine FieldIndex.weight_le_weightLevelSet E hAuxSeqLeOne (fun τ' j k hk => ?_)
    rw [hR]
    split_ifs with h
    · rfl
    · by_cases hc : j < E.index7 ∧ E.frobeniusNormalize (τ', j) = (τ', j)
      · have hg : complSiteDepth E F V τ' j = F := by
          simp only [complSiteDepth]
          rw [if_pos ⟨hc.1, hc.2, h⟩]
        rw [hg] at hk
        exact hSeqZeroFromF _ _ _ (not_lt.1 hk)
      · simp only [ZeroDensityData2.fixedSiteProfile]
        rw [if_neg]
        rintro ⟨h1, h2, -⟩
        exact hc ⟨h1, h2⟩
  have hAtVLeM : ∀ τ' j, singleDepth V.1 V.2 F τ' j ≤ m := by
    intro τ' j; unfold singleDepth; split_ifs
    · exact hFLeMBound
    · exact Nat.zero_le _
  have hdR : ∀ τ' j, complSiteDepth E F V τ' j ≤ m := by
    intro τ' j; unfold complSiteDepth; split_ifs
    · exact hFLeMBound
    · exact Nat.zero_le _
  have hap : E.disjointSupports (singleDepth V.1 V.2 F) (complSiteDepth E F V) := by
    intro x y _ _ hfx hgy
    have hxV : x = V := by
      unfold singleDepth at hfx
      split_ifs at hfx with hc
      · exact Prod.ext hc.1 hc.2
      · exact absurd rfl hfx
    unfold complSiteDepth at hgy
    split_ifs at hgy with hc
    · have hy' : E.frobeniusNormalize y = y := by simpa using hc.2.1
      have hyV : y ≠ V := by simpa using hc.2.2
      rw [hxV, hVFixed, hy']
      exact fun h => hyV h.symm
    · exact absurd rfl hgy
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    rw [E.w.card_index_eq_finrank2, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have hTotalSizeBound : ∀ g : DepthProfile L, (∀ τ' j, g τ' j ≤ F) → E.total_layout_size_le g ≤ Fintype.card E.w.D * E.index7 * F := by
    intro g hg
    unfold ZeroDensityData2.total_layout_size_le
    calc ∑ τ', ∑ j ∈ Finset.range E.index7, g τ' j ≤ ∑ tau5 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.index7, F :=
          Finset.sum_le_sum fun τ' _ => Finset.sum_le_sum fun j _ => hg τ' j
      _ = Fintype.card E.w.D * E.index7 * F := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ, hcard, smul_eq_mul,
            smul_eq_mul, mul_assoc]
  have hgV : ∀ τ' j, singleDepth V.1 V.2 F τ' j ≤ F := by
    intro τ' j; unfold singleDepth; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have hRestLeF : ∀ τ' j, complSiteDepth E F V τ' j ≤ F := by
    intro τ' j; unfold complSiteDepth; split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have hTotalSizeLeZCube : ((E.total_layout_size_le (singleDepth V.1 V.2 F) + E.total_layout_size_le (complSiteDepth E F V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h1 := hTotalSizeBound _ hgV
    have h2 := hTotalSizeBound _ hRestLeF
    have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
    have hOneLeCardD : (1 : ℝ) ≤ Fintype.card E.w.D := by exact_mod_cast E.w.one_le_card_index
    have hdc : (Fintype.card E.w.D : ℝ) ≤ E.w.supportedSet := E.w.card_index_le_scale
    have hPowTenLeZ : E.w.supportedSet ^ 10 ≤ E.Z := E.scale_le_S
    have hCardDSqLeZ : (Fintype.card E.w.D : ℝ) ^ 2 ≤ E.Z := by
      have a1 : (Fintype.card E.w.D : ℝ) ^ 2 ≤ (Fintype.card E.w.D : ℝ) ^ 10 := pow_le_pow_right₀ hOneLeCardD (by norm_num)
      have a2 : (Fintype.card E.w.D : ℝ) ^ 10 ≤ E.w.supportedSet ^ 10 := pow_le_pow_left₀ (by linarith) hdc 10
      linarith
    have hTwoCardDLeZ : 2 * (Fintype.card E.w.D : ℝ) ≤ E.Z := by nlinarith
    have hIndexLeZ : (E.index7 : ℝ) ≤ E.Z := by
      have hK : E.index7 ≤ E.g.K := by
        rw [E.primeField]
        have := E.hFiberCondition
        nlinarith
      exact (Nat.cast_le.2 hK).trans E.hKLe12
    have hFLeZ : (F : ℝ) ≤ E.Z := (Nat.cast_le.2 hFLeMBound).trans hI.m_le_Z
    have hsum : ((E.total_layout_size_le (singleDepth V.1 V.2 F) + E.total_layout_size_le (complSiteDepth E F V) : ℕ) : ℝ) ≤
        2 * ((Fintype.card E.w.D : ℝ) * E.index7 * F) := by
      have := Nat.add_le_add h1 h2
      have h' : ((E.total_layout_size_le (singleDepth V.1 V.2 F) + E.total_layout_size_le (complSiteDepth E F V) : ℕ) : ℝ) ≤
          ((Fintype.card E.w.D * E.index7 * F + Fintype.card E.w.D * E.index7 * F : ℕ) : ℝ) := Nat.cast_le.2 this
      push_cast at h' ⊢
      linarith
    have hCountNonneg : (0 : ℝ) ≤ E.index7 := Nat.cast_nonneg _
    have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
    calc ((E.total_layout_size_le (singleDepth V.1 V.2 F) + E.total_layout_size_le (complSiteDepth E F V) : ℕ) : ℝ)
        ≤ 2 * ((Fintype.card E.w.D : ℝ) * E.index7 * F) := hsum
      _ = (2 * (Fintype.card E.w.D : ℝ)) * E.index7 * F := by ring
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul (mul_le_mul hTwoCardDLeZ hIndexLeZ hCountNonneg (by linarith)) hFLeZ hF0 (by positivity)
      _ = E.Z ^ 3 := by ring
  have hAtVBoundLeF : ∀ W, E.classMass (singleDepth V.1 V.2 F) W ≤ F := by
    intro W
    unfold ZeroDensityData2.classMass
    calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.index7).filter (fun x => E.frobeniusNormalize x = W), singleDepth V.1 V.2 F x.1 x.2
        ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.index7).filter (fun x => E.frobeniusNormalize x = W), if x = V then F else 0 := by
          refine Finset.sum_le_sum fun x _ => ?_
          unfold singleDepth
          by_cases h : x = V
          · rw [if_pos h]
            split_ifs
            · exact le_rfl
            · exact Nat.zero_le _
          · rw [if_neg h, if_neg]
            exact fun hc => h (Prod.ext hc.1 hc.2)
      _ ≤ F := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
  have hRestBoundLeF : ∀ W, E.classMass (complSiteDepth E F V) W ≤ F := by
    intro W
    unfold ZeroDensityData2.classMass
    calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.index7).filter (fun x => E.frobeniusNormalize x = W), complSiteDepth E F V x.1 x.2
        ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.index7).filter (fun x => E.frobeniusNormalize x = W), if x = W then F else 0 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxW : E.frobeniusNormalize x = W := (Finset.mem_filter.1 hx).2
          unfold complSiteDepth
          split_ifs with hc h
          · exact le_rfl
          · exfalso
            have hx' : E.frobeniusNormalize x = x := by simpa using hc.2.1
            exact h (hx'.symm.trans hxW)
          · exact Nat.zero_le _
          · exact Nat.zero_le _
      _ ≤ F := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
  exact ⟨hsplit, hSizeParamsAtV, hSizeParamsRest, hSizeParamsFull, hSizeParamsLevel, hWeightAtVLe, hWeightRestLe, hAtVLeM, hdR, hap, hTotalSizeLeZCube, hAtVBoundLeF, hRestBoundLeF⟩

end ZetaTheory.ZeroDensityData2.SiteSplitting

end
