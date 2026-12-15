/- Reading edition
Defines the weight profile supported on one block of consecutive depths, identifies it
with the single-site construction, and bounds from below the pairing of the gathered
profile with a rescaled partition element.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.T.TowerInnerProductLowerBound
public import P.Zeta.B.BandApproximationProfileEstimates
public import P.Zeta.S.SparseSchemeBusemannDecomposition
public import P.Zeta.S.ScaledProjectionEstimates
public import P.Zeta.C.ConstantLadderIdentity
public import P.Zeta.S.SingleSpikeProfile
public import P.Zeta.G.GaloisBlockCountBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace BlockProfile

open Classical in
def blockProfile (τ : L ≃ₐ[ℚ] L) (i F : ℕ) : WeightProfile L :=
  fun τ' j k => if τ' = τ ∧ j = i ∧ k < F then 1 else 0

theorem blockProfile_coe (τ : L ≃ₐ[ℚ] L) (i F k : ℕ) :
    ((blockProfile τ i F τ i k : ℝ≥0) : ℝ) = if k < F then 1 else 0 := by
  unfold blockProfile
  by_cases hk : k < F <;> simp [hk]

theorem weight_blockProfile_eq (E : ZeroDensityData2 L) (τ : L ≃ₐ[ℚ] L) (i F : ℕ) :
    E.weight3 (blockProfile τ i F) = E.weightLevelSet (singleDepth τ i F) := by
  funext τ' k μ
  simp only [weight3, weightLevelSet, blockProfile, singleDepth]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : τ' = τ ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hk : k < F <;> simp [hk]
  · have h' : ¬ (τ' = τ ∧ j = i ∧ k < F) := fun h'' => h ⟨h''.1, h''.2.1⟩
    simp [h, h']

theorem sum_le_of_unique_nonzero {ι : Type*} (S : Finset ι) (g : ι → ℕ) (n : ℕ) (hg : ∀ x ∈ S, g x ≤ n)
    (h1 : ∀ x ∈ S, ∀ y ∈ S, g x ≠ 0 → g y ≠ 0 → x = y) : ∑ x ∈ S, g x ≤ n := by
  by_cases h : ∃ x ∈ S, g x ≠ 0
  · obtain ⟨x, hx, hgx⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx fun y hy hyx => by
      by_contra hgy
      exact hyx (h1 y hy x hx hgy hgx)]
    exact hg x hx
  · push_neg at h
    rw [Finset.sum_eq_zero h]
    exact Nat.zero_le _

theorem sum_range_sub_nat_cast (r : ℝ) (F : ℕ) :
    ∑ i ∈ Finset.range F, (r - i) = r * F - (F : ℝ) * ((F : ℝ) - 1) / 2 := by
  induction F with
  | zero => simp
  | succ F ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem admissible_of_modulus_conditions (E : ZeroDensityData2 L) {m r q : ℕ} (h : E.IsAdmissibleModulus3 m r q) : E.AdmissibleModulus m r q := by
  obtain ⟨h1, h2, h3⟩ := h
  have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hOneLeUpsilon2 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hOneLeUpsilon
  refine ⟨?_, ?_, h3⟩
  · rcases le_or_gt 0 (E.sc.Y ^ m) with hY | hY
    · calc E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.sc.Y ^ m * (E.Υ : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeUpsilon2 (by norm_num)) hY
        _ ≤ q := h1
    · have h0 : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) 2)
      exact h0.trans (Nat.cast_nonneg q)
  · calc E.P ^ r * E.Υ ^ 2 ≤ E.P ^ r * E.Υ ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hOneLeUpsilon (by norm_num))
      _ ≤ q := h2

end BlockProfile

open BlockProfile SingleSpike

theorem pairing_lower_bound_depth_sum (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (n r q : ℕ) [NeZero q] (f : DepthProfile L) (t : ℝ) (X : SampleDomain → ResidueVector E.w.D q),
      1 ≤ n → n ≤ r → (r : ℝ) ≤ E.Z → (∀ τ j, f τ j ≤ n) →
      (∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.index7 → y.2 < E.index7 → f x.1 x.2 ≠ 0 → f y.1 y.2 ≠ 0 →
        E.frobeniusNormalize x = E.frobeniusNormalize y → x = y) →
      (∀ τ j, j < E.index7 → f τ j ≠ 0 → (r : ℝ) * E.bandScale j ≤ t) → t ≤ E.g.β * E.Z →
      E.SizeParams n (E.weightLevelSet f) q → E.IsAdmissibleModulus3 n r q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → Uniform2 X →
      ∑ τ, ∑ j ∈ Finset.range E.index7,
          E.bandWidth * E.bandScale j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.evalOrZero (E.weightLevelSet f) q X) (E.S.nu2 (t.toNNReal • partitionValue E.w.W (E.upper_companion r X))) := by
  intro k
  obtain ⟨k', c1, hc1⟩ := localPairScore hH (k + 3)
  obtain ⟨c2, hSecondBoundSpec⟩ := weight_stability_of_level_bound hH k'
  obtain ⟨thirdBound, hc3⟩ := sum_singleton_busemann_le_of_sparse hH (k + 1)
  obtain ⟨fourthBound, hFourthBoundSpec⟩ := scaled_proj_volume_zero_dist_le (L := L)
  refine ⟨max (max c1 c2) (max thirdBound fourthBound), ?_⟩
  intro E hE n r q _ f t X hn hnr hRankLe hFCondition hBase hLow ht hMemAll hValid hAuxCondition hX
  classical
  have hWithinBoundsCOne : E.withinBounds c1 := hE.mono (by omega)
  have hWithinSecondBound : E.withinBounds c2 := hE.mono (by omega)
  have hWithinThirdBound : E.withinBounds thirdBound := hE.mono (by omega)
  have hWithinFourthBound : E.withinBounds fourthBound := hE.mono (by omega)
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.betaPos
  have hBetaZNonneg : 0 ≤ E.g.β * E.Z := mul_nonneg hβ.le hZPos.le
  have hrLeScaleN : r ≤ E.sc.n := by
    have := E.hZLeNPrime
    exact_mod_cast hRankLe.trans this
  have hNLeZ : (n : ℝ) ≤ E.Z := (Nat.cast_le.mpr hnr).trans hRankLe
  have hNLeScaleN : n ≤ E.sc.n := hnr.trans hrLeScaleN
  have hr1 : 1 ≤ r := hn.trans hnr
  have hRLeZCube : (r : ℝ) ≤ E.Z ^ 3 := hRankLe.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hScaleAux8 := admissible_of_modulus_conditions E hValid
  have hmax : (max t 0).toNNReal = t.toNNReal := by
    rcases le_total 0 t with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, Real.toNNReal_zero, Real.toNNReal_of_nonpos h]
  obtain ⟨hvol, hdist⟩ := hFourthBoundSpec E hWithinFourthBound n r q (max t 0) X hn hRankLe (le_max_right _ _) (max_le ht hBetaZNonneg) hValid hX
  rw [hmax] at hvol hdist
  obtain ⟨f', hf'⟩ : ∃ f' : DepthProfile L, f' = fun τ j => if j < E.index7 then f τ j else 0 := ⟨_, rfl⟩
  have hWeightLevelSetEq : E.weightLevelSet f' = E.weightLevelSet f := by
    funext τ k μ
    simp only [weightLevelSet, hf']
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (Finset.mem_range.mp hj)]
  have hFPrimeLeN : ∀ τ j, f' τ j ≤ n := by
    intro τ j
    rw [hf']
    simp only
    split_ifs
    exacts [hFCondition τ j, Nat.zero_le _]
  have hSupportPrimeSubset : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, f' x.1 x.2 ≠ 0 → x.2 < E.index7 ∧ f x.1 x.2 ≠ 0 := by
    intro x hx
    rw [hf'] at hx
    simp only at hx
    split_ifs at hx with h
    · exact ⟨h, hx⟩
    · exact absurd rfl hx
  have hSupportPairProperty : ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f' x.1 x.2 ≠ 0 → f' y.1 y.2 ≠ 0 →
      E.frobeniusNormalize x = E.frobeniusNormalize y → x = y := by
    intro x y hx hy hxy
    obtain ⟨hx1, hx2⟩ := hSupportPrimeSubset x hx
    obtain ⟨hy1, hy2⟩ := hSupportPrimeSubset y hy
    exact hBase x y hx1 hy1 hx2 hy2 hxy
  have hFPrimeRankLe : ∀ V, E.classMass f' V ≤ r := by
    intro V
    unfold classMass
    refine (sum_le_of_unique_nonzero _ _ n (fun x _ => hFPrimeLeN _ _) fun x hx y hy hfx hfy => ?_).trans hnr
    exact hSupportPairProperty x y hfx hfy (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
  have hFPrimeSizeParams : E.SizeParams n (E.weightLevelSet f') q := by
    rw [hWeightLevelSetEq]
    exact hMemAll
  have hsum := hc3 E hWithinThirdBound n r q f' X (E.S.nu2 (t.toNNReal • partitionValue E.w.W (E.upper_companion r X))) hn hRLeZCube hFPrimeLeN hSupportPairProperty
    hFPrimeRankLe hFPrimeSizeParams hScaleAux8 hX hvol hdist
  rw [hWeightLevelSetEq] at hsum
  have he : ∀ τ, ∑ j ∈ Finset.range E.index7,
      E.S.b (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ j (f' τ j))) q X) (E.S.nu2 (t.toNNReal • partitionValue E.w.W (E.upper_companion r X))) =
      ∑ j ∈ Finset.range E.index7,
      E.S.b (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ j (f τ j))) q X) (E.S.nu2 (t.toNNReal • partitionValue E.w.W (E.upper_companion r X))) := by
    intro τ
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hf']
    simp only [if_pos (Finset.mem_range.mp hj)]
  simp only [he] at hsum
  have hWeightTermBound : ∀ τ, ∀ j ∈ Finset.range E.index7,
      E.bandWidth * E.bandScale j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) -
          E.g.β * (E.Z ^ (k + 3))⁻¹ ≤
        E.S.b (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ j (f τ j))) q X)
          (E.S.nu2 (t.toNNReal • partitionValue E.w.W (E.upper_companion r X))) := by
    intro τ j hj
    have hJLtLimit := Finset.mem_range.mp hj
    have hOneLeExp : 1 ≤ Real.exp ((j : ℝ) * E.N₁ * E.g.η) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) E.g.etaPos.le)
    have hWeightNonneg : 0 ≤ E.bandScale j := mul_nonneg hβ.le (Real.exp_pos _).le
    have hBetaDivTLe : E.g.β / E.sc.T ≤ E.bandScale j := by
      have h1 : E.g.β / E.sc.T ≤ E.g.β := div_le_self hβ.le (by linarith [E.sc.hundred_le_T])
      have h2 : E.g.β * 1 ≤ E.g.β * Real.exp ((j : ℝ) * E.N₁ * E.g.η) :=
        mul_le_mul_of_nonneg_left hOneLeExp hβ.le
      unfold bandScale
      linarith
    have hMaxTNonneg : (0 : ℝ) ≤ max t 0 := le_max_right _ _
    have hTLeMax : t ≤ max t 0 := le_max_left _ _
    have hMaxTLeBetaZ : max t 0 ≤ E.g.β * E.Z := max_le ht hBetaZNonneg
    obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, σ = fun i => if i < r then max t 0 else 0 := ⟨_, rfl⟩
    obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, α = fun i =>
        if f τ j = 0 then 0 else if i < r then ((r : ℝ) - i) * E.bandScale j else 0 := ⟨_, rfl⟩
    have hanti : Antitone σ := by
      intro a b hab
      rw [hσ]
      simp only
      split_ifs <;> first | exact le_rfl | exact hMaxTNonneg | omega
    have hSigmaLeBetaZ : ∀ i, σ i ≤ E.g.β * E.Z := by
      intro i
      rw [hσ]
      simp only
      split_ifs
      exacts [hMaxTLeBetaZ, hBetaZNonneg]
    have hSigmaZeroAfterR : ∀ i, r ≤ i → σ i = 0 := by
      intro i hi
      rw [hσ]
      simp only
      rw [if_neg (by omega)]
    have hα0 : ∀ i, r ≤ i → α i = 0 := by
      intro i hi
      rw [hα]
      simp only
      split_ifs <;> first | rfl | omega
    have hAlphaLeSigma : ∀ i, α i ≤ σ i := by
      intro i
      rw [hα, hσ]
      simp only
      by_cases h0 : f τ j = 0
      · simp only [h0, ↓reduceIte]
        split_ifs
        exacts [hMaxTNonneg, le_rfl]
      · by_cases hi : i < r
        · simp only [h0, hi, ↓reduceIte]
          have hl := hLow τ j hJLtLimit h0
          have h3 : ((r : ℝ) - i) * E.bandScale j ≤ r * E.bandScale j :=
            mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) hWeightNonneg
          linarith
        · simp [h0, hi]
    have hAlphaDiffBounds : ∀ i, α i - α (i + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ α i - α (i + 1) ∧ α i - α (i + 1) ≤ E.bandScale j) := by
      intro i
      rw [hα]
      simp only
      by_cases h0 : f τ j = 0
      · left
        simp [h0]
      · by_cases hi1 : i + 1 < r
        · have hi : i < r := by omega
          simp only [h0, hi, hi1, ↓reduceIte]
          right
          have h4 : ((r : ℝ) - i) * E.bandScale j - ((r : ℝ) - ((i + 1 : ℕ) : ℝ)) * E.bandScale j =
              E.bandScale j := by
            push_cast
            ring
          rw [h4]
          exact ⟨hBetaDivTLe, le_rfl⟩
        · by_cases hi : i < r
          · have hri : (r : ℝ) - i = 1 := by
              have h5 : r = i + 1 := by omega
              rw [h5]
              push_cast
              ring
            simp only [h0, hi, hi1, ↓reduceIte]
            right
            rw [hri, one_mul, sub_zero]
            exact ⟨hBetaDivTLe, le_rfl⟩
          · have hSuccNotLtR : ¬ i + 1 < r := by omega
            simp only [h0, hi, hSuccNotLtR, ↓reduceIte]
            left
            ring
    have hSupportSingleton : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, singleDepth τ j (f τ j) x.1 x.2 ≠ 0 → x = (τ, j) := by
      intro x hx
      by_contra hc
      apply hx
      simp only [singleDepth]
      rw [if_neg]
      intro h
      exact hc (Prod.ext h.1 h.2)
    have hSingletonSizeParams : E.SizeParams n (E.weight3 (blockProfile τ j (f τ j))) q := by
      rw [weight_blockProfile_eq]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hMemAll
      exact ⟨h1, h2, h3, spike_bounded_profile E h4 τ j, h5⟩
    have hLocalEstimate3 : E.liftStable n r (E.Z ^ k')⁻¹ (E.weight3 (blockProfile τ j (f τ j))) := by
      refine hSecondBoundSpec E hWithinSecondBound n r (blockProfile τ j (f τ j)) (singleDepth τ j (f τ j)) hn hNLeZ hNLeScaleN hRLeZCube ?_ ?_ ?_ ?_
      · intro τ' j'
        simp only [singleDepth]
        split_ifs
        exacts [hFCondition τ j, Nat.zero_le _]
      · rw [weight_blockProfile_eq]
        exact spike_bounded_profile E hMemAll.2.2.2.1 τ j
      · intro τ' j' μ
        exact (congrFun (congrFun (congrFun (weight_blockProfile_eq E τ j (f τ j)) τ') j') μ).le
      · intro V
        unfold classMass
        refine sum_le_of_unique_nonzero _ _ r (fun x _ => ?_) fun x _ y _ hx hy => (hSupportSingleton x hx).trans (hSupportSingleton y hy).symm
        simp only [singleDepth]
        split_ifs
        exacts [(hFCondition τ j).trans hnr, Nat.zero_le _]
    have key := hc1 E hWithinBoundsCOne n r r q σ α τ j (blockProfile τ j (f τ j)) X hn hnr le_rfl hRankLe hrLeScaleN hJLtLimit hanti
      hSigmaLeBetaZ hSigmaZeroAfterR hα0 hAlphaLeSigma hAlphaDiffBounds hSingletonSizeParams hLocalEstimate3 hScaleAux8 hAuxCondition hX
    rw [weight_blockProfile_eq, hσ, ladder_const_eq_smul_proj E hr1 t X] at key
    have hAlphaWeightedSumEq : ∑ i ∈ Finset.range r, α i * ((blockProfile τ j (f τ j) τ j i : ℝ≥0) : ℝ) =
        E.bandScale j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) := by
      by_cases h0 : f τ j = 0
      · rw [hα]
        simp [h0]
      · have hfr : f τ j ≤ r := (hFCondition τ j).trans hnr
        rw [← Finset.sum_range_add_sum_Ico _ hfr]
        have h1 : ∑ i ∈ Finset.range (f τ j), α i * ((blockProfile τ j (f τ j) τ j i : ℝ≥0) : ℝ) =
            ∑ i ∈ Finset.range (f τ j), ((r : ℝ) - i) * E.bandScale j := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          rw [hα, blockProfile_coe]
          simp [h0, hi', show i < r by omega]
        have h2 : ∑ i ∈ Finset.Ico (f τ j) r, α i * ((blockProfile τ j (f τ j) τ j i : ℝ≥0) : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' := (Finset.mem_Ico.mp hi).1
          rw [blockProfile_coe]
          simp [show ¬ i < f τ j by omega]
        rw [h1, h2, add_zero, ← Finset.sum_mul, sum_range_sub_nat_cast]
        ring
    rw [hAlphaWeightedSumEq] at key
    linarith
  have hSumLe := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (hj : j ∈ Finset.range E.index7) => hWeightTermBound τ j hj
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Finset.card_univ,
    nsmul_eq_mul] at hSumLe
  have hcard := card_galois_mul_blocks_le_sq E
  have hw : 0 ≤ E.g.β * (E.Z ^ (k + 3))⁻¹ := mul_nonneg hβ.le (inv_nonneg.mpr (pow_nonneg hZPos.le _))
  have hw1 : 0 ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := mul_nonneg hβ.le (inv_nonneg.mpr (pow_nonneg hZPos.le _))
  have e1 : (E.Z ^ (k + 3))⁻¹ * E.Z ^ 2 = (E.Z ^ (k + 1))⁻¹ := by
    field_simp
    ring
  have e2 : (E.Z ^ (k + 1))⁻¹ * E.Z = (E.Z ^ k)⁻¹ := by
    field_simp
    ring
  have hCardMulErrorLe : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.index7 * (E.g.β * (E.Z ^ (k + 3))⁻¹)) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.index7 * (E.g.β * (E.Z ^ (k + 3))⁻¹)) =
          ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.index7) * (E.g.β * (E.Z ^ (k + 3))⁻¹) := by ring
      _ ≤ E.Z ^ 2 * (E.g.β * (E.Z ^ (k + 3))⁻¹) := mul_le_mul_of_nonneg_right hcard hw
      _ = E.g.β * ((E.Z ^ (k + 3))⁻¹ * E.Z ^ 2) := by ring
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by rw [e1]
  have hDoubleErrorLe : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [← e2]
    nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ E.Z by linarith) hw1]
  linarith

end ZetaTheory.ZeroDensityData2

end
