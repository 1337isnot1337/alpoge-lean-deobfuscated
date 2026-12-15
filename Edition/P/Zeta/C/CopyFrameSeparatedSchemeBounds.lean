/- Reading edition
Constructs two separated schemes, bounds their fiber sums and combined size, and obtains
residue stability for the copy frame profiles c and y at depth 2r.
-/

module

public import P.Zeta.W.WeightedBoxSumCombinations
public import P.Zeta.F.FixedSiteProfileQuadraticIdentity
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.C.CellBlockCombinatorics
public import P.Zeta.B.BandApproximationProfileEstimates
public import P.Zeta.C.CoverWeightsAndGramErrorBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameEstimates.SeparatedSchemeStability
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Defs

variable {E : ZeroDensityData2 L}

open Classical in
def fixedSlotDepths (F : E.CopyFrame) : DepthProfile L :=
  fun τ' j => if j < E.index7 ∧ E.frobeniusNormalize (τ', j) = (τ', j) ∧ (τ', j) ≠ F.V then F.r else 0

def pairDepths (F : E.CopyFrame) : DepthProfile L := singleDepth F.τ F.i F.f + singleDepth F.V.1 F.V.2 F.r

end Defs

section Lemmas

variable {E : ZeroDensityData2 L}

theorem representative_idempotent3 (x : (L ≃ₐ[ℚ] L) × ℕ) : E.frobeniusNormalize (E.frobeniusNormalize x) = E.frobeniusNormalize x := by
  have hm : 0 < E.m₁ := E.hFiberBound2
  have hq : (E.index7 - 1 - (E.frobeniusNormalize x).2) / E.m₁ = 0 := by
    show (E.index7 - 1 - (x.2 + (E.index7 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.index7 - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.frobeniusNormalize (E.frobeniusNormalize x) = (E.Frame2⁻¹ ^ ((E.index7 - 1 - (E.frobeniusNormalize x).2) / E.m₁) * (E.frobeniusNormalize x).1,
    (E.frobeniusNormalize x).2 + (E.index7 - 1 - (E.frobeniusNormalize x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem index_lt_representative_index2 (F : E.CopyFrame) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.hFiberBound2
  have hq : 0 < (E.index7 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.hIndexLt4; omega) hm
  show F.i < F.i + (E.index7 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.index7 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem profile_c_on (F : E.CopyFrame) : GaloisWeightFamily.On2 E.g F.m F.c := by
  unfold CopyFrame.c
  refine FixedSiteApproximation.ProfileQuadraticForm.bounded_profile_on_weight2 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_le_one E F.r (fun _ _ k => F.sigma_le k) τ j k
  · split_ifs
    · exact le_rfl
    · exact FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_succ_le E F.r (fun _ _ => F.hAnti2) τ j k
  · split_ifs
    · rfl
    · exact FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_eq_zero_of_le E _ (F.r_le.trans hk) τ j

theorem other_fixed_scheme_le_r (F : E.CopyFrame) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : fixedSlotDepths F τ j ≤ F.r := by
  unfold fixedSlotDepths
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem two_site_scheme_le_r (F : E.CopyFrame) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : pairDepths F τ j ≤ F.r := by
  have hV := index_lt_representative_index2 F
  have hf := F.stage_identity
  simp only [pairDepths, Pi.add_apply, singleDepth]
  split_ifs with h1 h2 h2
  · exfalso
    have e1 := h1.2
    have e2 := h2.2
    omega
  · omega
  · omega
  · omega

theorem profile_c_le_other_fixed_weight (F : E.CopyFrame) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    F.c τ k μ ≤ E.weightLevelSet (fixedSlotDepths F) τ k μ := by
  simp only [CopyFrame.c, ZeroDensityData2.weight3, ZeroDensityData2.weightLevelSet]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases hV : (τ, j) = F.V
  · rw [if_pos hV, zero_mul]
    split_ifs
    · exact zero_le
    · exact le_rfl
  · rw [if_neg hV]
    by_cases hc : j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) ∧ k < F.r
    · have hg : fixedSlotDepths F τ j = F.r := by
        unfold fixedSlotDepths
        rw [if_pos ⟨hc.1, hc.2.1, hV⟩]
      rw [if_pos (by rw [hg]; exact hc.2.2)]
      exact (mul_le_mul_of_nonneg_right
        (FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_le_one E F.r (fun _ _ k => F.sigma_le k) τ j k)
        (zero_le)).trans_eq (one_mul _)
    · rw [FixedSiteApproximation.ProfileQuadraticForm.fixed_site_profile_apply, if_neg hc, zero_mul]
      exact zero_le

theorem two_site_other_fixed_separated (F : E.CopyFrame) : E.disjointSupports (pairDepths F) (fixedSlotDepths F) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ _ _ hfx hgy
  have hy : E.frobeniusNormalize (c, d) = (c, d) ∧ (c, d) ≠ F.V := by
    unfold fixedSlotDepths at hgy
    split_ifs at hgy with h
    · exact ⟨h.2.1, h.2.2⟩
    · exact absurd rfl hgy
  have hx : E.frobeniusNormalize (a, b) = F.V := by
    simp only [pairDepths, Pi.add_apply, singleDepth] at hfx
    by_cases h1 : a = F.τ ∧ b = F.i
    · rw [h1.1, h1.2]
      rfl
    · rw [if_neg h1, zero_add] at hfx
      split_ifs at hfx with h2
      · have : (a, b) = F.V := Prod.ext h2.1 h2.2
        rw [this]
        exact representative_idempotent3 (F.τ, F.i)
      · exact absurd rfl hfx
  rw [hx, hy.1]
  exact fun h => hy.2 h.symm

theorem single_site_total_le (E : ZeroDensityData2 L) (τ₀ : L ≃ₐ[ℚ] L) (i f : ℕ) : E.total_layout_size_le (singleDepth τ₀ i f) ≤ f := by
  classical
  unfold ZeroDensityData2.total_layout_size_le singleDepth
  calc (∑ τ, ∑ j ∈ Finset.range E.index7, if τ = τ₀ ∧ j = i then f else 0)
      ≤ ∑ τ, if τ = τ₀ then f else 0 := by
        refine Finset.sum_le_sum fun τ _ => ?_
        by_cases h : τ = τ₀
        · rw [if_pos h]
          calc (∑ j ∈ Finset.range E.index7, if τ = τ₀ ∧ j = i then f else 0)
              ≤ ∑ j ∈ Finset.range E.index7, if j = i then f else 0 :=
                Finset.sum_le_sum fun j _ => by
                  by_cases hj : j = i
                  · simp [h, hj]
                  · simp [hj]
            _ ≤ f := by
                rw [Finset.sum_ite_eq']
                split_ifs <;> simp
        · simp [h]
    _ ≤ f := by
        rw [Finset.sum_ite_eq']
        simp

theorem two_site_total_le (F : E.CopyFrame) : E.total_layout_size_le (pairDepths F) ≤ F.f + F.r := by
  have h1 := single_site_total_le E F.τ F.i F.f
  have h2 := single_site_total_le E F.V.1 F.V.2 F.r
  have he : E.total_layout_size_le (pairDepths F) = E.total_layout_size_le (singleDepth F.τ F.i F.f) + E.total_layout_size_le (singleDepth F.V.1 F.V.2 F.r) := by
    simp only [ZeroDensityData2.total_layout_size_le, pairDepths, Pi.add_apply, Finset.sum_add_distrib]
  omega

theorem other_fixed_total_le (F : E.CopyFrame) :
    E.total_layout_size_le (fixedSlotDepths F) ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.index7 * F.r) := by
  unfold ZeroDensityData2.total_layout_size_le
  calc (∑ τ, ∑ j ∈ Finset.range E.index7, fixedSlotDepths F τ j) ≤ ∑ automorphism2 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.index7, F.r :=
        Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => other_fixed_scheme_le_r F τ j
    _ = _ := by simp

theorem other_fixed_fiber_sum_le_r (F : E.CopyFrame) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.classMass (fixedSlotDepths F) V ≤ F.r := by
  classical
  unfold ZeroDensityData2.classMass
  calc (∑ x ∈ (Finset.univ ×ˢ Finset.range E.index7).filter (fun x => E.frobeniusNormalize x = V), fixedSlotDepths F x.1 x.2)
      ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.index7).filter (fun x => E.frobeniusNormalize x = V),
          if V = x then F.r else 0 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := (Finset.mem_filter.mp hx).2
        unfold fixedSlotDepths
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          have e : E.frobeniusNormalize x = x := by simpa only [Prod.mk.eta] using h1.2.1
          exact h2 (hx'.symm.trans e)
        · exact Nat.zero_le _
        · exact le_rfl
    _ ≤ F.r := by
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp

theorem fiber_sum_le_total (f : DepthProfile L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.classMass f V ≤ E.total_layout_size_le f := by
  classical
  unfold ZeroDensityData2.classMass ZeroDensityData2.total_layout_size_le
  rw [← Finset.sum_product' (f := fun τ j => f τ j)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem four_le_z (E : ZeroDensityData2 L) : (4 : ℝ) ≤ E.Z := by
  have h1 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  linarith [CellBlocks.card_galois_le_scale_div_four E]

end Lemmas

theorem pair_and_fixed_slot_depth_bounds : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame,
    (∀ τ j μ, F.c τ j μ ≤ E.weightLevelSet (fixedSlotDepths F) τ j μ) ∧ E.disjointSupports (pairDepths F) (fixedSlotDepths F) ∧
      (∀ V, E.classMass (pairDepths F) V ≤ 2 * F.r) ∧ (∀ V, E.classMass (fixedSlotDepths F) V ≤ 2 * F.r) ∧
      ((E.total_layout_size_le (pairDepths F) + E.total_layout_size_le (fixedSlotDepths F) : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ (∀ τ j, pairDepths F τ j ≤ F.m) ∧
      ∀ τ j, fixedSlotDepths F τ j ≤ F.m := by
  refine ⟨0, fun E _ F => ?_⟩
  have hf := F.stage_identity
  have hr := F.r_le
  refine ⟨profile_c_le_other_fixed_weight F, two_site_other_fixed_separated F, fun V => ?_, fun V => ?_, ?_, fun τ j => (two_site_scheme_le_r F τ j).trans hr,
    fun τ j => (other_fixed_scheme_le_r F τ j).trans hr⟩
  · have := (fiber_sum_le_total (pairDepths F) V).trans (two_site_total_le F)
    omega
  · have := other_fixed_fiber_sum_le_r F V
    omega
  · have hDataZ := four_le_z E
    have hG := CellBlocks.card_galois_le_scale_div_four E
    have hK := CellBlocks.num_blocks_le_scale_div_two E
    have hs := two_site_total_le F
    have hg := other_fixed_total_le F
    have hMLeZ3 := F.m_le_Z
    have hrR : (F.r : ℝ) ≤ F.m := by exact_mod_cast hr
    have hfR : (F.f : ℝ) ≤ F.r := by exact_mod_cast hf
    have hSizeLeFAddR : (E.total_layout_size_le (pairDepths F) : ℝ) ≤ F.f + F.r := by exact_mod_cast hs
    have hSizeLeAutCardMul : (E.total_layout_size_le (fixedSlotDepths F) : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.index7 * F.r) := by exact_mod_cast hg
    have hr0 : (0 : ℝ) ≤ F.r := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ E.index7 := Nat.cast_nonneg _
    have hKr : (E.index7 : ℝ) * F.r ≤ E.Z / 2 * E.Z := mul_le_mul hK (hrR.trans hMLeZ3) hr0 (by linarith)
    have hCardAutMulLe : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.index7 * F.r) ≤ E.Z / 4 * (E.Z / 2 * E.Z) :=
      mul_le_mul hG hKr (mul_nonneg hK0 hr0) (by linarith)
    push_cast
    nlinarith

theorem joinAt (hH : Quantitative2.BandApproximantExists L) : ∀ k' : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame,
    E.liftStable F.m (2 * F.r) (E.Z ^ k')⁻¹ F.c ∧ E.liftStable F.m (2 * F.r) (E.Z ^ k')⁻¹ F.y := by
  intro k'
  obtain ⟨c, hc⟩ := ZeroDensityData2.weight_stability_of_level_bound hH k'
  refine ⟨c, fun E hE F => ?_⟩
  have hDataZ := four_le_z E
  have hMLeZ3 := F.m_le_Z
  have hrR : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
  have hTwoRLeZCube : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have hRLeZ : (F.r : ℝ) ≤ E.Z := hrR.trans hMLeZ3
    have h3 : 2 * E.Z ≤ E.Z ^ 3 := by
      have e : E.Z ^ 3 = E.Z ^ 2 * E.Z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    push_cast
    linarith
  have hf := F.stage_identity
  have hr := F.r_le
  constructor
  · exact hc E hE F.m (2 * F.r) _ (fixedSlotDepths F) F.hOneLeM6 F.m_le_Z F.m_le_n hTwoRLeZCube
      (fun τ j => (other_fixed_scheme_le_r F τ j).trans hr) (profile_c_on F) (profile_c_le_other_fixed_weight F)
      (fun V => (other_fixed_fiber_sum_le_r F V).trans (by omega))
  · have hEntryLeM : ∀ τ j, singleDepth F.τ F.i F.f τ j ≤ F.m := fun τ j => by
      simp only [singleDepth]
      split_ifs
      · omega
      · exact Nat.zero_le _
    have key := hc E hE F.m (2 * F.r) (CoverEstimates.levelIndicator3 (singleDepth F.τ F.i F.f)) (singleDepth F.τ F.i F.f)
      F.hOneLeM6 F.m_le_Z F.m_le_n hTwoRLeZCube hEntryLeM
      (by rw [CoverEstimates.weight_level_indicator]; exact SliceDecomposition.hMapLevels E hEntryLeM)
      (fun τ j μ => by rw [CoverEstimates.weight_level_indicator])
      (fun V => ((fiber_sum_le_total _ V).trans (single_site_total_le E _ _ _)).trans (by omega))
    rw [CoverEstimates.weight_level_indicator] at key
    exact key

end ZetaTheory.ZeroDensityData2.CopyFrameEstimates.SeparatedSchemeStability

end
