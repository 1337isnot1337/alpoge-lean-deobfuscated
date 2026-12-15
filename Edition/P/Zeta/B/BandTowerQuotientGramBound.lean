/- Reading edition
Constructs a tower with differences supported on consecutive bands and obtains a
dominating profile whose approximant has Gram pairing at most 1/T with the quotient
partition.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.D.DigitTruncationGramBound
public import P.ZeroEstimates.T.TowerTruncationBoundedStepIdentity
public import P.ZeroEstimates.T.TowerDigitApproximationAssembly
public import P.ZeroEstimates.G.GridStepFunctionLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.BandTowerMajorant

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem band_index_eq_of_common_mem {g : ExtendedGridPoint} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.schemeTensor i) (hj : μ ∈ g.schemeTensor j) : i = j := by
  by_contra hNonzero
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.schemeTensor a → μ ∈ g.schemeTensor b → False := by
    intro a b hab ha hb
    have h1 : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.etaPos.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.betaPos.le
    simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases Nat.lt_or_gt_of_ne hNonzero with h | h
  · exact key h hi hj
  · exact key h hj hi

def singleIntervalTower (g : ExtendedGridPoint) (l L m : ℕ) (hK : l + L ≤ g.K) : TowerConstants2 g L where
  hConstants2 := fun i => if i < l + L then m else 0
  anti := by
    intro i j hij
    show (if j < l + L then m else 0) ≤ (if i < l + L then m else 0)
    by_cases h1 : i < l + L
    · rw [if_pos h1]
      split_ifs <;> omega
    · rw [if_neg h1, if_neg (by omega)]
  flat := by
    intro i hi
    show (if i < l + L then m else 0) = (if 0 < l + L then m else 0)
    rw [if_pos (by omega), if_pos (by omega)]
  zero := by
    intro i hi
    show (if i < l + L then m else 0) = 0
    rw [if_neg (by omega)]

theorem single_interval_tower_depth_le (g : ExtendedGridPoint) (l L m : ℕ) (hK : l + L ≤ g.K) : (singleIntervalTower g l L m hK).n ≤ m := by
  show (if 0 < l + L then m else 0) ≤ m
  split_ifs <;> omega

theorem single_interval_tower_difference (g : ExtendedGridPoint) (l L m : ℕ) (hK : l + L ≤ g.K) (i : ℕ) :
    (singleIntervalTower g l L m hK).tensorPowBinomTerm i = if i ∈ Finset.Ico l (l + L) then m else 0 := by
  show (if i < l + L then m else 0) - (if i + L < l + L then m else 0) = _
  by_cases h1 : i < l + L
  · by_cases h2 : l ≤ i
    · rw [if_pos h1, if_neg (by omega), if_pos (Finset.mem_Ico.mpr ⟨h2, h1⟩), Nat.sub_zero]
    · rw [if_pos h1, if_pos (by omega), Nat.sub_self,
        if_neg (fun h => by rw [Finset.mem_Ico] at h; omega)]
  · rw [if_neg h1, if_neg (by omega), if_neg (fun h => by rw [Finset.mem_Ico] at h; omega)]

theorem truncated_profile_of_mem_band {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L) {n i₀ d : ℕ} {μ : ℝ} (hmem : μ ∈ g.schemeTensor i₀)
    (hi : i₀ < n) : t.truncatedDifferenceProfile n d μ = if d < t.tensorPowBinomTerm i₀ then 1 else 0 := by
  unfold TowerConstants2.truncatedDifferenceProfile
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.mpr hi)]
  · split_ifs
    · exact Set.indicator_of_mem hmem _
    · rfl
  · intro j _ hj
    split_ifs
    · exact Set.indicator_of_notMem (fun h' => hj (band_index_eq_of_common_mem h' hmem)) _
    · rfl

theorem truncated_profile_eq_zero_off_bands {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L) {n d : ℕ} {μ : ℝ}
    (h' : ∀ i < n, μ ∉ g.schemeTensor i) : t.truncatedDifferenceProfile n d μ = 0 := by
  unfold TowerConstants2.truncatedDifferenceProfile
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · exact Set.indicator_of_notMem (h' i (Finset.mem_range.mp hi)) _
  · rfl

theorem exists_majorant_quotient_gram_le (hS : BandApproximantExists) : ∃ cF : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 cF sc g →
    ∀ (q₀ : ℕ) [NeZero q₀], q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → IsDecreasingProfile m a → (∀ j μ, a j μ ≤ 1) → g.IsBandConstant a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.schemeTensor i) →
    ∀ k : ℕ, m ≤ k → sc.Y ^ sc.n * (g.β * sc.T) ^ (cF * (sc.n + 1)) ≤ (q₀ : ℝ) ^ k →
      (q₀ : ℝ) ^ k ≤ Real.exp sc.T →
    (∀ η : ℕ → ℝ → ℝ≥0, IsDecreasingProfile sc.n η → g.IsBandConstant η → (∀ j μ, η j μ ≤ 1) →
      Nonempty (w.VanishingWeights sc (q₀ ^ k) η)) →
    ∃ (η : ℕ → ℝ → ℝ≥0) (J' : w.VanishingWeights sc (q₀ ^ k) η), (∀ j μ, a j μ ≤ η j μ) ∧
      ∀ X : SampleDomain → ZMod (q₀ ^ k), Uniform2 X →
        pairing2 (J'.Y X) (partitionValue w.A.toEquivariantModel fun o => (X o).val / q₀ ^ m) ≤ 1 / sc.T := by
  obtain ⟨c, hc⟩ := ZeroEstimates.uniform_bound_of_band_approximant hS (derived_from_shear hS)
  refine ⟨c, ?_⟩
  intro w sc g hApply q₀ _ hq hQLeT l L hlLeL hJoin a m hm ha hA _ haw k hAuxBound hLow hInd hAgreeUpper
  have hNLeM : (singleIntervalTower g l L m hlLeL).n ≤ m := single_interval_tower_depth_le g l L m hlLeL
  have hTruncStepEq : ((singleIntervalTower g l L m hlLeL).trunc (singleIntervalTower g l L m hlLeL).n).toBoundedStep =
      (singleIntervalTower g l L m hlLeL).truncatedDifferenceProfile g.K := TowerConstants2.trunc_toBoundedStep_eq_profile _
  have hIs : IsDecreasingProfile sc.n ((singleIntervalTower g l L m hlLeL).trunc (singleIntervalTower g l L m hlLeL).n).toBoundedStep :=
    TowerConstants2.trunc_isDecreasingProfile _ (hNLeM.trans hm)
  have hTruncStepCondition : g.IsBandConstant ((singleIntervalTower g l L m hlLeL).trunc (singleIntervalTower g l L m hlLeL).n).toBoundedStep := by
    rw [hTruncStepEq]
    refine ⟨fun d i hi μ hμ μ' hμ' => ?_, fun d μ hμ => truncated_profile_eq_zero_off_bands _ hμ⟩
    rw [truncated_profile_of_mem_band _ hμ hi, truncated_profile_of_mem_band _ hμ' hi]
  have hle : ∀ j μ, ((singleIntervalTower g l L m hlLeL).trunc (singleIntervalTower g l L m hlLeL).n).toBoundedStep j μ ≤ 1 := by
    intro j μ
    rw [hTruncStepEq]
    by_cases hμ : ∃ i < g.K, μ ∈ g.schemeTensor i
    · obtain ⟨i, hi, hMuCell⟩ := hμ
      rw [truncated_profile_of_mem_band _ hMuCell hi]
      split_ifs
      · exact le_rfl
      · exact zero_le_one
    · push_neg at hμ
      rw [truncated_profile_eq_zero_off_bands _ hμ]
      exact zero_le_one
  have hALeTruncStep : ∀ j μ, a j μ ≤ ((singleIntervalTower g l L m hlLeL).trunc (singleIntervalTower g l L m hlLeL).n).toBoundedStep j μ := by
    intro j μ
    by_cases h0 : a j μ = 0
    · rw [h0]; exact zero_le
    · obtain ⟨i, hIMem, hMuCell⟩ := haw j μ h0
      have hjm : j < m := by
        by_contra hj
        exact h0 (by rw [ha.2.2.2 j (not_lt.mp hj)]; rfl)
      have hILtK : i < g.K := by
        have := (Finset.mem_Ico.mp hIMem).2
        omega
      rw [hTruncStepEq, truncated_profile_of_mem_band _ hMuCell hILtK, single_interval_tower_difference, if_pos hIMem, if_pos hjm]
      exact hA j μ
  obtain ⟨J⟩ := hAgreeUpper _ hIs hTruncStepCondition hle
  refine ⟨_, J, hALeTruncStep, fun X hX => ?_⟩
  exact hc w sc g hApply ⟨q₀, hq⟩ hQLeT L (singleIntervalTower g l L m hlLeL) (hNLeM.trans hm) hJoin k m hNLeM hAuxBound hLow hInd J X hX

end ZetaTheory.SelectedCoordinatePairs.BandTowerMajorant
