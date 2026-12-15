/- Reading edition
Collects positivity, monotonicity, and threshold facts for block scales, leaf ramps, and
geometric layers. Computes truncated-difference profiles, and identifies tower levels as
flat or as given by imported level bounds.
-/

module
public import P.AuxiliaryBounds.C.CappedTowerProfileProperties
public import P.AuxiliaryBounds.L.LevelCountingComparisons
public import P.AuxiliaryBounds.W.WeightedThresholdSumProperties
public import P.ZeroEstimates.P.ProjectiveLevelCountAndDepth

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.TilingTowerConstruction

open ZeroEstimates.RectangleRepresentation ZeroEstimates.LevelCounting
open scoped NNReal

section
variable {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ}


theorem blockLogScale_pos (hm : 12 ≤ m) : 0 < profileHeightBound (blockParam m) := by
  unfold profileHeightBound
  have h1 : (12 : ℝ) ≤ rectangleScale (blockParam m) := by
    have : 12 ≤ rectangleScale (blockParam m) := by unfold rectangleScale blockParam; omega
    exact_mod_cast this
  have := Real.log_pos (by linarith : (1 : ℝ) < rectangleScale (blockParam m))
  linarith

theorem two_le_blockParam2 (hm : 12 ≤ m) : 2 ≤ blockParam m := by
  unfold blockParam; omega

theorem sideLength_blockParam_le (hm : 12 ≤ m) : rectangleScale (blockParam m) ≤ m := by
  unfold rectangleScale blockParam; omega

theorem threshold_nonneg3 (hm : 12 ≤ m) (A a : ℕ) : 0 ≤ heightGridLevel (blockParam m) A a := by
  unfold heightGridLevel
  have : 0 ≤ profileHeightBound (blockParam m) := (blockLogScale_pos hm).le
  positivity

theorem threshold_mono4 (hm : 12 ≤ m) (A a : ℕ) :
    heightGridLevel (blockParam m) A a ≤ heightGridLevel (blockParam m) A (a + 1) := by
  unfold heightGridLevel
  have : 0 ≤ profileHeightBound (blockParam m) := (blockLogScale_pos hm).le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ this
  exact_mod_cast Nat.le_succ a

theorem exists_layer_mem {μ : ℝ} {n : ℕ} (h0 : g.β < μ) (hn : μ ≤ g.β * Real.exp (n * g.η)) :
    ∃ i < n, μ ∈ g.windowBand i := by
  classical
  have hex : ∃ j : ℕ, μ ≤ g.β * Real.exp (j * g.η) := ⟨n, hn⟩
  have hj : μ ≤ g.β * Real.exp ((Nat.find hex : ℕ) * g.η) := Nat.find_spec hex
  have hjn : Nat.find hex ≤ n := Nat.find_min' hex hn
  have hFindMinimal : ∀ i, i < Nat.find hex → ¬ μ ≤ g.β * Real.exp (i * g.η) := fun i hi => Nat.find_min hex hi
  generalize Nat.find hex = j at hj hjn hFindMinimal
  cases j with
  | zero =>
    simp at hj
    linarith
  | succ i =>
    refine ⟨i, by omega, lt_of_not_ge (hFindMinimal i (Nat.lt_succ_self i)), ?_⟩
    have e : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [e] at hj
    exact hj

theorem leftLeaf_zero2 (A b : ℕ) : clippedAffineRamp A b 0 = 0 := by
  unfold clippedAffineRamp
  rw [mul_zero, zero_sub, max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _)), min_eq_right zero_le_one]

theorem singleLayerProfile_eq (γ : ℝ → ℝ≥0) (d : ℕ) (μ : ℝ) :
    singleLayerProfile γ d μ = if d = 0 then γ μ else 0 := by
  unfold singleLayerProfile
  split_ifs <;> rfl

theorem leftLeaf_eq_zero_of_le {B A a : ℕ} (hA : 0 < A) (hPos22 : 0 < profileHeightBound B) {x : ℝ}
    (hx : x ≤ heightGridLevel B A a) : clippedAffineRamp A a (x / profileHeightBound B) = 0 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  unfold heightGridLevel at hx
  have h1 := (le_div_iff₀ hA').mp hx
  have h2 : (A : ℝ) * (x / profileHeightBound B) ≤ a := by
    rw [mul_div_assoc', div_le_iff₀ hPos22]
    linarith
  unfold clippedAffineRamp
  rw [max_eq_right (by linarith), min_eq_right zero_le_one]

theorem leftLeaf_eq_one_of_ge {B A a : ℕ} (hA : 0 < A) (hPos22 : 0 < profileHeightBound B) {x : ℝ}
    (hx : heightGridLevel B A (a + 1) ≤ x) : clippedAffineRamp A a (x / profileHeightBound B) = 1 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  unfold heightGridLevel at hx
  push_cast at hx
  have h1 := (div_le_iff₀ hA').mp hx
  have h2 : (a : ℝ) + 1 ≤ (A : ℝ) * (x / profileHeightBound B) := by
    rw [mul_div_assoc', le_div_iff₀ hPos22]
    linarith
  unfold clippedAffineRamp
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]

theorem lt_levelBound_iff {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (hd : 1 ≤ d) : d < aboveThresholdCount B c y ↔ c < weightedIterateProfile B y d := by
  constructor
  · intro h'
    exact lt_of_lt_count hd (lt_of_lt_of_le h' (le_max_right _ _))
  · intro h'
    have := lt_count_of_lt hB hc hy h'
    unfold importedProjectiveLevelBound at this
    omega

theorem lt_importedBound_iff {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    d < importedProjectiveLevelBound B c y ↔ d < aboveThresholdCount B c y := by
  unfold importedProjectiveLevelBound
  omega

theorem not_mem_layer_of_le_beta {i : ℕ} {μ : ℝ} (hμ : μ ≤ g.β) : μ ∉ g.windowBand i := by
  intro hm
  have h1 : g.β ≤ g.β * Real.exp (i * g.η) :=
    le_mul_of_one_le_right g.beta_pos.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i) g.eta_pos.le))
  linarith [hm.1]

theorem not_mem_layer_of_large {n i : ℕ} {μ : ℝ} (hi : i < n) (hμ : g.β * Real.exp (n * g.η) < μ) :
    μ ∉ g.windowBand i := by
  intro hm
  have hISuccLeN : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
  have h1 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (n * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hISuccLeN g.eta_pos.le))
      g.beta_pos.le
  linarith [hm.2]

theorem truncatedDifference_of_mem (t : TowerConstants2 g L) {n i₀ d : ℕ} {μ : ℝ} (hmem : μ ∈ g.windowBand i₀)
    (hi : i₀ < n) : t.truncatedDifferenceProfile n d μ = if d < t.tensorPowBinomTerm i₀ then 1 else 0 := by
  unfold TowerConstants2.truncatedDifferenceProfile
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.mpr hi)]
  · split_ifs
    · exact Set.indicator_of_mem hmem _
    · rfl
  · intro j _ hj
    split_ifs
    · exact Set.indicator_of_notMem (fun h' => hj (window_index_unique2 h' hmem)) _
    · rfl

theorem truncatedDifference_of_not_mem (t : TowerConstants2 g L) {n d : ℕ} {μ : ℝ} (h' : ∀ i < n, μ ∉ g.windowBand i) :
    t.truncatedDifferenceProfile n d μ = 0 := by
  unfold TowerConstants2.truncatedDifferenceProfile
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs
  · exact Set.indicator_of_notMem (h' i (Finset.mem_range.mp hi)) _
  · rfl

theorem top_index_le_add (hR : RegimeParams κ ω g L m h k Y ℓ S G wd)
    (hT : TilingParams g L m (2 ^ h) k wd r iA tA) {α : ℕ} (hα : α < 2 ^ h) {i : ℕ} (hi : L ≤ i) :
    tA α ≤ i + L := by
  by_contra hc
  push Not at hc
  have hr := hT.hRadiusMem α hα
  have hVarPos := hT.hWdPos2
  have hβ := g.beta_pos
  have h1 : Real.exp (L * g.η) ≤ Real.exp (i * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) g.eta_pos.le)
  have h2 : Real.exp ((i + L : ℕ) * g.η) ≤ Real.exp (tA α * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hc.le) g.eta_pos.le)
  rw [show ((i + L : ℕ) : ℝ) * g.η = i * g.η + L * g.η by push_cast; ring, Real.exp_add] at h2
  have hGridSpec := hR.hMSqWdLe
  unfold ExtendedGridPoint.levelScale2 ExtendedGridPoint.scaledLevel2 ExtendedGridPoint.levelScale2 at hGridSpec
  have htop := hT.top_eq α hα
  have hA1 : g.β * (Real.exp (L * g.η) * Real.exp (L * g.η)) ≤
      g.β * (Real.exp (i * g.η) * Real.exp (L * g.η)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hβ.le
  have hA2 := mul_le_mul_of_nonneg_left h2 hβ.le
  have hpos : 0 < (m : ℝ) ^ 2 * wd := by
    have : (0 : ℝ) < m := by have := hT.m_ge; exact_mod_cast (by omega : 0 < m)
    positivity
  have hRMulSqWidthLeDouble : r α * ((m : ℝ) ^ 2 * wd) ≤ 2 * ((m : ℝ) ^ 2 * wd) := mul_le_mul_of_nonneg_right hr.2 hpos.le
  nlinarith

theorem profile_zero_beyond_top (hT : TilingParams g L m (2 ^ h) k wd r iA tA) {α : ℕ}
    (hα : α < 2 ^ h) {μ : ℝ} (hμ : g.β * Real.exp (iA α * g.η) < μ) (d : ℕ) :
    weightedThresholdSum m k wd (r α) μ d = 0 := by
  have hr := hT.hRadiusMem α hα
  have hVarPos := hT.hWdPos2
  have hr0 : 0 < r α := by linarith [hr.1]
  have hW : (rectangleScale (blockParam m) : ℝ) ≤ m := by exact_mod_cast sideLength_blockParam_le hT.m_ge
  have hThirdLeMuDivRWidth : (rectangleScale (blockParam m) : ℝ) / 3 ≤ μ / (r α * wd) := by
    rw [le_div_iff₀ (mul_pos hr0 hVarPos)]
    have e1 : r α * wd ≤ 2 * wd := mul_le_mul_of_nonneg_right hr.2 hVarPos.le
    have e2 := hT.low_le α hα
    calc (rectangleScale (blockParam m) : ℝ) / 3 * (r α * wd) ≤ (m : ℝ) / 3 * (2 * wd) :=
          mul_le_mul (by linarith) e1 (by positivity) (by positivity)
      _ = 2 * (m * wd) / 3 := by ring
      _ ≤ μ := by linarith
  apply le_antisymm _ (weightedThreshold_nonneg _ _ _ _ _ _)
  exact (weightedThreshold_le_sum m k hVarPos hr0 μ d).trans (weightedIterateProfile_zero_of_mu_ge hThirdLeMuDivRWidth d).le

theorem tower_level_eq_flat (hT : TilingParams g L m (2 ^ h) k wd r iA tA) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (hi : i < L) (htop : tA α ≤ i + L) :
    (tilingTower hT α a hα).tensorPowBinomTerm i = initialLevel m (2 ^ h) k a := by
  show truncatedGridLevel g L m (2 ^ h) k wd (r α) (tA α) a i - truncatedGridLevel g L m (2 ^ h) k wd (r α) (tA α) a (i + L) = _
  unfold truncatedGridLevel
  rw [if_pos hi, if_neg (show ¬ (i + L < L) by omega), if_neg (show ¬ (i + L < tA α) by omega), Nat.sub_zero]

theorem tower_level_eq_imported (hT : TilingParams g L m (2 ^ h) k wd r iA tA) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (hLLeI2 : L ≤ i) (hi : i < tA α) (htop : tA α ≤ i + L) :
    (tilingTower hT α a hα).tensorPowBinomTerm i =
      importedProjectiveLevelBound (blockParam m) (heightGridLevel (blockParam m) (2 ^ h) (a + 1)) (g.β * Real.exp (i * g.η) / (r α * wd)) := by
  show truncatedGridLevel g L m (2 ^ h) k wd (r α) (tA α) a i - truncatedGridLevel g L m (2 ^ h) k wd (r α) (tA α) a (i + L) = _
  unfold truncatedGridLevel
  rw [if_neg (show ¬ (i < L) by omega), if_pos hi, if_neg (show ¬ (i + L < L) by omega),
    if_neg (show ¬ (i + L < tA α) by omega), Nat.sub_zero]

end

end ZeroEstimates.TilingTowerConstruction
