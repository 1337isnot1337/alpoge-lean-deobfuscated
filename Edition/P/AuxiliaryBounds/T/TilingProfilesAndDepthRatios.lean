/- Reading edition
Builds step profiles and depth ratios from tiling parameters, proves their monotonicity,
measurability and two sided bounds, and realizes each profile as a tower whose weights
dominate the ratio.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridLevelScales
public import P.ZeroEstimates.Q.QuarticKernelGridApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open ZeroEstimates.RectangleRepresentation

def blockParam (m : ℕ) : ℕ := m / 4 - 1

def initialLevel (m A k a : ℕ) : ℕ := importedProjectiveLevelBound (blockParam m) (heightGridLevel (blockParam m) A a) (1 / (2 * k))

def truncatedGridLevel (g : ExtendedGridPoint) (L m A k : ℕ) (wd r : ℝ) (tA a i : ℕ) : ℕ :=
  if i < L then initialLevel m A k a
  else if i < tA then
    importedProjectiveLevelBound (blockParam m) (heightGridLevel (blockParam m) A (a + 1)) (g.β * Real.exp (i * g.η) / (r * wd))
  else 0

def depthRatio (m A : ℕ) (wd r : ℝ) (a : ℕ) (μ : ℝ) : ℝ :=
  depth (rectangleScale (blockParam m)) (heightGridLevel (blockParam m) A (a + 1)) (μ / (r * wd)) / (μ / (r * wd))

structure TilingParams (g : ExtendedGridPoint) (L m A k : ℕ) (wd : ℝ) (r : ℕ → ℝ) (iA tA : ℕ → ℕ) : Prop where
  m_ge : 12 ≤ m
  hOneLeA4 : 1 ≤ A
  hMLeA : m ≤ A
  hLBound10 : 1 ≤ L
  hMEtaLeOne : (m : ℝ) * g.η ≤ 1
  k_pos : 1 ≤ k
  hWdPos2 : 0 < wd
  hRadiusMem : ∀ α < A, r α ∈ Set.Icc (3 / 4 : ℝ) 2
  tiles : ∀ α < A, L ≤ iA α ∧ iA α ≤ tA α ∧ tA α ≤ g.K
  hRatioLower : ∀ α < A, 1 / (2 * (k : ℝ)) ≤ g.scaledLevel2 L / (r α * wd)
  top_eq : ∀ α < A, r α * ((m : ℝ) ^ 2 * wd) = g.β * Real.exp (tA α * g.η)
  low_le : ∀ α < A, 2 * (m * wd) / 3 ≤ g.β * Real.exp (iA α * g.η)

private lemma two_le_blockParam3 {m : ℕ} (hm : 12 ≤ m) : 2 ≤ blockParam m := by
  unfold blockParam; omega

private lemma width_le_m {m : ℕ} (hm : 12 ≤ m) : (rectangleScale (blockParam m) : ℝ) ≤ m := by
  have : rectangleScale (blockParam m) ≤ m := by unfold rectangleScale blockParam; omega
  exact_mod_cast this

private lemma one_le_width (B₁ : ℕ) : (1 : ℝ) ≤ rectangleScale B₁ := by
  have : 1 ≤ rectangleScale B₁ := by unfold rectangleScale; omega
  exact_mod_cast this

private lemma logWidth_nonneg (B₁ : ℕ) : 0 ≤ profileHeightBound B₁ := by
  unfold profileHeightBound
  exact mul_nonneg (by norm_num) (Real.log_nonneg (one_le_width B₁))

private lemma threshold_nonneg2 (B₁ A a : ℕ) : 0 ≤ heightGridLevel B₁ A a := by
  unfold heightGridLevel
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (logWidth_nonneg B₁)) (Nat.cast_nonneg _)

private lemma threshold_mono3 (B₁ A : ℕ) {a b : ℕ} (hab : a ≤ b) :
    heightGridLevel B₁ A a ≤ heightGridLevel B₁ A b := by
  unfold heightGridLevel
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (logWidth_nonneg B₁)

private lemma levelBound_anti_in_const (B₁ : ℕ) {c c' : ℝ} (hc : c ≤ c') (μ : ℝ) :
    importedProjectiveLevelBound B₁ c' μ ≤ importedProjectiveLevelBound B₁ c μ := by
  unfold importedProjectiveLevelBound aboveThresholdCount
  apply max_le_max (le_refl 1)
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_le_of_lt hc hi.2⟩

private lemma scale_mono (g : ExtendedGridPoint) {s t : ℝ} (hst : s ≤ t) :
    g.β * Real.exp (s * g.η) ≤ g.β * Real.exp (t * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst g.eta_pos.le)) g.beta_pos.le

private lemma scale_eq (g : ExtendedGridPoint) (L : ℕ) : g.scaledLevel2 L = g.β * Real.exp (L * g.η) := rfl

private lemma levelBound_le_initialLevel (m A k a : ℕ) {y : ℝ} (hy : 1 / (2 * (k : ℝ)) ≤ y) :
    importedProjectiveLevelBound (blockParam m) (heightGridLevel (blockParam m) A (a + 1)) y ≤ initialLevel m A k a := by
  unfold initialLevel
  exact (levelBound_anti_in_const _ (threshold_mono3 _ _ (Nat.le_succ a)) y).trans
    (level_bound_antitone _ _ hy)

theorem ScaleParameters2.steps_antitone {g : ExtendedGridPoint} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ}
    (h : TilingParams g L m A k wd r iA tA) {α : ℕ} (hα : α < A) (a : ℕ) :
    Antitone (truncatedGridLevel g L m A k wd (r α) (tA α) a) := by
  have hr : 0 < r α * wd := mul_pos (by linarith [(h.hRadiusMem α hα).1]) h.hWdPos2
  intro i j hij
  simp only [truncatedGridLevel]
  by_cases hj : j < L
  · simp only [hj, lt_of_le_of_lt hij hj, ↓reduceIte, le_refl]
  · by_cases hjLt5 : j < tA α
    · simp only [hj, hjLt5, ↓reduceIte]
      by_cases hi : i < L
      · simp only [hi, ↓reduceIte]
        apply levelBound_le_initialLevel
        refine (h.hRatioLower α hα).trans (div_le_div_of_nonneg_right ?_ hr.le)
        rw [scale_eq]
        exact scale_mono g (by exact_mod_cast (not_lt.mp hj))
      · simp only [hi, lt_of_le_of_lt hij hjLt5, ↓reduceIte]
        exact level_bound_antitone _ _
          (div_le_div_of_nonneg_right (scale_mono g (by exact_mod_cast hij)) hr.le)
    · simp only [hj, hjLt5, ↓reduceIte]
      exact Nat.zero_le _

private lemma levelBound_depth_bounds {m : ℕ} (hm : 12 ≤ m) (A a : ℕ) {y : ℝ} (hy : 0 < y) :
    depth (rectangleScale (blockParam m) : ℝ) (heightGridLevel (blockParam m) A (a + 1)) y / y ≤
        importedProjectiveLevelBound (blockParam m) (heightGridLevel (blockParam m) A (a + 1)) y ∧
      (importedProjectiveLevelBound (blockParam m) (heightGridLevel (blockParam m) A (a + 1)) y : ℝ) ≤
        depth (rectangleScale (blockParam m) : ℝ) (heightGridLevel (blockParam m) A (a + 1)) y / y + 6 := by
  have hB := two_le_blockParam3 hm
  have h1 := depth_le_mul_level_bound hB (threshold_nonneg2 (blockParam m) A (a + 1)) hy
  have h2 := mul_level_bound_le_depth_add_six_mul hB (threshold_nonneg2 (blockParam m) A (a + 1)) hy
  constructor
  · rw [div_le_iff₀ hy]
    linarith
  · rw [show depth (rectangleScale (blockParam m) : ℝ) (heightGridLevel (blockParam m) A (a + 1)) y / y + 6 =
        (depth (rectangleScale (blockParam m) : ℝ) (heightGridLevel (blockParam m) A (a + 1)) y + 6 * y) / y by
        rw [add_div, mul_div_assoc, div_self hy.ne', mul_one], le_div_iff₀ hy]
    linarith

def tilingTower {g : ExtendedGridPoint} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ}
    (h : TilingParams g L m A k wd r iA tA) (α a : ℕ) (hα : α < A) : TowerConstants2 g L where
  hConstants2 := truncatedGridLevel g L m A k wd (r α) (tA α) a
  anti := ScaleParameters2.steps_antitone h hα a
  flat := by
    intro i hi
    have := h.hLBound10
    unfold truncatedGridLevel
    split_ifs <;> first | rfl | omega
  zero := by
    intro i hi
    have := h.tiles α hα
    unfold truncatedGridLevel
    split_ifs <;> first | rfl | omega

variable {g : ExtendedGridPoint} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ} (h : TilingParams g L m A k wd r iA tA)
include h

private lemma scale_pos_and_ratio_lower_bound {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : g.scaledLevel2 L ≤ μ) :
    0 < r α * wd ∧ 0 < μ ∧ 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
  have hr0 : 0 < r α := by linarith [(h.hRadiusMem α hα).1]
  have hrw := mul_pos hr0 h.hWdPos2
  have hj : 0 < g.scaledLevel2 L := by
    rw [scale_eq]
    exact mul_pos g.beta_pos (Real.exp_pos _)
  exact ⟨hrw, hj.trans_le hμ, (h.hRatioLower α hα).trans (div_le_div_of_nonneg_right hμ hrw.le)⟩

theorem tower_apply_zero {α : ℕ} (hα : α < A) (a : ℕ) : (tilingTower h α a hα).n = initialLevel m A k a := by
  have := h.hLBound10
  show truncatedGridLevel g L m A k wd (r α) (tA α) a 0 = _
  unfold truncatedGridLevel
  split_ifs <;> first | rfl | omega

theorem steps_eq_one_on_middle {α : ℕ} (hα : α < A) (a : ℕ) {i : ℕ} (hi : iA α ≤ i) (hi' : i < tA α) :
    truncatedGridLevel g L m A k wd (r α) (tA α) a i = 1 := by
  obtain ⟨hTileFirst, -, -⟩ := h.tiles α hα
  have hRadiusBound8 := (h.hRadiusMem α hα).2
  have hr0 : 0 < r α := by linarith [(h.hRadiusMem α hα).1]
  have hVarPos := h.hWdPos2
  have hmw := width_le_m h.m_ge
  have affine_height_le_projection_add_const := (h.low_le α hα).trans (scale_mono g (by exact_mod_cast hi : (iA α : ℝ) ≤ i))
  have hNotILtL : ¬ i < L := by omega
  unfold truncatedGridLevel
  simp only [hNotILtL, hi', ↓reduceIte]
  apply level_bound_eq_one_of_large_mu (threshold_nonneg2 _ _ _)
  rw [le_div_iff₀ (mul_pos hr0 hVarPos)]
  nlinarith [mul_nonneg (sub_nonneg.2 hmw) (mul_nonneg hr0.le hVarPos.le),
    mul_nonneg (sub_nonneg.2 hRadiusBound8) (mul_nonneg hVarPos.le (Nat.cast_nonneg (α := ℝ) m))]

theorem initialLevel_le_two_mul_m (a : ℕ) (ha : a < A) : initialLevel m A k a ≤ 2 * m := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := h.k_pos; omega)
  have hμ : (0 : ℝ) < 1 / (2 * (k : ℝ)) := div_pos one_pos (by linarith)
  have hle := projective_bound_le_discr_factor (B₁ := blockParam m) (threshold_nonneg2 (blockParam m) A a) hμ
  have hmw := width_le_m h.m_ge
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast h.m_ge
  have : (initialLevel m A k a : ℝ) ≤ 2 * m := by
    unfold initialLevel
    linarith
  exact_mod_cast this

theorem measurable_depthRatio (α a : ℕ) : Measurable (depthRatio m A wd (r α) a) := by
  have hmono : Monotone (depth (rectangleScale (blockParam m) : ℝ) (heightGridLevel (blockParam m) A (a + 1))) :=
    depth_monotone_mu (by linarith [one_le_width (blockParam m)]) (threshold_nonneg2 _ _ _)
  have hMeasurableDivWidth : Measurable fun μ : ℝ => μ / (r α * wd) := measurable_id.div_const _
  exact (hmono.measurable.comp hMeasurableDivWidth).div hMeasurableDivWidth

theorem depthRatio_bounds {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.scaledLevel2 L ≤ μ) :
    0 ≤ depthRatio m A wd (r α) a μ ∧ depthRatio m A wd (r α) a μ ≤ min (m : ℝ) (m * wd / μ) := by
  obtain ⟨hrw, hμ0, -⟩ := scale_pos_and_ratio_lower_bound h hα hμ
  have hRadiusBound8 := (h.hRadiusMem α hα).2
  have hVarPos := h.hWdPos2
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hmw := width_le_m h.m_ge
  have hDepthParam := one_le_width (blockParam m)
  have hDepthNonneg : 0 ≤ depth (rectangleScale (blockParam m) : ℝ) (heightGridLevel (blockParam m) A (a + 1))
      (μ / (r α * wd)) := ENNReal.toReal_nonneg
  have hDepthEstimate := depth_le_mul_min_div (m := (rectangleScale (blockParam m) : ℝ)) (c := heightGridLevel (blockParam m) A (a + 1))
    (by linarith) hy
  have hBelowFind := mul_le_mul_of_nonneg_left (min_le_left (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ rectangleScale (blockParam m))
  have hMulMinLeMulOne := mul_le_mul_of_nonneg_left (min_le_right (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ rectangleScale (blockParam m))
  unfold depthRatio
  generalize depth (rectangleScale (blockParam m) : ℝ) (heightGridLevel (blockParam m) A (a + 1))
    (μ / (r α * wd)) = D at hDepthNonneg hDepthEstimate ⊢
  have hDLeMEighth : D ≤ m / 8 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨div_nonneg hDepthNonneg hy.le, le_min ?_ ?_⟩
  · rw [div_le_iff₀ hy]
    nlinarith [mul_le_mul_of_nonneg_right hmw hy.le, mul_nonneg hm0 hy.le]
  · rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hμ0.le
    nlinarith [mul_le_mul hDLeMEighth (mul_le_mul_of_nonneg_right hRadiusBound8 hVarPos.le) hrw.le
      (by positivity : (0 : ℝ) ≤ m / 8), mul_nonneg hm0 hVarPos.le]

theorem depthRatio_mono_up_to_ten {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.scaledLevel2 L ≤ μ)
    (hμμ' : μ ≤ μ') : depthRatio m A wd (r α) a μ' ≤ depthRatio m A wd (r α) a μ + 10 := by
  obtain ⟨hrw, hμ0, -⟩ := scale_pos_and_ratio_lower_bound h hα hμ
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hy' : 0 < μ' / (r α * wd) := div_pos (hμ0.trans_le hμμ') hrw
  have h1 := (levelBound_depth_bounds h.m_ge A a hy').1
  have h2 := (levelBound_depth_bounds h.m_ge A a hy).2
  have h3 : (importedProjectiveLevelBound (blockParam m) (heightGridLevel (blockParam m) A (a + 1)) (μ' / (r α * wd)) : ℝ) ≤
      importedProjectiveLevelBound (blockParam m) (heightGridLevel (blockParam m) A (a + 1)) (μ / (r α * wd)) := by
    exact_mod_cast level_bound_antitone _ _ (div_le_div_of_nonneg_right hμμ' hrw.le)
  unfold depthRatio
  linarith

theorem mul_depthRatio_mono {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.scaledLevel2 L ≤ μ)
    (hμμ' : μ ≤ μ') : μ * depthRatio m A wd (r α) a μ ≤ μ' * depthRatio m A wd (r α) a μ' := by
  obtain ⟨hrw, hμ0, -⟩ := scale_pos_and_ratio_lower_bound h hα hμ
  have key : ∀ ν : ℝ, 0 < ν → ν * depthRatio m A wd (r α) a ν =
      r α * wd * depth (rectangleScale (blockParam m) : ℝ) (heightGridLevel (blockParam m) A (a + 1)) (ν / (r α * wd)) := by
    intro ν hν
    have := hν.ne'
    have := hrw.ne'
    unfold depthRatio
    field_simp
  rw [key μ hμ0, key μ' (hμ0.trans_le hμμ')]
  exact mul_le_mul_of_nonneg_left (depth_monotone_mu (by linarith [one_le_width (blockParam m)])
    (threshold_nonneg2 _ _ _) (div_le_div_of_nonneg_right hμμ' hrw.le)) hrw.le

theorem depthRatio_le_tower_weight {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.scaledLevel2 L ≤ μ)
    (hμ' : μ ≤ r α * ((m : ℝ) ^ 2 * wd)) :
    depthRatio m A wd (r α) a μ ≤ (tilingTower h α a hα).depthProfile μ := by
  classical
  obtain ⟨hrw, hμ0, hMuBound⟩ := scale_pos_and_ratio_lower_bound h hα hμ
  obtain ⟨-, hTileSecond, hTK⟩ := h.tiles α hα
  have hL := h.hLBound10
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hF := (levelBound_depth_bounds h.m_ge A a hy).1
  have htop : μ ≤ g.β * Real.exp (tA α * g.η) := hμ'.trans_eq (h.top_eq α hα)
  have hBetaLtMu : g.β < μ := by
    have hLMulEtaPos : 0 < (L : ℝ) * g.η := mul_pos (by exact_mod_cast hL) g.eta_pos
    rw [scale_eq] at hμ
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((L : ℝ) * g.η)) g.beta_pos.le,
      mul_pos g.beta_pos hLMulEtaPos]
  have hex : ∃ n : ℕ, μ ≤ g.β * Real.exp (n * g.η) := ⟨tA α, htop⟩
  have hspec := Nat.find_spec hex
  have hFindLeTop := Nat.find_min' hex htop
  have hBelowFind : ∀ j < Nat.find hex, ¬ μ ≤ g.β * Real.exp (j * g.η) := fun j hj => Nat.find_min hex hj
  generalize Nat.find hex = n₀ at hspec hFindLeTop hBelowFind
  have hn1 : n₀ ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] at hspec
    linarith
  obtain ⟨i₀, rfl⟩ : ∃ i₀, n₀ = i₀ + 1 := ⟨n₀ - 1, by omega⟩
  have affine_height_le_projection_add_const : g.β * Real.exp (i₀ * g.η) < μ := not_le.mp (hBelowFind i₀ (by omega))
  have hMuLeNextExp : μ ≤ g.β * Real.exp ((i₀ + 1 : ℝ) * g.η) := by exact_mod_cast hspec
  have hIZeroLtK : i₀ < g.K := by omega
  have hft : (tilingTower h α a hα).depthProfile μ = (truncatedGridLevel g L m A k wd (r α) (tA α) a i₀ : ℝ) := by
    simp only [TowerConstants2.depthProfile, tilingTower, not_le.mpr hBetaLtMu, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · have hmem : μ ∈ g.windowBand i₀ := by
        simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc]
        exact ⟨affine_height_le_projection_add_const, hMuLeNextExp⟩
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    · intro j _ hj
      have hnot : μ ∉ g.windowBand j := by
        intro hm
        simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hm
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have := scale_mono g (by exact_mod_cast (show j + 1 ≤ i₀ by omega) : (j : ℝ) + 1 ≤ i₀)
          linarith [hm.2]
        · have := scale_mono g (by exact_mod_cast (show i₀ + 1 ≤ j by omega) : (i₀ : ℝ) + 1 ≤ j)
          linarith [hm.1]
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr hIZeroLtK) hn
  rw [hft]
  unfold depthRatio
  refine hF.trans ?_
  have hle : importedProjectiveLevelBound (blockParam m) (heightGridLevel (blockParam m) A (a + 1)) (μ / (r α * wd)) ≤
      truncatedGridLevel g L m A k wd (r α) (tA α) a i₀ := by
    have hIZeroLtTau : i₀ < tA α := by omega
    unfold truncatedGridLevel
    by_cases hi : i₀ < L
    · simp only [hi, ↓reduceIte]
      exact levelBound_le_initialLevel m A k a hMuBound
    · simp only [hi, hIZeroLtTau, ↓reduceIte]
      exact level_bound_antitone _ _ (div_le_div_of_nonneg_right affine_height_le_projection_add_const.le hrw.le)
  exact_mod_cast hle

end ZeroEstimates
