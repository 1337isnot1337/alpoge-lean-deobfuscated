/- Reading edition
Builds rectangle step representations for index intervals and truncated towers, then
proves cell disjointness, indicator sum evaluations, boundedness by one, adaptedness, and
that an interval band plus a truncated tower recovers the full tower.
-/

module
public import P.AuxiliaryBounds.B.BandApproximantHypotheses

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory

def ExtendedGridPoint.intervalRect (g : ExtendedGridPoint) (i₀ i₁ : ℕ) : RectangleRepresentation g where
  φ := fun _ => 1
  f := fun i => if i₀ ≤ i ∧ i < i₁ then 1 else 0
  mono_le := fun _ => le_rfl
  φ_one := fun _ _ => rfl

def TowerConstants2.towerRect {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L) (iA : ℕ) : RectangleRepresentation g where
  φ := fun _ => 1
  f := fun i => if i < iA then t.tensorPowBinomTerm i else 0
  mono_le := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem ExtendedGridPoint.cells_disjoint (g : ExtendedGridPoint) {i j : ℕ} (h : i ≠ j) : Disjoint (g.windowBand i) (g.windowBand j) := by
  wlog hij : i < j generalizing i j
  · exact (this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h))).symm
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hx hx'
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    apply mul_le_mul_of_nonneg_right _ g.eta_pos.le
    exact_mod_cast hij
  have : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.beta_pos.le
  linarith [hx.2, hx'.1]

theorem ExtendedGridPoint.sum_indicator_eq_of_mem (g : ExtendedGridPoint) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {i₀ : ℕ}
    (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.windowBand i₀) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.windowBand i).indicator 1 μ else 0) = if p i₀ then c i₀ else 0 := by
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro b _ hb
    have : μ ∉ g.windowBand b := fun h' => Set.disjoint_left.mp (g.cells_disjoint hb) h' hμ
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

theorem ExtendedGridPoint.sum_indicator_eq_zero_of_not_mem (g : ExtendedGridPoint) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {μ : ℝ}
    (hμ : ∀ i < g.K, μ ∉ g.windowBand i) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.windowBand i).indicator 1 μ else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp [Set.indicator_of_notMem (hμ i (Finset.mem_range.mp hi))]

theorem ExtendedGridPoint.intervalRect_toBoundedStep (g : ExtendedGridPoint) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (g.intervalRect i₀ i₁).toBoundedStep = g.bandIndicatorProfile i₀ i₁ := by
  funext m μ
  simp only [RectangleRepresentation.toBoundedStep, ExtendedGridPoint.bandIndicatorProfile, ExtendedGridPoint.intervalRect, one_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [if_true]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h'⟩
      by_contra hc
      rw [if_neg hc] at h'
      exact lt_irrefl 0 h'
    · rintro ⟨h₀, h₁⟩
      exact ⟨lt_of_lt_of_le h₁ h, by rw [if_pos ⟨h₀, h₁⟩]; exact Nat.one_pos⟩
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hm)]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    split_ifs <;> omega

theorem TowerConstants2.towerRect_toBoundedStep {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L) {iA : ℕ} (h : iA ≤ g.K) :
    (t.towerRect iA).toBoundedStep = t.truncatedDifferenceProfile iA := by
  funext m μ
  simp only [RectangleRepresentation.toBoundedStep, TowerConstants2.truncatedDifferenceProfile, TowerConstants2.towerRect, one_mul]
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have hz : ∑ i ∈ Finset.Ico iA g.K, (if m < (if i < iA then t.tensorPowBinomTerm i else 0) then
      (g.windowBand i).indicator (1 : ℝ → ℝ≥0) μ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (Finset.mem_Ico.mp hi).1.not_gt]
    simp
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_pos (Finset.mem_range.mp hi)]

theorem RectangleRepresentation.toBoundedStep_adapted {g : ExtendedGridPoint} (S : RectangleRepresentation g) : g.IsBandConstant S.toBoundedStep := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · exact (g.sum_indicator_eq_of_mem (fun i => m < S.f i) S.φ hi hμ).trans
      (g.sum_indicator_eq_of_mem (fun i => m < S.f i) S.φ hi hμ').symm
  · exact g.sum_indicator_eq_zero_of_not_mem (fun i => m < S.f i) S.φ hμ

theorem RectangleRepresentation.toBoundedStep_le_one {g : ExtendedGridPoint} (S : RectangleRepresentation g) (m : ℕ) (μ : ℝ) : S.toBoundedStep m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.windowBand i
  · obtain ⟨i, hi, hμ⟩ := h
    calc S.toBoundedStep m μ = (if m < S.f i then S.φ i else 0) :=
          g.sum_indicator_eq_of_mem (fun i => m < S.f i) S.φ hi hμ
      _ ≤ 1 := by
          split_ifs
          · exact S.mono_le i
          · exact zero_le_one
  · push_neg at h
    calc S.toBoundedStep m μ = 0 := g.sum_indicator_eq_zero_of_not_mem (fun i => m < S.f i) S.φ h
      _ ≤ 1 := zero_le_one

theorem RectangleRepresentation.toBoundedStep_isBounded {g : ExtendedGridPoint} (S : RectangleRepresentation g) {n : ℕ} (h : ∀ i, S.f i ≤ n) : IsDecreasingProfile n S.toBoundedStep := by
  refine ⟨fun m => ?_, ⟨1, S.toBoundedStep_le_one⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold RectangleRepresentation.toBoundedStep
    apply Finset.measurable_sum
    intro i _
    by_cases hc : m < S.f i
    · simp only [hc, if_true]
      exact (Measurable.indicator measurable_const measurableSet_Ioc).const_mul _
    · simp only [hc, if_false]
      exact measurable_const
  · unfold RectangleRepresentation.toBoundedStep
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    all_goals first | exact le_rfl | positivity | omega
  · funext μ
    unfold RectangleRepresentation.toBoundedStep
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (by have := h i; omega)]

theorem interval_add_tower_eq_full {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L) {iA tA : ℕ} (hK : g.K ≤ 2 * L)
    (hL : L ≤ iA) (hiALeTA : iA ≤ tA) (htA : tA ≤ g.K) (h1 : ∀ i, iA ≤ i → i < tA → t.hConstants2 i = 1)
    (h0 : ∀ i, tA ≤ i → t.hConstants2 i = 0) : g.bandIndicatorProfile iA tA + t.truncatedDifferenceProfile iA = t.truncatedDifferenceProfile g.K := by
  funext m μ
  simp only [Pi.add_apply, TowerConstants2.truncatedDifferenceProfile, ExtendedGridPoint.bandIndicatorProfile]
  rw [← Finset.sum_range_add_sum_Ico _ (hiALeTA.trans htA), add_comm]
  congr 1
  have hStepIndicatorEq : ∀ i ∈ Finset.Ico iA g.K, t.tensorPowBinomTerm i = if i < tA then 1 else 0 := by
    intro i hi
    obtain ⟨hi1, hiLt⟩ := Finset.mem_Ico.mp hi
    have hz : t.hConstants2 (i + L) = 0 := t.zero _ (by omega)
    simp only [TowerConstants2.tensorPowBinomTerm, hz, Nat.sub_zero]
    split_ifs with hc
    · exact h1 i hi1 hc
    · exact h0 i (not_lt.mp hc)
  have hsum : ∑ i ∈ Finset.Ico iA g.K, (if m < t.tensorPowBinomTerm i then (g.windowBand i).indicator (1 : ℝ → ℝ≥0) μ else 0) =
      ∑ i ∈ Finset.Ico iA g.K,
        (if m < (if i < tA then 1 else 0) then (g.windowBand i).indicator (1 : ℝ → ℝ≥0) μ else 0) :=
    Finset.sum_congr rfl fun i hi => by rw [hStepIndicatorEq i hi]
  rw [hsum, ← Finset.sum_Ico_consecutive _ hiALeTA htA]
  have hTailSumZero : ∑ i ∈ Finset.Ico tA g.K,
      (if m < (if i < tA then 1 else 0) then (g.windowBand i).indicator (1 : ℝ → ℝ≥0) μ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (Finset.mem_Ico.mp hi).1.not_gt, if_neg (Nat.not_lt_zero m)]
  rw [hTailSumZero, add_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_pos rfl]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (Finset.mem_Ico.mp hi).2, if_pos Nat.one_pos]
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hm)]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    split_ifs <;> omega

end ZeroEstimates
