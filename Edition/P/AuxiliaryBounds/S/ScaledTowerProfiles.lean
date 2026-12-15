/- Reading edition
Defines height weights and scaled tower profiles summing weighted cell indicators, proves
cell uniqueness and indicator sum evaluations, and shows the profiles are decreasing, band
constant, bounded by one, and scale linearly.
-/

module

public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.AuxiliaryBounds.C.CrossEnergyAndGramComparisons
public import P.AuxiliaryBounds.B.BandApproximantHypotheses

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MeasureTheory

def truncatedCellScale (g : ExtendedGridPoint) (S : RectangleRepresentation g) (hi s : ℝ) (P : ℕ) (i : ℕ) : ℝ :=
  if S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / P ≤ g.β * Real.exp (i * g.η) then
    min (g.β * Real.exp (i * g.η)) (s / S.f i)
  else 0

def scaledTowerProfile (g : ExtendedGridPoint) (S : RectangleRepresentation g) (hi s : ℝ) (P : ℕ) (betaScale2 : ℝ) (k : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i ∈ Finset.range g.K,
    ((((S.f i - (m + k) : ℕ) : ℝ) * truncatedCellScale g S hi s P i / betaScale2).toNNReal) * (g.windowBand i).indicator 1 μ

private theorem mem_cells_unique {g : ExtendedGridPoint} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.windowBand i) (hj : μ ∈ g.windowBand j) :
    i = j := by
  have key : ∀ a b : ℕ, μ ∈ g.windowBand a → μ ∈ g.windowBand b → a < b → False := by
    intro a b ha hb hab
    have h1 : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.eta_pos.le
    have h2 : g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.beta_pos.le
    simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j hi hj h).elim
  · exact h
  · exact (key j i hj hi h).elim

private theorem sum_indicator_eq {R : Type*} [Semiring R] {g : ExtendedGridPoint} (c : ℕ → R) {j : ℕ} (hj : j < g.K)
    {μ : ℝ} (hμ : μ ∈ g.windowBand j) :
    ∑ i ∈ Finset.range g.K, c i * (g.windowBand i).indicator 1 μ = c j := by
  rw [Finset.sum_eq_single j]
  · simp [hμ]
  · intro i _ hij
    have : μ ∉ g.windowBand i := fun h => hij (mem_cells_unique h hμ)
    simp [this]
  · intro h
    exact absurd (Finset.mem_range.mpr hj) h

private theorem sum_indicator_eq_zero {R : Type*} [Semiring R] {g : ExtendedGridPoint} (c : ℕ → R) {μ : ℝ}
    (h : ∀ i < g.K, μ ∉ g.windowBand i) :
    ∑ i ∈ Finset.range g.K, c i * (g.windowBand i).indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

private theorem heightWeight_nonneg (g : ExtendedGridPoint) (S : RectangleRepresentation g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    0 ≤ truncatedCellScale g S hi s P i := by
  unfold truncatedCellScale
  split_ifs
  · exact le_min (mul_pos g.beta_pos (Real.exp_pos _)).le (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

private theorem mul_heightWeight_le (g : ExtendedGridPoint) (S : RectangleRepresentation g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    (S.f i : ℝ) * truncatedCellScale g S hi s P i ≤ s := by
  unfold truncatedCellScale
  split_ifs with h
  · have hf : (0 : ℝ) < S.f i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2.1)
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hf.le).trans (le_of_eq (by field_simp))
  · simpa using hs

theorem scaledTowerProfile_props (n : ℕ) (g : ExtendedGridPoint) (P : Nat.Primes) (S : RectangleRepresentation g) (hi : ℝ) (hf : ∀ i, S.f i ≤ n)
    {s betaScale2 : ℝ} (hs : 0 ≤ s) (hScaleLower14 : s ≤ betaScale2) (k : ℕ) :
    IsDecreasingProfile n (scaledTowerProfile g S hi s P betaScale2 k) ∧ g.IsBandConstant (scaledTowerProfile g S hi s P betaScale2 k) ∧
      ∀ m μ, scaledTowerProfile g S hi s P betaScale2 k m μ ≤ 1 := by
  have hScaleNonneg : 0 ≤ betaScale2 := hs.trans hScaleLower14
  have hle : ∀ m μ, scaledTowerProfile g S hi s P betaScale2 k m μ ≤ 1 := by
    intro m μ
    have hRatioLeOne : ∀ i, ((((S.f i - (m + k) : ℕ) : ℝ) * truncatedCellScale g S hi s P i / betaScale2).toNNReal) ≤ 1 := by
      intro i
      rw [Real.toNNReal_le_one]
      refine div_le_one_of_le₀ ?_ hScaleNonneg
      have h1 : ((S.f i - (m + k) : ℕ) : ℝ) ≤ S.f i := by exact_mod_cast Nat.sub_le _ _
      calc ((S.f i - (m + k) : ℕ) : ℝ) * truncatedCellScale g S hi s P i
          ≤ S.f i * truncatedCellScale g S hi s P i :=
            mul_le_mul_of_nonneg_right h1 (heightWeight_nonneg g S hi hs P i)
        _ ≤ s := mul_heightWeight_le g S hi hs P i
        _ ≤ betaScale2 := hScaleLower14
    unfold scaledTowerProfile
    by_cases h : ∃ j < g.K, μ ∈ g.windowBand j
    · obtain ⟨j, hj, hμ⟩ := h
      rw [sum_indicator_eq (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * truncatedCellScale g S hi s P i / betaScale2).toNNReal))
        hj hμ]
      exact hRatioLeOne j
    · push Not at h
      rw [sum_indicator_eq_zero _ h]
      exact zero_le_one
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => ?_, fun m hm => ?_⟩, ⟨fun m i hi2 μ hμ μ' hμ' => ?_, fun m μ h => ?_⟩, hle⟩
  · unfold scaledTowerProfile
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (measurable_const.indicator (by simp only [ExtendedGridPoint.windowBand]; exact measurableSet_Ioc))
  · unfold scaledTowerProfile
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right ?_ hScaleNonneg))
      (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (heightWeight_nonneg g S hi hs P i)
    exact_mod_cast Nat.sub_le_sub_left (by omega) _
  · funext μ
    unfold scaledTowerProfile
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hf i
    rw [Nat.sub_eq_zero_of_le (by omega : S.f i ≤ m + k)]
    simp
  · unfold scaledTowerProfile
    rw [sum_indicator_eq (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * truncatedCellScale g S hi s P i / betaScale2).toNNReal))
        hi2 hμ,
      sum_indicator_eq (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * truncatedCellScale g S hi s P i / betaScale2).toNNReal))
        hi2 hμ']
  · unfold scaledTowerProfile
    exact sum_indicator_eq_zero _ h

theorem smul_scaledTowerProfile (g : ExtendedGridPoint) (S : RectangleRepresentation g) (hi : ℝ) (P : ℕ) {s betaScale2 : ℝ} (hs : 0 ≤ s)
    (hScaleLower14 : 0 < betaScale2) (k m : ℕ) (μ : ℝ) :
    (s / betaScale2).toNNReal * scaledTowerProfile g S hi s P s k m μ = scaledTowerProfile g S hi s P betaScale2 k m μ := by
  unfold scaledTowerProfile
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  congr 1
  rcases hs.eq_or_lt with rfl | hs'
  · have h0 : truncatedCellScale g S hi 0 P i = 0 := by
      unfold truncatedCellScale
      split_ifs
      · simp [min_eq_right (mul_pos g.beta_pos (Real.exp_pos _)).le]
      · rfl
    simp [h0]
  · rw [← Real.toNNReal_mul (div_nonneg hs hScaleLower14.le)]
    congr 1
    field_simp

end ZeroEstimates
