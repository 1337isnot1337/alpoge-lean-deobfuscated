/- Reading edition
Shows the left leaf ramp lies in the unit interval and relates strict inequalities against
level sums to strict bounds on the counting function of indices exceeding a threshold.
-/

module
public import Mathlib
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.ZeroEstimates.C.ClampedRampPartition
public import P.ZeroEstimates.P.ProjectiveLevelCountAndDepth

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory

noncomputable section
namespace ZeroEstimates.LevelCounting

open ZeroEstimates.RectangleRepresentation

theorem window_index_unique2 {g : ZeroEstimates.ExtendedGridPoint} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.windowBand i) (hj : μ ∈ g.windowBand j) :
    i = j := by
  have key : ∀ p q : ℕ, p < q → μ ∈ g.windowBand p → μ ∈ g.windowBand q → False := by
    intro p q hpq hp hq
    unfold ExtendedGridPoint.windowBand at hp hq
    have hpq' : ((p : ℝ) + 1) ≤ q := by exact_mod_cast hpq
    have he : Real.exp (((p : ℝ) + 1) * g.η) ≤ Real.exp (q * g.η) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpq' g.eta_pos.le)
    have := mul_le_mul_of_nonneg_left he g.beta_pos.le
    linarith [hp.2, hq.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hi hj).elim
  · exact h
  · exact (key j i h hj hi).elim

theorem leftLeaf_mem_unit (A a : ℕ) (x : ℝ) : 0 ≤ ZeroEstimates.clippedAffineRamp A a x ∧ ZeroEstimates.clippedAffineRamp A a x ≤ 1 := by
  unfold ZeroEstimates.clippedAffineRamp
  exact ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem lt_count_of_lt {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (h : c < weightedIterateProfile B y d) : d < importedProjectiveLevelBound B c y := by
  have hDLtBound : d < rectangleScale B := by
    by_contra hd
    rw [not_lt] at hd
    have hEighthAddTwoLeD : (rectangleScale B : ℝ) / 8 + 2 ≤ d := by
      have h12 : (12 : ℝ) ≤ rectangleScale B := by
        unfold rectangleScale
        push_cast
        have : (2 : ℝ) ≤ B := by exact_mod_cast hB
        linarith
      have : (rectangleScale B : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [weightedIterateProfile_zero_of_index_ge hy hEighthAddTwoLeD] at h
    linarith
  have hsub : Finset.range (d + 1) ⊆ (Finset.range (rectangleScale B)).filter fun i => c < weightedIterateProfile B y i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h.trans_le (weightedIterateProfile_antitone B y (by omega))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  unfold importedProjectiveLevelBound aboveThresholdCount
  exact lt_of_lt_of_le (Nat.lt_succ_self d) (hcard.trans (le_max_right _ _))

theorem lt_of_lt_count {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) (h : d < importedProjectiveLevelBound B c y) :
    c < weightedIterateProfile B y d := by
  by_contra hW
  rw [not_lt] at hW
  have hsub : ((Finset.range (rectangleScale B)).filter fun i => c < weightedIterateProfile B y i) ⊆ Finset.range d := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    by_contra auxiliaryBlockCompatibility
    rw [not_lt] at auxiliaryBlockCompatibility
    have := weightedIterateProfile_antitone B y auxiliaryBlockCompatibility
    linarith [hi.2]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  unfold importedProjectiveLevelBound aboveThresholdCount at h
  rcases le_total 1 (((Finset.range (rectangleScale B)).filter fun i => c < weightedIterateProfile B y i).card) with h1 | h1
  · rw [max_eq_right h1] at h
    omega
  · rw [max_eq_left h1] at h
    omega

end ZeroEstimates.LevelCounting
