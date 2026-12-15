/- Reading edition
Decomposes a decreasing band-constant profile as a telescoping sum of glued indicator
functions over grid cells, using uniqueness of cell indices and a telescoping identity.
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

private theorem glue_eq_ite_indicator (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) :
    glue2 j I m μ = if m < j then I.indicator 1 μ else 0 := by
  unfold glue2
  split_ifs <;> rfl

private theorem ExtendedGridPoint.exp_grid_point_mem_cell (g : ExtendedGridPoint) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.windowBand i := by
  refine ⟨?_, le_rfl⟩
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) g.beta_pos
  nlinarith [g.eta_pos]

private theorem ExtendedGridPoint.cell_index_unique (g : ExtendedGridPoint) {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.windowBand i) (h' : μ ∈ g.windowBand i') :
    i = i' := by
  have key : ∀ {k l : ℕ}, k < l → μ ∈ g.windowBand k → μ ∈ g.windowBand l → False := by
    intro k l hkSuccLeL hk hl
    have hkAddOneLeL : ((k : ℝ) + 1) ≤ l := by exact_mod_cast hkSuccLeL
    have : g.β * Real.exp ((k + 1) * g.η) ≤ g.β * Real.exp (l * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkAddOneLeL g.eta_pos.le))
        g.beta_pos.le
    exact absurd (hk.2.trans this) (not_le.mpr hl.1)
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact (key hlt h h').elim
  · exact heq
  · exact (key hgt h' h).elim

private theorem telescoping_sum_ite_eq {b : ℕ → ℝ≥0} (hb : ∀ k, b (k + 1) ≤ b k) (m k : ℕ) :
    ∑ j ∈ Finset.range k, (b j - b (j + 1)) * (if m < j + 1 then (1 : ℝ≥0) else 0) =
      b m - b (max m k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases lt_or_ge k m with h | h
    · have h1 : ¬ m < k + 1 := by omega
      simp only [h1, ↓reduceIte]
      rw [max_eq_left h.le, max_eq_left (by omega : k + 1 ≤ m)]
      simp
    · have h1 : m < k + 1 := by omega
      simp only [h1, ↓reduceIte]
      rw [max_eq_right h, max_eq_right (by omega : m ≤ k + 1), mul_one]
      exact tsub_add_tsub_cancel (antitone_nat_of_succ_le hb h) (hb k)

theorem ExtendedGridPoint.IsBandConstant.eq_sum_glue_of_grid_adapted {g : ExtendedGridPoint} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hg : g.IsBandConstant a)
    (m : ℕ) (μ : ℝ) :
    a m μ = ∑ p ∈ Finset.range g.K ×ˢ Finset.range n,
      (a p.2 (g.β * Real.exp ((p.1 + 1) * g.η)) - a (p.2 + 1) (g.β * Real.exp ((p.1 + 1) * g.η))) *
        glue2 (p.2 + 1) (g.windowBand p.1) m μ := by
  rw [Finset.sum_product]
  by_cases hex : ∃ i < g.K, μ ∈ g.windowBand i
  · obtain ⟨i₀, hi₀, hμ⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · set R := g.β * Real.exp ((i₀ + 1) * g.η)
      have hR : R ∈ g.windowBand i₀ := g.exp_grid_point_mem_cell i₀
      have hTermEq : ∀ j ∈ Finset.range n, (a j R - a (j + 1) R) * glue2 (j + 1) (g.windowBand i₀) m μ =
          (a j R - a (j + 1) R) * (if m < j + 1 then (1 : ℝ≥0) else 0) := by
        intro j _
        rw [glue_eq_ite_indicator, Set.indicator_of_mem hμ, Pi.one_apply]
      rw [Finset.sum_congr rfl hTermEq, telescoping_sum_ite_eq (b := fun k => a k R)
        (fun k => ha.2.2.1 k R), hg.1 m i₀ hi₀ μ hμ R hR]
      have hz : a (max m n) R = 0 := by rw [ha.2.2.2 (max m n) (le_max_right m n)]; rfl
      simp only [hz, tsub_zero]
    · intro i hi hiCond
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : μ ∉ g.windowBand i := fun h => hiCond (g.cell_index_unique h hμ)
      rw [glue_eq_ite_indicator, Set.indicator_of_notMem hnot]
      simp
    · intro h
      exact absurd (Finset.mem_range.mpr hi₀) h
  · push Not at hex
    rw [hg.2 m μ hex]
    refine (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_).symm
    rw [glue_eq_ite_indicator, Set.indicator_of_notMem (hex i (Finset.mem_range.mp hi))]
    simp

end ZeroEstimates
