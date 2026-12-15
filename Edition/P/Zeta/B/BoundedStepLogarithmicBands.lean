/- Reading edition
Constructs a shifted logarithmic grid and proves that bounded step profiles decrease, stay
below one, and are constant on its bands with support inside them.
-/

module

public import P.Zeta.I.IntegerGridProfiles
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation

open ZeroEstimates

def shiftedGrid {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) (k₀ k₁ : ℤ) : ExtendedGridPoint :=
  ⟨h * Real.exp (k₀ * η), η, (k₁ - k₀).toNat, by positivity, hη, eta_le_one_div_fifty⟩

theorem mem_shifted_band_iff {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) (k₀ k₁ : ℤ) (i : ℕ) (μ : ℝ) :
    μ ∈ (shiftedGrid hh hη eta_le_one_div_fifty k₀ k₁).schemeTensor i ↔ 0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 = k₀ + i := by
  simp only [ExtendedGridPoint.schemeTensor, shiftedGrid, Set.mem_Ioc]
  have e1 : h * Real.exp (k₀ * η) * Real.exp (i * η) = h * Real.exp (((k₀ + i : ℤ) : ℝ) * η) := by
    rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  have e2 : h * Real.exp (k₀ * η) * Real.exp ((i + 1) * η) =
      h * Real.exp ((((k₀ + i : ℤ) : ℝ) + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf
  rw [e1, e2, sub_eq_iff_eq_add, Int.ceil_eq_iff]
  constructor
  · rintro ⟨hl, hr⟩
    have hμ : 0 < μ := lt_trans (by positivity) hl
    refine ⟨hμ, ?_, ?_⟩
    · have := Real.log_lt_log (by positivity) hl
      rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      rw [Real.log_div hμ.ne' hh.ne', lt_div_iff₀ hη]
      push_cast at this ⊢
      linarith
    · have := Real.log_le_log hμ hr
      rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      rw [Real.log_div hμ.ne' hh.ne', div_le_iff₀ hη]
      push_cast at this ⊢
      linarith
  · rintro ⟨hμ, hl, hr⟩
    rw [Real.log_div hμ.ne' hh.ne', lt_div_iff₀ hη] at hl
    rw [Real.log_div hμ.ne' hh.ne', div_le_iff₀ hη] at hr
    push_cast at hl hr
    constructor
    · rw [← Real.exp_log hμ, ← Real.exp_log hh, ← Real.exp_add]
      exact Real.exp_lt_exp.2 (by push_cast; linarith)
    · rw [← Real.exp_log hμ, ← Real.exp_log hh, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by push_cast; linarith)

theorem bounded_step_band_properties (P : WeightSystem) {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (eta_le_one_div_fifty : η ≤ 1 / 50) :
    IsDecreasingProfile m (P.toBoundedStep h η) ∧ (∀ j μ, P.toBoundedStep h η j μ ≤ 1) ∧
      (shiftedGrid hh hη eta_le_one_div_fifty k₀ k₁).IsBandConstant (P.toBoundedStep h η) ∧
      ∀ j μ, P.toBoundedStep h η j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + (shiftedGrid hh hη eta_le_one_div_fifty k₀ k₁).K),
        μ ∈ (shiftedGrid hh hη eta_le_one_div_fifty k₀ k₁).schemeTensor i := by
  obtain ⟨hanti, hle, hNonneg, hsupp⟩ := hP
  have hsup : ∀ j μ, P.toBoundedStep h η j μ ≠ 0 → ∃ i < (shiftedGrid hh hη eta_le_one_div_fifty k₀ k₁).K,
      μ ∈ (shiftedGrid hh hη eta_le_one_div_fifty k₀ k₁).schemeTensor i := by
    intro j μ hNonzero
    unfold WeightSystem.toBoundedStep at hNonzero
    split_ifs at hNonzero with hμ
    · obtain ⟨hMuLower, hMuUpper⟩ := hsupp j _ hNonzero
      refine ⟨(⌈Real.log (μ / h) / η⌉ - 1 - k₀).toNat, ?_, ?_⟩
      · show _ < (k₁ - k₀).toNat
        omega
      · rw [mem_shifted_band_iff]
        exact ⟨hμ, by omega⟩
    · exact absurd rfl hNonzero
  have hLeOne : ∀ j μ, P.toBoundedStep h η j μ ≤ 1 := by
    intro j μ
    unfold WeightSystem.toBoundedStep
    split_ifs
    · exact hle _ _
    · exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, hLeOne⟩, fun j μ => ?_, fun j hj => ?_⟩, hLeOne, ⟨?_, ?_⟩, ?_⟩
  · have hc : Measurable fun μ : ℝ => ⌈Real.log (μ / h) / η⌉ :=
      Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)
    unfold WeightSystem.toBoundedStep
    exact Measurable.ite measurableSet_Ioi ((measurable_of_countable fun k : ℤ => P j (k - 1)).comp hc)
      measurable_const
  · unfold WeightSystem.toBoundedStep
    split_ifs
    · exact hanti _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold WeightSystem.toBoundedStep
    split_ifs
    · exact hNonneg _ _ hj
    · rfl
  · intro j i _ μ hμ μ' hμ'
    rw [mem_shifted_band_iff] at hμ hμ'
    unfold WeightSystem.toBoundedStep
    rw [if_pos hμ.1, if_pos hμ'.1, hμ.2, hμ'.2]
  · intro j μ hoff
    by_contra hNonzero
    obtain ⟨i, hi, hμ⟩ := hsup j μ hNonzero
    exact hoff i hi hμ
  · intro j μ hNonzero
    obtain ⟨i, hi, hμ⟩ := hsup j μ hNonzero
    exact ⟨i, Finset.mem_Ico.2 ⟨Nat.zero_le _, by simpa using hi⟩, hμ⟩

end ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation
