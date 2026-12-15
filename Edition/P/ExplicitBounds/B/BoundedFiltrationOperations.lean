/- Reading edition
Establishes degree and step bounds for finite filtrations under renaming, natural scaling
and box sums, including sums with scaled indicators.
-/

import P.ExplicitBounds.S.ScaleParameterInequalities
import P.Auxiliary.P.PrimeClassSizesAndHeightBounds

open scoped NNReal
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

section
variable {A : ArithmeticModel} {d : DegreeTheory A}

private theorem is_integer_step_bool_indicator (U : A.M.Sub Unit) : LocalModels.IsIntegerStep (Filtration2.indicator2 U : A.M.F) 1 := by
  refine ⟨fun a => ?_, Filtration2.step_indicator_of_nonpos U (by norm_num),
    Filtration2.step_indicator_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_nonpos
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Filtration2.step_indicator, h₀, h₁]

private theorem degree_nat_smul (N : ℕ) (y : A.M.F) :
    d.D ((N : ℝ≥0) • y) = N * d.D y := by
  simpa using d.D_smul_translate (N : ℝ≥0) 0 y

private theorem neg_step_degree_le_degree {y : A.M.F} {R : ℕ} (compatibility_of_successive_data : A.isFiniteBasic y) (hy : LocalModels.IsIntegerStep y R)
    (l : ℤ) : -d.deg (y.step l) ≤ d.D y := by
  have hsum := d.adjustedD_eq_neg_sum (ArithmeticModel.LocalPointData.triv A) compatibility_of_successive_data hy
  simp only [d.adjustedD_triv, d.adjustedDegree_triv] at hsum
  have nonneg : ∀ i : ℤ, 0 ≤ -d.deg (y.step i) := fun i => neg_nonneg.2 (d.nonpos _ (compatibility_of_successive_data.2 _))
  rw [hsum, ← Finset.sum_neg_distrib]
  by_cases hl : l ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (fun i _ => nonneg i) hl
  · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun i _ => nonneg i)
    rcases le_or_gt l (-(R : ℤ)) with hle | hgt
    · have mono := y.anti (show ((l : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
      rw [hy.2.1, top_le_iff] at mono
      rw [mono, d.deg_top, neg_zero]
    · have hR : (R : ℤ) + 1 ≤ l := by
        by_contra hc
        exact hl (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
      have mono := y.anti (show (R : ℝ) + 1 ≤ ((l : ℤ) : ℝ) by exact_mod_cast hR)
      rw [hy.2.2, le_bot_iff] at mono
      rw [mono, d.deg_bot, neg_zero]

private theorem degree_box_sum_le {C : ℝ} (hC : d.BoxDefectLowerBound C) {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : LocalModels.IsIntegerStep y R) (hz : LocalModels.IsIntegerStep z R) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + C * R * Real.log (2 * R / 1) := by
  simpa only [d.adjustedD_triv] using d.adjustedD_boxplus_le (ArithmeticModel.LocalPointData.triv A) hC one_pos
    (by exact_mod_cast hR) compatibility_of_successive_data hFixedPair (grid_bounded_one_iff_integer_step.2 hy) (grid_bounded_one_iff_integer_step.2 hz)

end

namespace ScaleParameters
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ScaleParameters d n}

namespace NumericalBounds3
variable (h : K.NumericalBounds3)
include h

private theorem box_defect_le_degree_budget :
    K.level.degreeEstimateConstant * K.level.quarterRootScale * Real.log (2 * K.level.quarterRootScale / 1) ≤ K.D₀ := by
  have c0 : 0 ≤ K.level.degreeEstimateConstant := K.level.hScaleBound29.nonneg
  have hAbsSumOne : (1 : ℝ) ≤ K.level.quarterRootScale := by exact_mod_cast K.level.hOneLeFloor
  have hLogLe : Real.log (2 * K.level.quarterRootScale / 1) ≤ 2 * K.level.quarterRootScale := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc K.level.degreeEstimateConstant * K.level.quarterRootScale * Real.log (2 * K.level.quarterRootScale / 1)
      ≤ K.level.degreeEstimateConstant * K.level.quarterRootScale * (2 * K.level.quarterRootScale) := by gcongr
    _ = 2 * K.level.degreeEstimateConstant * (K.level.quarterRootScale : ℝ) ^ 2 := by ring
    _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.exponent_le_vanishing_bound
    _ ≤ K.J := div_le_self h.j_pos.le (h.one_le_q_pow_real 60)
    _ ≤ K.D₀ := h.low.2.2.1

private theorem integer_step_at_level_bound {y : A.M.F} {c : ℕ} (hy : LocalModels.IsIntegerStep y (c * K.ρ))
    (hc : c ≤ K.Q ^ 60) : LocalModels.IsIntegerStep y K.level.quarterRootScale :=
  hy.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1)

private theorem mul_degree_budget_le_pow_mul_rho {c : ℝ} {i : ℕ} (hc : c ≤ (K.Q : ℝ) ^ i) :
    c * K.D₀ ≤ (K.Q : ℝ) ^ i * K.ρ * K.D₀ := by
  have hOneLeRho4 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_one_le_and_coe
  exact mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right (h.q_pow_pos i).le hOneLeRho4))
    h.degree_budget_pos.le

private theorem pow_mul_rho_degree_budget_mono {i j : ℕ} (hij : i ≤ j) :
    (K.Q : ℝ) ^ i * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ j * K.ρ * K.D₀ := by
  have := h.degree_budget_pos
  gcongr
  exact h.one_le_q_real

end NumericalBounds3

theorem boundedFiltration.low (h : K.NumericalBounds3) {c : ℕ} {y : A.M.F} (hy : K.boundedFiltration c y)
    (hc : c ≤ K.Q ^ 60) : K.level.IsBoundedFiniteIntegerStep y :=
  ⟨hy.1, h.integer_step_at_level_bound hy.2.1 hc,
    hy.2.2.trans ((h.mul_degree_budget_le_pow_mul_rho (by exact_mod_cast hc)).trans h.low.2.1)⟩

theorem boundedFiltration.to_test_filtration (h : K.NumericalBounds3) {c : ℕ} {y : A.M.F} (hy : K.boundedFiltration c y)
    (hc : c ≤ K.Q ^ 10) : K.testFiltration y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (h.mul_degree_budget_le_pow_mul_rho (by exact_mod_cast hc))⟩

theorem testFiltration.low (h : K.NumericalBounds3) {y : A.M.F} (hy : K.testFiltration y) : K.level.IsBoundedFiniteIntegerStep y :=
  ⟨hy.1, h.integer_step_at_level_bound hy.2.1 (Nat.pow_le_pow_right (by have := h.Q_lower_bound; omega) (by norm_num)),
    hy.2.2.trans ((h.pow_mul_rho_degree_budget_mono (by norm_num : 10 ≤ 60)).trans h.low.2.1)⟩

theorem boundedFiltration.mono (h : K.NumericalBounds3) {c c' : ℕ} {y : A.M.F} (hy : K.boundedFiltration c y)
    (hc : c ≤ c') : K.boundedFiltration c' y :=
  ⟨hy.1, hy.2.1.mono (Nat.mul_le_mul_right _ hc),
    hy.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.degree_budget_pos.le)⟩

theorem degree_rename (g : finiteRenamingGroup) {y : A.M.F} (hy : A.isFiniteBasic y) : d.D (g • y) = d.D y :=
  d.D_modularAction g hy

theorem centered_norm_rename (g : finiteRenamingGroup) {y : A.M.F} (hy : A.isFiniteBasic y) : norm2 (g • y).center2 = norm2 y.center2 :=
  MidpointSplitting.norm_truncation_modular_action g y

theorem boundedFiltration.smul (h : K.NumericalBounds3) (g : finiteRenamingGroup) {c : ℕ} {y : A.M.F} (hy : K.boundedFiltration c y) :
    K.boundedFiltration c (g • y) :=
  ⟨hy.1.modularAction g, FiltrationApproximation.isIntegerStep_modularAction hy.2.1 g, (d.D_modularAction g hy.1).trans_le hy.2.2⟩

theorem smallFiltration.smul (h : K.NumericalBounds3) (g : finiteRenamingGroup) {y : A.M.F} (hf : A.isFiniteBasic y) (hy : K.smallFiltration y) :
    K.smallFiltration (g • y) :=
  ⟨FiltrationApproximation.isIntegerStep_modularAction hy.1 g, (d.D_modularAction g hf).trans_le hy.2⟩

theorem testFiltration.smul (h : K.NumericalBounds3) (g : finiteRenamingGroup) {y : A.M.F} (hy : K.testFiltration y) :
    K.testFiltration (g • y) :=
  ⟨hy.1.modularAction g, FiltrationApproximation.isIntegerStep_modularAction hy.2.1 g, (d.D_modularAction g hy.1).trans_le hy.2.2⟩

theorem boundedFiltration.boxSum (h : K.NumericalBounds3) {c c' : ℕ} {y y' : A.M.F} (hy : K.boundedFiltration c y)
    (hy' : K.boundedFiltration c' y') (hc : c + c' ≤ K.Q ^ 60) : K.boundedFiltration (c + c' + 1) (y ⊞₂ y') := by
  obtain ⟨compatibility_of_successive_data, hI, hD⟩ := hy
  obtain ⟨hyMem, hI', hD'⟩ := hy'
  have hB := degree_box_sum_le K.level.hScaleBound29.box K.level.hOneLeFloor compatibility_of_successive_data hyMem
    (h.integer_step_at_level_bound hI ((Nat.le_add_right _ _).trans hc))
    (h.integer_step_at_level_bound hI' ((Nat.le_add_left _ _).trans hc))
  have sizeLogCost := h.box_defect_le_degree_budget
  have hR : c * K.ρ + c' * K.ρ ≤ (c + c' + 1) * K.ρ := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨compatibility_of_successive_data.box hyMem, (hI.box hI').mono hR, ?_⟩
  push_cast
  linarith

theorem boundedFiltration.shift_nsmul (h : K.NumericalBounds3) (N : ℕ) {c : ℕ} {y : A.M.F} (hy : K.boundedFiltration c y) :
    K.boundedFiltration (N * c) ((N : ℝ≥0) • y) := by
  refine ⟨hy.1.smul _, by rw [mul_assoc]; exact hy.2.1.smul N, ?_⟩
  rw [degree_nat_smul, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hy.2.2 (Nat.cast_nonneg N)

theorem smallFiltration.scaled_by_k_bounded (h : K.NumericalBounds3) {y : A.M.F} (hf : A.isFiniteBasic y)
    (hy : K.smallFiltration y) : K.boundedFiltration 1 ((K.k : ℝ≥0) • y) := by
  refine ⟨hf.smul _, (hy.1.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
  rw [Nat.cast_one, one_mul, degree_nat_smul]
  exact (mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg _)).trans h.nodes.2.2

theorem boundedFiltration.exists_power_series_correction (h : K.NumericalBounds3) {c : ℕ} {y : A.M.F} (hy : K.boundedFiltration c y) (l : ℤ) :
    A.Generated (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀ :=
  ⟨hy.1.2 l, (neg_step_degree_le_degree hy.1 hy.2.1 l).trans hy.2.2⟩

theorem test_indicator_and_box_sum (h : K.NumericalBounds3) (N : ℕ) {T : A.M.Sub Unit} {x : A.M.F}
    (hT : A.Generated T) (hIndexWeightEq : -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀) (hN : N ≤ K.ρ) (hx : K.boundedFiltration 1 x) :
    K.testFiltration ((N : ℝ≥0) • Filtration2.indicator2 T) ∧ K.testFiltration (x ⊞₂ (N : ℝ≥0) • Filtration2.indicator2 T) := by
  obtain ⟨fx, hfx, hfxSpec⟩ := hx
  have hDOnePos := h.degree_budget_pos
  have hOneLeRho4 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.rho_one_le_and_coe
  have hFinite : A.isFiniteBasic ((N : ℝ≥0) • Filtration2.indicator2 T) := (ArithmeticModel.isFiniteBasic.indicator2 hT).smul _
  have hScaled : LocalModels.IsIntegerStep ((N : ℝ≥0) • Filtration2.indicator2 T : A.M.F) (N * 1) := (is_integer_step_bool_indicator T).smul N
  have hDBound : d.D ((N : ℝ≥0) • Filtration2.indicator2 T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have := h.q_pow_pos 9
    have := neg_nonneg.2 (d.nonpos _ hT)
    rw [degree_nat_smul, d.D_boolIndicator]
    calc (N : ℝ) * -d.deg T ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
  have hQTen : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (h.hundred_mul_q_pow_le_nat (i := 0) (j := 10) (by norm_num))
  have hRhoLe : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨⟨hFinite, hScaled.mono (by rw [mul_one]; exact hN.trans hRhoLe),
    hDBound.trans (h.pow_mul_rho_degree_budget_mono (by norm_num))⟩, ?_⟩
  have hRhoLeAbs : K.ρ ≤ K.level.quarterRootScale :=
    (Nat.le_mul_of_pos_left _ (h.one_le_q_pow_nat 60)).trans h.low.1
  have hB := degree_box_sum_le K.level.hScaleBound29.box K.level.hOneLeFloor fx hFinite
    (hfx.mono (by rw [one_mul]; exact hRhoLeAbs)) (hScaled.mono (by rw [mul_one]; exact hN.trans hRhoLeAbs))
  have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ hQTen
  refine ⟨fx.box hFinite, (hfx.box hScaled).mono (by omega), ?_⟩
  have sizeLogCost := h.box_defect_le_degree_budget
  have hDZeroLe : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hDOnePos.le (one_le_mul_of_one_le_of_one_le (h.one_le_q_pow_real 9) hOneLeRho4)
  have hHundred : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
    have e := h.hundred_mul_q_pow_le_real (i := 9) (j := 10) (by norm_num)
    calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by gcongr
  rw [Nat.cast_one, one_mul] at hfxSpec
  linarith

theorem bounded_zero2 (h : K.NumericalBounds3) : K.boundedFiltration 0 0 :=
  ⟨ArithmeticModel.isFiniteBasic.topPath, by rw [zero_mul]; exact LocalModels.IsIntegerStep.topPath,
    by rw [d.D_zero, Nat.cast_zero, zero_mul]⟩

end ScaleParameters

end ArithBounds.InfiniteDepthScaling
