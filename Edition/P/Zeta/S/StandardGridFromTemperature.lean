/- Reading edition
Builds a geometric grid from a scale and a large threshold, computes its total ratio, and
identifies sums of shell indicators with indicators of a single half-open interval.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.DyadicScales

open ZeroEstimates

def gridOfScale (β T : ℝ) (hβ : 0 < β) (hT : 100 ≤ T) : ExtendedGridPoint where
  β := β
  η := Real.log (2 * (1 - 2 / T)) / ⌊T⌋₊
  K := ⌊T⌋₊
  betaPos := hβ
  etaPos := by
    have hTPos6 : 0 < T := by linarith
    have hfl : (0 : ℝ) < ⌊T⌋₊ := by
      have : (1 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    refine div_pos (Real.log_pos ?_) hfl
    have : 2 / T ≤ 1 / 50 := by rw [div_le_iff₀ hTPos6]; linarith
    linarith
  etaLe := by
    have hTPos6 : 0 < T := by linarith
    have hfl : (100 : ℝ) ≤ ⌊T⌋₊ := by
      have : (100 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    have h4 : 0 ≤ 2 / T := by positivity
    have hx : 0 < 2 * (1 - 2 / T) := by
      have : 2 / T ≤ 1 / 50 := by rw [div_le_iff₀ hTPos6]; linarith
      linarith
    have hl := Real.log_le_sub_one_of_pos hx
    rw [div_le_iff₀ (by linarith)]
    linarith

theorem exp_depth_mul_step (β T : ℝ) (hβ : 0 < β) (hT : 100 ≤ T) :
    Real.exp ((gridOfScale β T hβ hT).K * (gridOfScale β T hβ hT).η) = 2 * (1 - 2 / T) := by
  have hTPos6 : 0 < T := by linarith
  have hfl : (0 : ℝ) < ⌊T⌋₊ := by
    have : (1 : ℕ) ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast this
  have hx : 0 < 2 * (1 - 2 / T) := by
    have : 2 / T ≤ 1 / 50 := by rw [div_le_iff₀ hTPos6]; linarith
    linarith
  show Real.exp ((⌊T⌋₊ : ℝ) * (Real.log (2 * (1 - 2 / T)) / ⌊T⌋₊)) = _
  rw [mul_div_cancel₀ _ hfl.ne', Real.exp_log hx]

theorem sum_shell_indicator_eq_Ioc (g : ExtendedGridPoint) (n : ℕ) (μ : ℝ) :
    ∑ j ∈ Finset.range n, (g.schemeTensor j).indicator (1 : ℝ → ℝ≥0) μ =
      (Set.Ioc g.β (g.β * Real.exp (n * g.η))).indicator (fun _ => (1 : ℝ≥0)) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hη := g.etaPos
    have hb : g.β ≤ g.β * Real.exp (n * g.η) :=
      le_mul_of_one_le_right g.betaPos.le (Real.one_le_exp (by positivity))
    have hc : g.β * Real.exp (n * g.η) ≤ g.β * Real.exp (((n : ℝ) + 1) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hη.le))
        g.betaPos.le
    have hd : Disjoint (Set.Ioc g.β (g.β * Real.exp (n * g.η)))
        (Set.Ioc (g.β * Real.exp (n * g.η)) (g.β * Real.exp (((n : ℝ) + 1) * g.η))) :=
      Set.Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
    push_cast
    rw [← Set.Ioc_union_Ioc_eq_Ioc hb hc, Set.indicator_union_of_disjoint hd]
    rfl

theorem sum_shell_indicator_eq_full (g : ExtendedGridPoint) :
    (fun μ => ∑ j ∈ Finset.range g.K, (g.schemeTensor j).indicator (1 : ℝ → ℝ≥0) μ) =
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun _ => (1 : ℝ≥0) :=
  funext fun μ => sum_shell_indicator_eq_Ioc g g.K μ

theorem isDecreasingProfile_Ioc_indicator (n : ℕ) (a b : ℝ) :
    IsDecreasingProfile n (ZeroEstimates.Cone.prefixProfile n ((Set.Ioc a b).indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [ZeroEstimates.Cone.prefixProfile]
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · simp only [ZeroEstimates.Cone.prefixProfile]
    split_ifs
    · by_cases h : μ ∈ Set.Ioc a b <;> simp [Set.indicator, h]
    · simp
  · simp only [ZeroEstimates.Cone.prefixProfile]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le _ | (exfalso; omega) | simp
  · simp only [ZeroEstimates.Cone.prefixProfile]
    rw [if_neg (by omega)]

theorem prefixProfile_Ioc_le_one (n : ℕ) (a b : ℝ) (m : ℕ) (μ : ℝ) :
    ZeroEstimates.Cone.prefixProfile n ((Set.Ioc a b).indicator fun _ => (1 : ℝ≥0)) m μ ≤ 1 := by
  simp only [ZeroEstimates.Cone.prefixProfile]
  split_ifs
  · by_cases h : μ ∈ Set.Ioc a b <;> simp [Set.indicator, h]
  · simp

theorem isBandConstant_grid_profile (g : ExtendedGridPoint) (n : ℕ) :
    g.IsBandConstant (ZeroEstimates.Cone.prefixProfile n ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun _ => (1 : ℝ≥0))) := by
  have hη := g.etaPos
  have key : ∀ i < g.K, ∀ ν ∈ g.schemeTensor i,
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ≥0)) ν = 1 := by
    intro i hi ν hν
    simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at hν
    apply Set.indicator_of_mem
    have hSuccLeK : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
    constructor
    · exact lt_of_le_of_lt (le_mul_of_one_le_right g.betaPos.le (Real.one_le_exp (by positivity))) hν.1
    · exact hν.2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hSuccLeK hη.le)) g.betaPos.le)
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [ZeroEstimates.Cone.prefixProfile]
    split_ifs
    · rw [key i hi μ hμ, key i hi μ' hμ']
    · rfl
  · simp only [ZeroEstimates.Cone.prefixProfile]
    split_ifs
    · rw [← sum_shell_indicator_eq_Ioc g g.K μ]
      exact Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (hμ i (Finset.mem_range.mp hi)) _
    · rfl

end ZetaTheory.Filter.DyadicScales
