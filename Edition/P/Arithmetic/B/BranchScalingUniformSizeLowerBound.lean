/- Reading edition
Combines a local logarithmic sum bound with compatible branch scaling data to obtain a
uniform positive lower bound for datum size relative to J.
-/

module
public import P.Arithmetic.C.ChartPairLocalScalingEstimates
public import P.Arithmetic.B.BranchScalingChartPairTables
public import P.Arithmetic.L.LocalLogBoundsForChartSelections

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d : ℕ} {Ω ψ φ : Type}

theorem ReducedBasisFamily.exists_size_lower_bound_of_scaling [Finite ψ] [Finite φ] (hPAux2 : LocalLogSumBound) (hs : s.Admissible5)
    (V : ReducedBasisFamily hT s d Ω) (c : ChartPairSelection s ψ φ) (hp : c.power = s.coverExponent)
    (hc : ∀ i, c.lines i = ChartFrameData.selectedBranchLines (c.vertices i)) {δ : ℝ} (hδ : 0 < δ)
    (F : ∀ o, (V.C o).BranchScalingData c (V.lam o) (δ * V.J o)) : ∃ ρ > (0 : ℝ), ∀ o, ρ * V.J o < (V.X o).size := by
  classical
  obtain ⟨t, ht⟩ := V.exists_compatible_chart_pair_tables hs c hp hδ F
  have hg : (0 : ℝ) < (8 * s.σ.g - 8 : ℕ) := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 0 < 8 * s.σ.g - 8)
  have hK : (0 : ℝ) < 32 * (8 * s.σ.g - 8 : ℕ) := by positivity
  obtain ⟨ρ₀, hBoundAux, H⟩ := ChartPairTables.negative_local_log_sum_lt2 (F := fun o => (V.X o).F) (J := V.J) hPAux2 hT
    (fun o => (V.X o).finrank_eq) V.one_le_bound3 c t (fun o => (ht o).1) (div_pos hδ hK)
  set M : ℝ := max 1 (Real.log s.frameScalingBound) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMPos : 0 < M := lt_of_lt_of_le one_pos hM1
  refine ⟨ρ₀ / M, div_pos hBoundAux hMPos, fun o => ?_⟩
  by_contra hlt'
  have hlt := not_lt.mp hlt'
  have hIndexJ : 1 ≤ V.J o := V.one_le_bound3 o
  have hsize : 1 ≤ (V.X o).size := (V.X o).one_le_size
  have hRhoLe4 : ρ₀ / M * V.J o ≤ ρ₀ * V.J o := by
    gcongr
    exact div_le_self hBoundAux.le hM1
  have hlog : Real.log s.frameScalingBound ≤ ρ₀ * V.J o := by
    have h1 : 1 ≤ ρ₀ / M * V.J o := hsize.trans hlt
    have h2 : ρ₀ * V.J o = M * (ρ₀ / M * V.J o) := by field_simp
    rw [h2]
    calc Real.log s.frameScalingBound ≤ M := le_max_right _ _
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * (ρ₀ / M * V.J o) := by gcongr
  have hm := (ht o).2
  have hf := V.reduced o
  have hValuationAux9 := H o (fun v => .inr ((F o).infiniteLabel v)) (fun w => (F o).finiteLabel w.maximalIdeal)
    (((V.X o).log_discriminant_le_size.trans hlt).trans hRhoLe4)
    (fun w z hz => by
      have := hm.finite_place_selective_stack_le_one (F o) hc hf w.maximalIdeal z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hm.infinite_place_selective_stack_le (F o) hc hf v z hz).trans
      ((Real.le_exp_log _).trans (Real.exp_le_exp.mpr hlog)))
  rw [hm.negative_local_log_sum_eq (F o)] at hValuationAux9
  have hAux5 := (F o).auxiliary_structure_of_components
  have hd : (1 : ℝ) ≤ d := by
    rw [← (V.X o).finrank_eq]
    exact_mod_cast Module.finrank_pos
  have hnn : 0 ≤ δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ)) := by positivity
  have : δ / (32 * (8 * s.σ.g - 8 : ℕ)) * V.J o ≤ d * (Real.log (F o).q - 2 * Real.log (F o).U) := by
    calc δ / (32 * (8 * s.σ.g - 8 : ℕ)) * V.J o = δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ)) := by ring
      _ ≤ 1 * (δ * V.J o / (32 * (8 * s.σ.g - 8 : ℕ))) := (one_mul _).ge
      _ ≤ d * (Real.log (F o).q - 2 * Real.log (F o).U) := by gcongr
  linarith

end ArithmeticCore.FrobeniusProjectiveFiltration
