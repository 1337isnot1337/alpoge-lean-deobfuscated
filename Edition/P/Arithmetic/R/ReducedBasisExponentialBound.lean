/- Reading edition
Combines a uniform exclusion estimate with restriction to subfamilies to bound weight-four
basis parameters by exp(δJ) whenever datum size is sufficiently small relative to J.
-/

module
public import P.Arithmetic.L.LocalLogBoundsForChartSelections
public import P.Arithmetic.L.LocalLogEvaluationAndUniformThresholds
public import P.Arithmetic.T.TraceScalingAndHeightApproximation
public import P.Arithmetic.L.LocalTraceScalingToLineClassCharts
public import P.Arithmetic.L.LocalTraceScalingPlaceBounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d : ℕ} {Ω : Type}

theorem LocalTraceScalingData.exists_uniform_size_lower_bound (hPAux2 : LocalLogSumBound) (hs : s.Admissible5) {V : ReducedBasisFamily hT s d Ω}
    {pivot : Fin (weightSpaceDimension s.σ.g 4)} {A : ℕ} {c δ : ℝ} (hδ : 0 < δ) {Λ : Set (TraceMatrixPattern s)}
    (h : ∀ o, LocalTraceScalingData V pivot A c δ o) (hΛ : ∀ o, (h o).to_classWord = Λ) :
    ∃ ρ > (0 : ℝ), ∀ o, ¬(V.X o).size ≤ ρ * V.J o := by
  obtain ⟨D, hD⟩ := LocalTraceScalingData.exists_compatible_line_class_chart hs h hΛ
  obtain ⟨c', hcPrime, hc'⟩ := LocalTraceScalingData.uniform_infinite_place_line_bounds s c
  obtain ⟨ρ₀, hBoundAux, hρ⟩ := LineClassChart.negative_local_log_sum_lt2 hPAux2 (fun o => (V.X o).finrank_eq) V.one_le_bound3
    (TraceMatrixPattern.toSelection Λ A pivot) D (fun o => (hD o).1) (div_pos hδ (by norm_num : (0 : ℝ) < 8))
  refine ⟨min ρ₀ (ρ₀ / c'), lt_min hBoundAux (div_pos hBoundAux hcPrime), fun o hsize => ?_⟩
  have hIndexJ := V.one_le_bound3 o
  have hCoeffMem18 : ∀ l, (h o).initialData6 l ∈ Λ := fun l => hΛ o ▸ Or.inl ⟨l, rfl⟩
  have hMemIdeal : ∀ v, (h o).parameterData v ∈ Λ := fun v => hΛ o ▸ Or.inr ⟨v, rfl⟩
  have hSizeLe8 : (V.X o).size ≤ ρ₀ * V.J o :=
    hsize.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  have hScaledSize : c' * (V.X o).size ≤ ρ₀ * V.J o := by
    have := hsize.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ hcPrime] at this
    linarith
  have hlt := hρ o (fun v => ⟨_, hMemIdeal v⟩) (fun w => ⟨_, hCoeffMem18 w.maximalIdeal⟩)
    ((Datum3.log_discriminant_le_size _).trans hSizeLe8)
    (fun w z hz => by
      have := ((hD o).2.constraint_coeffs_finite (hCoeffMem18 w.maximalIdeal)).1 z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => ((hc' (hD o).2 (hMemIdeal v)).1 z hz).trans (Real.exp_le_exp.2 hScaledSize))
  have hU := (h o).uCondition
  have hq := (h o).q_pos
  rw [negative_log_sum_of_rational_values hU (r := (((h o).U * (h o).q : ℕ) : ℚ)⁻¹) (by positivity)
    (fun w => ((hD o).2.constraint_coeffs_finite (hCoeffMem18 w.maximalIdeal)).2)
    (fun v => (hc' (hD o).2 (hMemIdeal v)).2)] at hlt
  have hlog : Real.log (((((h o).U * (h o).q : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) + Real.log (h o).U = -Real.log (h o).q := by
    push_cast
    rw [Real.log_inv, Real.log_mul (by positivity) (by positivity)]
    ring
  rw [hlog] at hlt
  have hd : (1 : ℝ) ≤ finrank ℚ (V.X o).F := by exact_mod_cast Module.finrank_pos
  have hq' := (h o).globalCondition
  have hlq : 0 ≤ Real.log (h o).q := le_trans (by positivity) hq'
  nlinarith [mul_le_mul_of_nonneg_right hd hlq]

private def LocalTraceScalingData.restrictToSubtype {V : ReducedBasisFamily hT s d Ω} {pivot : Fin (weightSpaceDimension s.σ.g 4)} {A : ℕ}
    {c δ : ℝ} {p : Ω → Prop} {o : Subtype p} (h : LocalTraceScalingData V pivot A c δ o.1) :
    LocalTraceScalingData (V.comap2 Subtype.val) pivot A c δ o where
  q := h.q
  U := h.U
  t := h.t
  initialData6 := h.initialData6
  parameterData := h.parameterData
  q_pos := h.q_pos
  uCondition := h.uCondition
  single_one_ne_zero2 := h.single_one_ne_zero2
  eventually_log_q_le_log_J_mul := h.eventually_log_q_le_log_J_mul
  log_U_le := h.log_U_le
  indexCondition := h.indexCondition
  globalCondition := h.globalCondition
  archimedean_assembly_bound := h.archimedean_assembly_bound
  localCondition := h.localCondition
  finalEstimate := h.finalEstimate

theorem ReducedBasisFamily.weight_four_lam_le_exp (hPAux2 : LocalLogSumBound) (hs : s.Admissible5) (V : ReducedBasisFamily hT s d Ω)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∀ a, V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, a⟩ ≤ Real.exp (δ * V.J o) := by
  classical
  obtain ⟨A, c, -, hch⟩ := V.exists_local_trace_scaling_data hδ
  obtain ⟨ρ, hρ, hP⟩ := exists_uniform_threshold_of_finite2 (S := Fin (weightSpaceDimension s.σ.g 4) × Set (TraceMatrixPattern s)) id
    (P := fun ρ pl => ∀ o : {o : Ω // ∃ h : LocalTraceScalingData V pl.1 A c δ o, h.to_classWord = pl.2},
      ¬(V.X o.1).size ≤ ρ * V.J o.1)
    (fun ρ ρ' pl _ hRhoLePrime hP o hle => hP o
      (hle.trans (mul_le_mul_of_nonneg_right hRhoLePrime (by linarith [V.one_le_bound3 o.1]))))
    (fun pl => by
      obtain ⟨ρ, hρ, hP⟩ := LocalTraceScalingData.exists_uniform_size_lower_bound hPAux2 hs (V := V.comap2 Subtype.val) hδ
        (Λ := pl.2)
        (fun (o : {o : Ω // ∃ h : LocalTraceScalingData V pl.1 A c δ o, h.to_classWord = pl.2}) =>
          LocalTraceScalingData.restrictToSubtype (Classical.choose o.2))
        (fun o => Classical.choose_spec o.2)
      exact ⟨ρ, hρ, fun polynomial_bound_of_prod_unit hLabelBound => by obtain rfl : polynomial_bound_of_prod_unit = pl := hLabelBound; exact hP⟩)
  refine ⟨ρ, hρ, fun o hsize a => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have := Nonempty.intro a
  obtain ⟨pivot, hmax⟩ := Finite.exists_max fun b => V.lam o ⟨PluricanonicalIndex.four2 s.σ.g s.σ.two_le, b⟩
  obtain ⟨hc⟩ := hch o pivot hmax (hlt.le.trans (hmax a))
  exact hP (pivot, hc.to_classWord) ⟨o, hc, rfl⟩ hsize

end ArithmeticCore.FrobeniusProjectiveFiltration
