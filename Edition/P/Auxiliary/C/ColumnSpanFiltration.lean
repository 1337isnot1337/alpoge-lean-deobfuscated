/- Reading edition
Builds a filtration from column spans of shifted steps for matrices with standard basis
columns, computing its steps, mass, first moment, translation and scaling behaviour and a
convexity inequality.
-/

module
public import P.Auxiliary.C.ColumnSpanDimensionTheory
public import P.Auxiliary.F.FirstMomentIntegralFormula

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone ColumnSpan
universe u

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ}

theorem valid_finite_sup (hWitness : HasStandardBasisColumns v) (y : κ → M.F) (β : κ → ℝ) :
    IsFiltration fun b => columnSpan v fun i => (y i).step (b - β i) := by
  simpa only [Filtration2.step_translate] using
    Filtration2.isFiltration_comp_of_short (columnSpan_mono (M := M) v) (columnSpan_top_of_has_basis_columns hWitness) (columnSpan_bot v)
    (fun U V h => dim_columnSpan_sub_le_sum_sub v U V h) fun i => (y i).translate2 (β i)

def columnSpanFiltration (hWitness : HasStandardBasisColumns v) (y : κ → M.F) (β : κ → ℝ) : Filtration2 (M.Sub ρ) :=
  Filtration2.of_dist_le2 (fun b => columnSpan v fun i => (y i).step (b - β i)) (valid_finite_sup hWitness y β)

theorem columnSpanFiltration_step (hWitness : HasStandardBasisColumns v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (columnSpanFiltration hWitness y β).step b = columnSpan v fun i => (y i).step (b - β i) := rfl

theorem columnSpanFiltration_step_le_iff (hWitness : HasStandardBasisColumns v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (columnSpanFiltration hWitness y β).step b ≤ S ↔ ∀ i, SubmoduleModel.Sub.mapVector (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S := by
  rw [columnSpanFiltration_step]
  exact ⟨fun h i => (mapVector_le_columnSpan2 v _ i).trans h, columnSpan_le⟩

omit [DecidableEq ρ] in
theorem lattice_unitDim_pi (hm : M.mass2 = 1) : mass2 (M.Sub ρ) = Fintype.card ρ := by
  classical
  have top : columnSpan (1 : Matrix ρ ρ ℤ) (fun _ => (⊤ : M.Sub Unit)) = ⊤ :=
    columnSpan_eq_top_of_basis_columns fun j => ⟨j, rfl, fun j' => Matrix.one_apply⟩
  change FiniteRankModel.size2 (⊤ : M.Sub ρ) = _
  rw [← top, dim_columnSpan_one2, show FiniteRankModel.size2 (⊤ : M.Sub Unit) = 1 from hm, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

theorem integrand_eq_dim_sub_rank (hm : M.mass2 = 1) (hWitness : HasStandardBasisColumns v) (y : κ → M.F) (β : κ → ℝ) :
    normalizedStepDimension v y β = fun b => val ((columnSpanFiltration hWitness y β).step b) - if b < 0 then mass2 (M.Sub ρ) else 0 := by
  funext b
  rw [normalizedStepDimension, columnSpanFiltration_step, lattice_unitDim_pi hm]
  rfl

theorem firstMoment_eq_columnSpanFiltration (hm : M.mass2 = 1) (hWitness : HasStandardBasisColumns v) (y : κ → M.F) (β : κ → ℝ) :
    integratedStepDimension v y β = (columnSpanFiltration hWitness y β).mean2 := by
  rw [integratedStepDimension, Filtration2.firstMoment_eq_integral, integrand_eq_dim_sub_rank hm hWitness]

theorem columnSpanFiltration_add_const (hWitness : HasStandardBasisColumns v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    columnSpanFiltration hWitness y (fun i => β i + c) = (columnSpanFiltration hWitness y β).translate2 c := by
  refine Filtration2.ext (funext fun b => ?_)
  rw [Filtration2.step_translate, columnSpanFiltration_step, columnSpanFiltration_step]
  congr 1
  funext i
  rw [sub_add_eq_sub_sub, sub_right_comm]

theorem columnSpanFiltration_smul (hWitness : HasStandardBasisColumns v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    columnSpanFiltration hWitness (fun i => ξ • y i) (fun i => ξ * β i) = ξ • columnSpanFiltration hWitness y β := by
  refine Filtration2.ext (funext fun b => ?_)
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [MetricCone.zero_smul2, columnSpanFiltration_step, Filtration2.zero_step, NNReal.coe_zero, zero_mul, sub_zero]
    split_ifs
    · exact columnSpan_top_of_has_basis_columns (M := M) hWitness
    · exact columnSpan_bot (M := M) v
  · rw [Filtration2.smul_step_of_ne_zero hξ, columnSpanFiltration_step, columnSpanFiltration_step]
    congr 1
    funext i
    rw [Filtration2.smul_step_of_ne_zero hξ]
    congr 1
    field_simp

theorem columnSpanFiltration_convex_step_le (hWitness : HasStandardBasisColumns v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (columnSpanFiltration hWitness y fun i => s * β i + t * β' i).step c ≤
      (s • columnSpanFiltration hWitness y β ⊞₂ t • columnSpanFiltration hWitness y β').step c := by
  rw [Filtration2.box_step_eq_iSup_int]
  refine le_iInf₂ fun c' hc' =>
    ((columnSpanFiltration hWitness y _).anti (le_of_lt hc')).trans ((columnSpanFiltration_step_le_iff hWitness).2 fun i => ?_)
  set w := c' - (s * β i + t * β' i) with hw
  have col : ∀ (γ : κ → ℝ) (b : ℝ), b - γ i = w →
      SubmoduleModel.Sub.mapVector (fun j => (v j i : K)) ((y i).step w) ≤ (columnSpanFiltration hWitness y γ).step b :=
    fun γ b e => e ▸ (columnSpanFiltration_step_le_iff hWitness).1 le_rfl i
  have e : c' - s * (w + β i) = t * (w + β' i) := by linear_combination -hw - w * hst
  refine le_iSup_of_le (s * (w + β i)) (le_inf ?_ ?_)
  · rw [Filtration2.smul_step_of_ne_zero hs, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hs)]
    exact col β _ (add_sub_cancel_right w _)
  · rw [Filtration2.smul_step_of_ne_zero ht, e, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)]
    exact col β' _ (add_sub_cancel_right w _)

end AuxiliaryTheory
