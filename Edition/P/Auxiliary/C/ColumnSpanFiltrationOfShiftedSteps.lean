/- Reading edition
Builds a filtration whose step at b is the column span of shifted input steps, then proves
its step formula, an order criterion, first-moment identity, translation, scaling and
convex-combination behavior.
-/

module

public import P.Auxiliary.C.ColumnSpanDimensionBounds
public import P.Auxiliary.F.FiltrationFirstMomentIntegrals

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone ColumnSpanTheory
universe u

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ}

theorem valid_finite_sup (hWitness : HasStandardBasisColumns v) (y : κ → M.F) (β : κ → ℝ) :
    IsFiltration fun b => columnSpan v fun i => (y i).step (b - β i) :=
  Filtration2.isFiltration_comp_of_short (columnSpan_mono v) (columnSpan_top_of_has_basis_columns hWitness) (columnSpan_bot v) (dim_columnSpan_sub_le_sum_sub v)
    fun i => (y i).translate2 (β i)

def columnSpanFiltration (hWitness : HasStandardBasisColumns v) (y : κ → M.F) (β : κ → ℝ) : Filtration2 (M.Sub ρ) :=
  Filtration2.of_dist_le2 (fun b => columnSpan v fun i => (y i).step (b - β i)) (valid_finite_sup hWitness y β)

theorem columnSpanFiltration_step (hWitness : HasStandardBasisColumns v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (columnSpanFiltration hWitness y β).step b = columnSpan v fun i => (y i).step (b - β i) := rfl

theorem columnSpanFiltration_step_le_iff (hWitness : HasStandardBasisColumns v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (columnSpanFiltration hWitness y β).step b ≤ S ↔ ∀ i, SubmoduleModel.Sub.mapVector (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S :=
  iSup_le_iff

omit [DecidableEq ρ] in
theorem lattice_unitDim_pi (hm : M.mass2 = 1) : mass2 (M.Sub ρ) = Fintype.card ρ := by
  rw [← mul_one (Fintype.card ρ : ℝ), ← hm]
  exact FiniteRankModel.dim_top

theorem integrand_eq_dim_sub_rank (hm : M.mass2 = 1) (hWitness : HasStandardBasisColumns v) (y : κ → M.F) (β : κ → ℝ) :
    normalizedStepDimension v y β = fun b => val ((columnSpanFiltration hWitness y β).step b) - if b < 0 then mass2 (M.Sub ρ) else 0 := by
  rw [lattice_unitDim_pi hm]
  rfl

theorem firstMoment_eq_columnSpanFiltration (hm : M.mass2 = 1) (hWitness : HasStandardBasisColumns v) (y : κ → M.F) (β : κ → ℝ) :
    integratedStepDimension v y β = (columnSpanFiltration hWitness y β).mean2 := by
  rw [integratedStepDimension, integrand_eq_dim_sub_rank hm hWitness, Filtration2.firstMoment_eq_integral]

theorem columnSpanFiltration_add_const (hWitness : HasStandardBasisColumns v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    columnSpanFiltration hWitness y (fun i => β i + c) = (columnSpanFiltration hWitness y β).translate2 c := by
  ext1
  funext b
  simp only [columnSpanFiltration_step, Filtration2.step_translate, sub_sub, add_comm c]

theorem columnSpanFiltration_smul (hWitness : HasStandardBasisColumns v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    columnSpanFiltration hWitness (fun i => ξ • y i) (fun i => ξ * β i) = ξ • columnSpanFiltration hWitness y β := by
  ext1
  funext b
  rcases eq_or_ne ξ 0 with rfl | h
  · simp only [columnSpanFiltration_step, MetricCone.zero_smul2, NNReal.coe_zero, zero_mul, sub_zero, Filtration2.zero_step]
    split_ifs
    exacts [columnSpan_top_of_has_basis_columns hWitness, columnSpan_bot v]
  · simp only [columnSpanFiltration_step, Filtration2.smul_step_of_ne_zero h, sub_div, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 h)]

theorem columnSpanFiltration_convex_step_le (hWitness : HasStandardBasisColumns v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (columnSpanFiltration hWitness y fun i => s * β i + t * β' i).step c ≤
      (s • columnSpanFiltration hWitness y β ⊞₂ t • columnSpanFiltration hWitness y β').step c := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs.bot_lt
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht.bot_lt
  rw [Filtration2.box_step_eq_iSup_int]
  refine le_iInf₂ fun c' hc' => (columnSpanFiltration_step_le_iff hWitness).2 fun i => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = c - (s * β i + t * β' i) := ⟨_, rfl⟩
  rw [← ha]
  refine le_iSup_of_le (s * (a + β i)) (le_inf ?_ ?_)
  · rw [Filtration2.smul_step_of_ne_zero hs, mul_div_cancel_left₀ _ hs'.ne']
    simpa only [add_sub_cancel_right] using (columnSpanFiltration_step_le_iff hWitness (y := y) (β := β) (b := a + β i)).1 le_rfl i
  · rw [Filtration2.smul_step_of_ne_zero ht]
    refine le_trans (SubmoduleModel.Sub.vectorImage_mono _ ((y i).anti ?_)) ((columnSpanFiltration_step_le_iff hWitness).1 le_rfl i)
    have e : c = s * (a + β i) + t * (a + β' i) := by linear_combination -ha - a * hst
    rw [sub_le_iff_le_add, div_le_iff₀ ht']
    linarith [Set.mem_Iio.1 hc']

end AuxiliaryTheory
