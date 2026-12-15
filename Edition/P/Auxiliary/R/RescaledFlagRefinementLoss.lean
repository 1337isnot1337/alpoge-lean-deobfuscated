/- Reading edition
Compares steps of rescaled filtrations shifted by a bounded perturbation, defines a local
oscillation of a filtration, and bounds the dimension lost by refining along a descending
flag. This loss vanishes as the scale grows when no atoms exist.
-/

module
public import P.Auxiliary.C.ColumnSpanFlagDimensionBounds
public import P.Auxiliary.I.IntegratedColumnDimension
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.LimitTheory
open MetricCone ColumnSpan FiniteRankModel
universe u

section Preliminaries
variable {L : Type*} [CompleteValuedLattice L] {Z y : Filtration2 L} {ξ : ℝ}

theorem step_add_le_box_step_of_bounded (hy : y.SupportedIn ξ) (b : ℝ) : Z.step (b + ξ) ≤ (Z ⊞₂ y).step b := by
  have h := Filtration2.inf_step_le_box_step_add Z y (b + ξ) (-ξ)
  rwa [hy.low _ le_rfl, inf_top_eq, add_neg_cancel_right] at h

theorem box_step_le_step_sub_of_bounded (hy : y.SupportedIn ξ) (b : ℝ) : (Z ⊞₂ y).step b ≤ Z.step (b - ξ) := by
  rw [Z.left (b - ξ), Filtration2.box_step_eq_iSup_int]
  refine le_iInf₂ fun c hc => iInf₂_le_of_le (c + ξ) (mem_Iio.2 (by linarith [mem_Iio.1 hc])) (iSup_le fun a => ?_)
  rcases le_or_gt c a with h | h
  · exact inf_le_left.trans (Z.anti h)
  · rw [hy.high _ (by linarith), inf_bot_eq]
    exact bot_le

private theorem step_div_le_smul_shift_step {ϱ : ℝ≥0} (hGammaLe10 : ϱ ≠ 0) (hy : y.SupportedIn ξ) (b : ℝ) :
    Z.step ((b + ξ) / ϱ) ≤ (ϱ • Z ⊞₂ y).step b :=
  Filtration2.smul_step_of_ne_zero hGammaLe10 Z _ ▸ step_add_le_box_step_of_bounded hy b

private theorem smul_shift_step_le_step_div {ϱ : ℝ≥0} (hGammaLe10 : ϱ ≠ 0) (hy : y.SupportedIn ξ) (b : ℝ) :
    (ϱ • Z ⊞₂ y).step b ≤ Z.step ((b - ξ) / ϱ) :=
  Filtration2.smul_step_of_ne_zero hGammaLe10 Z _ ▸ box_step_le_step_sub_of_bounded hy b

def patchState (z : Filtration2 L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem step_difference_nonneg (z : Filtration2 L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ patchState z g r :=
  sub_nonneg.2 (Filtration2.val_mono (z.anti (by linarith)))

theorem tendsto_window_mass_of_no_atom {z : Filtration2 L} {g : ℝ} (hInPolar : z.extendedGroupLaw {g} = 0) : Tendsto (patchState z g) (𝓝 0) (𝓝 0) := by
  have c := (Filtration2.continuousAt_val_step_of_no_atom z hInPolar).tendsto
  have h := (c.comp ((continuous_sub_left g).tendsto' 0 g (sub_zero g))).sub
    (c.comp ((by fun_prop : Continuous (g + ·)).tendsto' 0 g (add_zero g)))
  rwa [sub_self] at h
end Preliminaries

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.DescendingFlag) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).SupportedIn ξ)
  {ϱ : ℝ≥0} (hGammaLe10 : ϱ ≠ 0)
include hg hy hGammaLe10

omit [Fintype κ] in
theorem steps_comparable_outside_window {b : ℝ} (j : Fin (C.n + 1)) (eventually_low_gap_top : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have pos : (0 : ℝ) < ϱ := by positivity
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at eventually_low_gap_top
  rcases hg j with h | h | h <;> rw [h]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  · refine eventually_low_gap_top.imp (fun l i => (z.anti ?_).trans (step_div_le_smul_shift_step hGammaLe10 (hy i) b)) fun l i => (smul_shift_step_le_step_div hGammaLe10 (hy i) b).trans (z.anti ?_)
    · exact (div_le_iff₀ pos).2 (by linarith)
    · exact (le_div_iff₀ pos).2 (by linarith)

theorem columnSpan_dim_loss_le_window_sum (hWitness : HasStandardBasisColumns v) (hξ : 0 ≤ ξ) (b : ℝ) :
    size2 (columnSpan v fun i => (ϱ • z ⊞₂ y i).step b) - size2 (columnSpan v fun i => C.gradedMap Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * patchState z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := by positivity
  have term (j) : 0 ≤ (Fintype.card κ : ℝ) * patchState z (g j) (2 * ξ / ϱ) :=
    mul_nonneg (Nat.cast_nonneg _) (step_difference_nonneg z _ (by positivity))
  by_cases controlled_approx_of_same_point : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := controlled_approx_of_same_point
    have cmp (k) : C.c k ≤ z.step ((b + ξ) / ϱ) ∨ z.step ((b + ξ) / ϱ) ≤ C.c k := by
      rcases hg k with h | h | h <;> rw [h]
      exacts [.inr le_top, .inl bot_le, (le_total _ (g k)).imp (z.anti ·) (z.anti ·)]
    refine (dim_columnSpan_graded_loss_le hWitness C (fun i => step_div_le_smul_shift_step hGammaLe10 (hy i) b) (fun i => smul_shift_step_le_step_div hGammaLe10 (hy i) b) cmp).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => indicator_nonneg (fun _ _ => term k) b) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    gcongr
    refine sub_le_sub (Filtration2.val_mono (z.anti ?_)) (Filtration2.val_mono (z.anti ?_))
    · rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
  · push Not at controlled_approx_of_same_point
    rw [dim_columnSpan_graded_eq hWitness C fun k => steps_comparable_outside_window C hg hy hGammaLe10 k (controlled_approx_of_same_point k), sub_self]
    exact Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => term k) b

theorem graded_integral_loss_le_window_sum (hm : M.mass2 = 1) (hWitness : HasStandardBasisColumns v) (hξ : 0 ≤ ξ) :
    integratedStepDimension v (fun i => ϱ • z ⊞₂ y i) 0 - integratedStepDimension v (fun i => C.gradedFiltration (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * patchState z (g j) (2 * ξ / ϱ)) := by
  have hm' : C.inducedMap.mass2 = 1 := by
    rw [← hm]
    show size2 (⊤ : C.inducedMap.Sub Unit) = size2 (⊤ : M.Sub Unit)
    rw [← (C.exists_graded_map Unit).choose_spec.2.1]
    exact (C.exists_graded_map Unit).choose_spec.1 ⊤
  have I₁ := integrable_centered_column_dim hm hWitness (fun i => ϱ • z ⊞₂ y i) 0
  have I₂ := integrable_centered_column_dim hm' hWitness (fun i => C.gradedFiltration (ϱ • z ⊞₂ y i)) 0
  have I₃ (j) : Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => (Fintype.card κ : ℝ) * patchState z (g j) (2 * ξ / ϱ)) :=
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [integratedStepDimension, integratedStepDimension, ← integral_sub I₁ I₂]
  refine (integral_mono (I₁.sub I₂) (integrable_finsetSum .univ fun j _ => I₃ j) fun b => ?_).trans_eq ?_
  · have := columnSpan_dim_loss_le_window_sum C hg hy hGammaLe10 hWitness hξ b
    simp only [normalizedStepDimension, Pi.sub_apply, Pi.zero_apply, sub_zero, sub_sub_sub_cancel_right]
    exact this
  rw [integral_finsetSum _ fun j _ => I₃ j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
  ring

omit hg hy hGammaLe10 [Fintype ρ] [DecidableEq ρ] in
theorem tendsto_window_sum_of_atomless (hInPolar : ∀ a, z.extendedGroupLaw {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * patchState z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have r : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / (ϱ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  simpa using tendsto_finsetSum _ fun j _ => (((tendsto_window_mass_of_no_atom (hInPolar (g j))).comp r).const_mul _).const_mul _

end AuxiliaryTheory.LimitTheory
