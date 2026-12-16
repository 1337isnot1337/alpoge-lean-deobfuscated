/- Reading edition
For positive scale, standard basis columns and flags cut by z, window masses bound the
grading loss pointwise for perturbations supported in [−ξ, ξ] with ξ ≥ 0. At unit mass
they bound the integrated loss, tending to zero as the scale grows if z is atomless.
-/

module

public import P.Auxiliary.C.ColumnSpanDimensionUnderGrading
public import P.Auxiliary.I.IntegratedColumnDimensionCalculus
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.ColumnSpanTheory2
open MetricCone ColumnSpanTheory FiniteRankModel
universe u

section Preliminaries
variable {L : Type*} [CompleteValuedLattice L] {Z y : Filtration2 L} {ξ : ℝ}

theorem step_add_le_box_step_of_bounded (hy : y.SupportedIn ξ) (b : ℝ) : Z.step (b + ξ) ≤ (Z ⊞₂ y).step b := by
  have h := Filtration2.inf_step_le_box_step_add Z y (b + ξ) (-ξ)
  rwa [hy.low _ le_rfl, inf_top_eq, add_neg_cancel_right] at h

theorem box_step_le_step_sub_of_bounded (hy : y.SupportedIn ξ) (b : ℝ) : (Z ⊞₂ y).step b ≤ Z.step (b - ξ) := by
  refine Filtration2.sum_step_le (z := Z.translate2 ξ) (fun a c => ?_) b
  rcases le_or_gt c ξ with h | h
  · exact inf_le_left.trans (Z.anti (by linarith))
  · rw [hy.high c h, inf_bot_eq]
    exact bot_le

def windowMass (z : Filtration2 L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem step_difference_nonneg (z : Filtration2 L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ windowMass z g r :=
  sub_nonneg.2 (Filtration2.val_mono (z.anti (by linarith)))

theorem tendsto_window_mass_of_no_atom {z : Filtration2 L} {g : ℝ} (hNoAtom : z.marginalMeasure {g} = 0) : Tendsto (windowMass z g) (𝓝 0) (𝓝 0) := by
  have cont := (z.continuousAt_val_step_of_no_atom hNoAtom).tendsto
  have low : Tendsto (fun r : ℝ => g - r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (sub_zero g)
  have high : Tendsto (fun r : ℝ => g + r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (add_zero g)
  have lim := (cont.comp low).sub (cont.comp high)
  rwa [sub_self] at lim
end Preliminaries

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.DescendingFlag) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).SupportedIn ξ)
  {ϱ : ℝ≥0} (hRhoNeZero : ϱ ≠ 0)
include hg hy hRhoNeZero

omit [Fintype κ] in
theorem steps_comparable_outside_window {b : ℝ} (j : Fin (C.n + 1)) (hOutside : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have cut : z.step (g j) = (ϱ • z).step (ϱ * g j) := by
    rw [Filtration2.smul_step_of_ne_zero hRhoNeZero, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hRhoNeZero)]
  rcases hg j with e | e | e <;> rw [e]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  rw [cut]
  rcases le_or_gt b (ϱ * g j - ξ) with h | h
  · exact .inl fun i => ((ϱ • z).anti (by linarith)).trans (step_add_le_box_step_of_bounded (hy i) b)
  · have h' : ϱ * g j + ξ ≤ b := not_lt.1 fun l => hOutside ⟨h, l⟩
    exact .inr fun i => (box_step_le_step_sub_of_bounded (hy i) b).trans ((ϱ • z).anti (by linarith))

theorem columnSpan_dim_loss_le_window_sum (hBasisCols : HasStandardBasisColumns v) (hξ : 0 ≤ ξ) (b : ℝ) :
    relativeDimension (columnSpan v fun i => (ϱ • z ⊞₂ y i).step b) - relativeDimension (columnSpan v fun i => C.gradedMap Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * windowMass z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := NNReal.coe_pos.2 hRhoNeZero.bot_lt
  have nonneg : ∀ j, 0 ≤ (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      (fun _ => Fintype.card κ * windowMass z (g j) (2 * ξ / ϱ)) b := fun j =>
    indicator_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (step_difference_nonneg z _ (by positivity))) b
  by_cases hbInWindow : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := hbInWindow
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    refine dim_columnSpan_graded_loss_le hBasisCols C (fun i => le_trans ?_ (step_add_le_box_step_of_bounded (hy i) b))
      (fun i => (box_step_le_step_sub_of_bounded (hy i) b).trans ?_) fun k => ?_
    · rw [Filtration2.smul_step_of_ne_zero hRhoNeZero]
      refine z.anti ?_
      rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
    · rw [Filtration2.smul_step_of_ne_zero hRhoNeZero]
      refine z.anti ?_
      rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rcases hg k with e | e | e <;> rw [e]
      exacts [.inr le_top, .inl bot_le, (le_total _ _).imp (z.anti ·) (z.anti ·)]
  · rw [dim_columnSpan_graded_eq hBasisCols C fun j => steps_comparable_outside_window C hg hy hRhoNeZero j fun hj => hbInWindow ⟨j, hj⟩, sub_self]
    exact Finset.sum_nonneg fun j _ => nonneg j

theorem graded_integral_loss_le_window_sum (hm : M.mass2 = 1) (hBasisCols : HasStandardBasisColumns v) (hξ : 0 ≤ ξ) :
    integratedStepDimension v (fun i => ϱ • z ⊞₂ y i) 0 - integratedStepDimension v (fun i => C.gradedFiltration (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * windowMass z (g j) (2 * ξ / ϱ)) := by
  have int := integrable_centered_column_dim hm hBasisCols (fun i => ϱ • z ⊞₂ y i) 0
  have hIntGraded := integrable_centered_column_dim (C.pushforward2.mass2.trans hm) hBasisCols (fun i => C.gradedFiltration (ϱ • z ⊞₂ y i)) 0
  have hIntIndicator : ∀ j, Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => Fintype.card κ * windowMass z (g j) (2 * ξ / ϱ)) := fun j =>
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [integratedStepDimension, integratedStepDimension, ← integral_sub int hIntGraded]
  refine le_of_le_of_eq (integral_mono (int.sub hIntGraded) (integrable_finsetSum Finset.univ fun j _ => hIntIndicator j)
    fun b => ?_) ?_
  · refine (sub_sub_sub_cancel_right _ _ _).trans_le ?_
    simp only [Pi.zero_apply, sub_zero]
    exact columnSpan_dim_loss_le_window_sum C hg hy hRhoNeZero hBasisCols hξ b
  · rw [integral_finsetSum _ fun j _ => hIntIndicator j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring

omit hg hy hRhoNeZero [Fintype ρ] [DecidableEq ρ] in
theorem tendsto_window_sum_of_atomless (hAtomless : ∀ a, z.marginalMeasure {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * windowMass z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have radius : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / ϱ) atTop (𝓝 0) :=
    (NNReal.tendsto_coe_atTop.2 tendsto_id).const_div_atTop _
  simpa using tendsto_finsetSum Finset.univ fun j _ =>
    (((tendsto_window_mass_of_no_atom (hAtomless (g j))).comp radius).const_mul (Fintype.card κ : ℝ)).const_mul (2 * ξ)

end AuxiliaryTheory.ColumnSpanTheory2
