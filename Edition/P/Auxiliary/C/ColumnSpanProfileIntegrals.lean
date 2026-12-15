/- Reading edition
Defines the column span dimension profile at a shifted level, proves it is antitone and
continuous where steps are, and expresses its interval integrals via integrated step
dimensions after adjoining identity columns.
-/

module
public import P.Auxiliary.C.ColumnSpanFiltration

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.ColumnSpan
universe u

theorem tendsto_zero_of_interval_integrals {I : Type*} {l : Filter I} {g : I → ℝ → ℝ} {G : ℝ → ℝ} (hg : ∀ i, Antitone (g i))
    (hG : Antitone G) (cont : ContinuousAt G 0)
    (h : ∀ a b, Tendsto (fun i => ∫ t in a..b, g i t) l (𝓝 (∫ t in a..b, G t))) :
    Tendsto (fun i => g i 0) l (𝓝 (G 0)) := by
  refine tendsto_order.2 ⟨fun w hw => ?_, fun u hu => ?_⟩
  ·
    obtain ⟨δ, hGδ, hδ : 0 < δ⟩ := ((cont.eventually (lt_mem_nhds hw)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
    have lo := intervalIntegral.integral_mono_on (μ := volume) hδ.le intervalIntegrable_const hG.intervalIntegrable
      fun t ht => hG ht.2
    filter_upwards [(h 0 δ).eventually (lt_mem_nhds ((mul_lt_mul_of_pos_left hGδ hδ).trans_le (by simpa using lo)))]
      with i hi
    have := intervalIntegral.integral_mono_on (μ := volume) hδ.le (hg i).intervalIntegrable intervalIntegrable_const
      fun t ht => hg i ht.1
    exact lt_of_mul_lt_mul_left (hi.trans_le (by simpa using this)) hδ.le
  ·
    obtain ⟨δ, hGδ, hδ : δ < 0⟩ := ((cont.eventually (gt_mem_nhds hu)).filter_mono
      (nhdsWithin_le_nhds (s := Iio 0))).and self_mem_nhdsWithin |>.exists
    have up := intervalIntegral.integral_mono_on (μ := volume) hδ.le hG.intervalIntegrable intervalIntegrable_const
      fun t ht => hG ht.1
    filter_upwards [(h δ 0).eventually (gt_mem_nhds ((by simpa using up : _ ≤ -δ * G δ).trans_lt
      (mul_lt_mul_of_pos_left hGδ (neg_pos.2 hδ))))] with i hi
    have := intervalIntegral.integral_mono_on (μ := volume) hδ.le intervalIntegrable_const (hg i).intervalIntegrable
      fun t ht => hg i ht.2
    exact lt_of_mul_lt_mul_left ((by simpa using this : -δ * g i 0 ≤ _).trans_lt hi) (neg_pos.2 hδ).le

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def columnSpanProfile (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  FiniteRankModel.size2 (columnSpan v fun i => (y i).step (b - β i))

omit [Fintype κ] in
theorem columnSpanProfile_antitone (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (columnSpanProfile v y β) := fun _ _ h =>
  dim_mono (columnSpan_mono v fun i => (y i).anti (sub_le_sub_right h _))

theorem continuousAt_columnSpanProfile (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) {b : ℝ}
    (h : ∀ i, ContinuousAt (fun c => val ((y i).step c)) (b - β i)) : ContinuousAt (columnSpanProfile v y β) b := by
  have key : ∀ c, |columnSpanProfile v y β c - columnSpanProfile v y β b| ≤ ∑ i, |val ((y i).step (c - β i)) - val ((y i).step (b - β i))| := by
    intro c
    rcases le_total c b with hc | hc
    · rw [abs_of_nonneg (sub_nonneg.2 (columnSpanProfile_antitone v y β hc))]
      exact (dim_columnSpan_sub_le_sum_sub v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
        (Finset.sum_le_sum fun i _ => le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.2 (columnSpanProfile_antitone v y β hc)), neg_sub]
      exact (dim_columnSpan_sub_le_sum_sub v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
        (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_sub_comm _ _).le)
  have lim := tendsto_finsetSum Finset.univ fun i _ =>
    (((h i).tendsto.comp ((continuous_sub_right (β i)).tendsto b)).sub_const (val ((y i).step (b - β i)))).abs
  simp only [sub_self, abs_zero, Finset.sum_const_zero] at lim
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun c => (Real.norm_eq_abs _).trans_le (key c)) lim

variable [DecidableEq ρ]

omit [Fintype ρ] [Fintype κ] in
theorem fromCols_one_has_basis_columns (v : Matrix ρ κ ℤ) : HasStandardBasisColumns (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) := fun j =>
  ⟨.inr j, fun j' => by rw [Matrix.fromCols_apply_inr, Matrix.one_apply]⟩

omit [Fintype κ] in
theorem columnSpanProfile_fromCols_one (hm : M.mass2 = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (φ b : ℝ) : columnSpanProfile (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ) b =
      if b ≤ φ then (Fintype.card ρ : ℝ) else columnSpanProfile v (fun i => y (.inl i)) β b := by
  simp only [columnSpanProfile, columnSpan_fromCols2, Sum.elim_inl, Sum.elim_inr, hy, Filtration2.zero_step, sub_nonpos]
  split_ifs with h
  · rw [columnSpan_eq_top_of_basis_columns (U := fun _ => ⊤) fun j => ⟨j, rfl, fun j' => Matrix.one_apply⟩, sup_top_eq,
      FiniteRankModel.dim_top, hm, mul_one]
  · rw [show columnSpan (M := M) (1 : Matrix ρ ρ ℤ) (fun _ => ⊥) = ⊥ from columnSpan_bot _, sup_bot_eq]

theorem integral_columnSpanProfile (hm : M.mass2 = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (a b : ℝ) : ∫ t in a..b, columnSpanProfile v (fun i => y (.inl i)) β t = (b - a) * Fintype.card ρ -
      (integratedStepDimension (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) -
        integratedStepDimension (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a)) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (le_of_not_ge hab)]; ring
  have int : ∀ φ, Integrable (normalizedStepDimension (Matrix.fromCols v 1) y (Sum.elim β fun _ => φ)) := fun φ => by
    rw [integrand_eq_dim_sub_rank hm (fromCols_one_has_basis_columns v)]; exact Filtration2.integrable_val_step_sub _
  have e : ∀ t, normalizedStepDimension (Matrix.fromCols v 1) y (Sum.elim β fun _ => b) t - normalizedStepDimension (Matrix.fromCols v 1) y
      (Sum.elim β fun _ => a) t = (Ioc a b).indicator (fun t => Fintype.card ρ - columnSpanProfile v (fun i => y (.inl i)) β t) t := by
    intro t
    show columnSpanProfile _ y _ t - _ - (columnSpanProfile _ y _ t - _) = _
    rw [columnSpanProfile_fromCols_one hm v hy, columnSpanProfile_fromCols_one hm v hy]
    rcases le_or_gt t a with hTa | hTa
    · rw [ite_eq_left hTa, ite_eq_left (hTa.trans hab), indicator_of_notMem fun h => h.1.not_ge hTa]; ring
    rcases le_or_gt t b with hTb | hTb
    · rw [ite_eq_right hTa.not_ge, ite_eq_left hTb, indicator_of_mem (show t ∈ Ioc a b from ⟨hTa, hTb⟩)]; ring
    · rw [ite_eq_right hTa.not_ge, ite_eq_right hTb.not_ge, indicator_of_notMem fun h => h.2.not_gt hTb]; ring
  rw [integratedStepDimension, integratedStepDimension, ← integral_sub (int b) (int a), integral_congr_ae (.of_forall e), integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_sub intervalIntegrable_const
    (columnSpanProfile_antitone _ _ _).intervalIntegrable, intervalIntegral.integral_const, smul_eq_mul]
  ring

end AuxiliaryTheory.ColumnSpan
