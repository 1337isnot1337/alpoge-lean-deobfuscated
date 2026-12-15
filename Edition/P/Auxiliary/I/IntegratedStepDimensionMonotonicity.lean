/- Reading edition
Bounds the integrated step dimension under translation by a filtration,
dimension-preserving maps and scaled zero-mean shifts, showing antitonicity in the scale
and an asymptotic comparison with graded filtrations.
-/

module
public import P.Auxiliary.I.IntegratedColumnDimension
import P.Auxiliary.R.RescaledFlagRefinementLoss
import P.Auxiliary.A.AdmissibleReparametrizationsOfFiltrations

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

private theorem dim_gradedMap_inf_eq (C : M.DescendingFlag) (S T : M.Sub Unit) (h : ∀ j, C.c j ≤ T ∨ T ≤ C.c j) :
    FiniteRankModel.size2 (C.gradedMap Unit S ⊓ C.gradedMap Unit T) = FiniteRankModel.size2 (S ⊓ T) := by
  refine Eq.trans ?_ (C.pushforward2.rank_split_eq Unit (S ⊓ T))
  show _ = FiniteRankModel.size2 (C.gradedMap Unit (S ⊓ T))
  rw [← inf_idem (C.gradedMap Unit (S ⊓ T)), C.rank_chain_inf_eq_sum, C.rank_chain_inf_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j.succ with l | l
  · rw [inf_idem, FiniteRankModel.quotient_inf_of_le _ (by rwa [SubmoduleModel.Sub.pow_unit])]
  have z : ∀ U ≤ T, FiniteRankModel.intervalMap (C.combined_span_mono j) Unit U = ⊥ := fun U hU =>
    le_bot_iff.1 (((FiniteRankModel.quotient_le_iff _).2 (inf_le_left.trans (le_sup_of_le_right
      (by rw [SubmoduleModel.Sub.pow_unit]; exact hU.trans l)))).trans (FiniteRankModel.interval_map_bot _ Unit).le)
  rw [z T le_rfl, z _ inf_le_right, inf_bot_eq, inf_bot_eq]
private theorem gram_gradedFiltration_eq (C : M.DescendingFlag) (x y : M.F) (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    pairing2 (C.gradedFiltration x) (C.gradedFiltration y) = pairing2 x y := by
  rw [Filtration2.inner_eq_integral_mul, Filtration2.inner_eq_integral_mul, Filtration2.jointMeasure_unique (C.gradedFiltration x) (C.gradedFiltration y) (μ := x.jointMeasure y) fun a b => by
    rw [Filtration2.jointMeasure_Ici_prod_Ici]; exact (dim_gradedMap_inf_eq C _ _ (h · b)).symm]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass2 = 1) (hWitness : HasStandardBasisColumns v)
include hm hWitness
theorem profileIntegral_add_left_le (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    integratedStepDimension v (fun i => z ⊞₂ y i) β ≤ integratedStepDimension v y β + Fintype.card ρ * z.mean2 := by
  rw [firstMoment_eq_columnSpanFiltration hm hWitness, firstMoment_eq_columnSpanFiltration hm hWitness, ← LimitTheory.firstMoment_powFiltration, add_comm, ← Filtration2.degree_box]
  exact Filtration2.firstMoment_mono2 (LimitTheory.columnSpan_box_step_le_box_step hWitness z y β)
theorem profileIntegral_toFiltration_le {M' : FiniteRankModel.{u} K} (d : FiniteRankModel.DimensionPreservingMap M M') (y : κ → M.F) (β : κ → ℝ) :
    integratedStepDimension v (fun i => d.toFiltration3 (y i)) β ≤ integratedStepDimension v y β := by
  refine integral_mono (integrable_centered_column_dim (d.mass2.trans hm) hWitness _ β) (integrable_centered_column_dim hm hWitness y β) fun b => ?_
  simp only [normalizedStepDimension, FiniteRankModel.DimensionPreservingMap.toFiltration_step]
  exact sub_le_sub_right (LimitTheory.dim_columnSpan_map_le d _) _
private theorem integratedStepDimension_smul_add_le {z : M.F} (hz : z.mean2 = 0) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    integratedStepDimension v (fun i => ϱ • z ⊞₂ y i) β ≤ integratedStepDimension v y β := by
  simpa only [Filtration2.degree_smul, hz, mul_zero, add_zero] using profileIntegral_add_left_le hm hWitness (ϱ • z) y β
theorem antitone_profileIntegral_scaled_add {z : M.F} (hz : z.mean2 = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => integratedStepDimension v (fun i => ϱ • z ⊞₂ y i) β := fun ϱ rhoPrime h => by
  have e : ∀ i, rhoPrime • z ⊞₂ y i = (rhoPrime - ϱ) • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [box_comm _ (ϱ • z ⊞₂ y i), box_comm (ϱ • z), Filtration2.box_smul_add, add_tsub_cancel_of_le h, box_comm]
  simpa only [← e] using integratedStepDimension_smul_add_le hm hWitness hz (fun i => ϱ • z ⊞₂ y i) β (rhoPrime - ϱ)
theorem eventually_scaled_le_graded {z : M.F} (hz : z.mean2 = 0) (hInPolar : ∀ a, z.extendedGroupLaw {a} = 0) (C : M.DescendingFlag)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      integratedStepDimension v (fun i => ϱ • z ⊞₂ y i) β ≤ integratedStepDimension v (fun i => C.gradedFiltration (y i)) β + ε := by
  have hm' : C.inducedMap.mass2 = 1 := C.pushforward2.mass2.trans hm
  suffices h : ∀ (w : κ → M.F), ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      integratedStepDimension v (fun i => ϱ • z ⊞₂ w i) 0 ≤ integratedStepDimension v (fun i => C.gradedFiltration (w i)) 0 + ε by
    intro ε hε
    filter_upwards [h (fun i => (y i).translate2 (β i)) ε hε] with ϱ hGammaLe10
    rw [column_integral_eq_translate hm hWitness, column_integral_eq_translate hm' hWitness]
    simp only [box_comm (ϱ • z), ← Filtration2.box_translate_left] at hGammaLe10 ⊢
    exact hGammaLe10
  intro w ε hε
  have : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a := fun j => by
    simpa only [exists_or, exists_const] using hC j
  choose g hg using this
  have hd : Tendsto (fun A : ℝ≥0 => ∑ i, dist ((w i).truncate2 A) (w i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => (Filtration2.tendsto_truncate (w i)).dist (tendsto_const_nhds (x := w i))
  obtain ⟨A, hA⟩ := ((tendsto_order.1 hd).2 (ε / 3) (by positivity)).exists
  filter_upwards [eventually_ne_atTop 0,
    (tendsto_order.1 (LimitTheory.tendsto_window_sum_of_atomless C (g := g) (ξ := A) (κ := κ) hInPolar)).2 (ε / 3) (by positivity)]
    with ϱ hGammaLe10 hl
  have cmp : ∀ j a, C.c j ≤ (ϱ • z).step a ∨ (ϱ • z).step a ≤ C.c j := fun j a => by
    rw [Filtration2.smul_step_of_ne_zero hGammaLe10]
    rcases hg j with h | h | h <;> rw [h]
    exacts [.inr le_top, .inl bot_le, (le_total (g j) (a / ϱ)).symm.imp (z.anti ·) (z.anti ·)]
  have e : ∀ u, C.gradedFiltration (ϱ • z ⊞₂ u) = ϱ • C.gradedFiltration z ⊞₂ C.gradedFiltration u := fun u => by
    rw [← C.induced_eq_graded_filtration, C.pushforward2.transfer_add_of_inner_eq (by rw [inner_comm, C.induced_eq_graded_filtration, C.induced_eq_graded_filtration, gram_gradedFiltration_eq C u _ cmp, inner_comm]),
      C.pushforward2.transfer_smul]; rfl
  have hApplyZ := integratedStepDimension_smul_add_le hm' hWitness (z := C.gradedFiltration z) ((C.pushforward2.transfer_preserves_degree z).trans hz)
    (fun i => C.gradedFiltration ((w i).truncate2 A)) 0 ϱ
  simp only [← e] at hApplyZ
  have e1 := (abs_column_integral_sub_le_sum_dist hm hWitness (fun i => ϱ • z ⊞₂ w i) (fun i => ϱ • z ⊞₂ (w i).truncate2 A) 0).trans
    (Finset.sum_le_sum fun i _ => (dist_box_eq_of_compatible _ _ _ _).trans (by rw [dist_self, zero_add, dist_comm]))
  have e2 := (abs_column_integral_sub_le_sum_dist hm' hWitness (fun i => C.gradedFiltration ((w i).truncate2 A)) (fun i => C.gradedFiltration (w i)) 0).trans
    (Finset.sum_le_sum fun i _ => (C.pushforward2.lipschitz_one_transfer.dist_le_mul _ _).trans (by rw [NNReal.coe_one, one_mul]))
  linarith [abs_le.1 e1, abs_le.1 e2, hApplyZ,
    LimitTheory.graded_integral_loss_le_window_sum C hg (fun i => Filtration2.truncate_supportedIn (w i) A) hGammaLe10 hm hWitness A.coe_nonneg]
end

end AuxiliaryTheory
