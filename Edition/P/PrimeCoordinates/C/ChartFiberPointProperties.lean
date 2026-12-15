/- Reading edition
Records properties of fiber points from chart data with injective labels, such as
nonnegative degree, first moment equal to summed values, full and empty steps, and
distance bounds when one input changes.
-/

module

public import P.PrimeCoordinates.S.ShearChartsAndGenericFiberPoints
public import P.PrimeCoordinates.B.BoundedFiltrationNormEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling
open MetricCone

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem pointToModel_ne_zero (s : K) : ((s, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

theorem saturatedFamily_degree_nonneg (𝔟 : LocalModels.SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : 0 ≤ 𝔟.degree4 := 𝔟.degree_nonneg

theorem saturatedFiltration_degree_nonneg (c : LocalModels.SaturatedFiltration M) : 0 ≤ c.degree4 := c.degree_nonneg

theorem isIntegerStep_zero : LocalModels.IsIntegerStep (0 : M.F) 0 := LocalModels.IsIntegerStep.topPath

variable [Infinite K] (hM : M.mass2 = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c)
  (U : Fin k → M.Sub Unit)

theorem filtration_score_and_fiber_identities (D : LocalModels.Data2 M k) : D.filtrationScore (D.h hM) = (D.h hM).genericInner (D.h hM) ∧ ∀ p ≠ 0,
    LocalModels.IsIntegerStep ((D.h hM).eval2 p) D.degree2 ∧ ((D.h hM).eval2 p).mean2 = ∑ v, (D.z v).mean2 ∧
      norm2 ((D.h hM).eval2 p) ^ 2 = (D.h hM).genericInner (D.h hM) :=
  ⟨D.filtrationScore_supportFiltration, fun _ hp => ⟨D.supportFiltration_eval_boundedBy hp, D.supportFiltration_degree_eq_sum hp, (D.supportFiltration.generic_self_eq_fiber_norm_sq hp).symm⟩⟩

abbrev inducedGrading : LocalModels.SaturatedFiltration M := (chartData3 c hc U).h hM

theorem chart_fiber_firstMoment (s : K) : ((inducedGrading hM hc U).eval2 (s, 1)).mean2 = ∑ v, val (U v) := by
  exact ((filtration_score_and_fiber_identities hM (chartData3 c hc U)).2 _ (pointToModel_ne_zero s)).2.1.trans
    (by simp [chartData3, Filtration2.degree_indicator])

theorem chart_fiber_norm_sq (s : K) :
    norm2 ((inducedGrading hM hc U).eval2 (s, 1)) ^ 2 = (inducedGrading hM hc U).genericInner (inducedGrading hM hc U) :=
  ((filtration_score_and_fiber_identities hM _).2 _ (pointToModel_ne_zero s)).2.2

theorem chart_fiber_step_zero (s : K) : ((inducedGrading hM hc U).eval2 (s, 1)).step 0 = ⊤ := by
  let E := chartData3 c hc fun _ => (⊥ : M.Sub Unit)
  let E₀ := chartData3 (c ∘ Fin.castLE k.zero_le) (hc.comp (Fin.castLE_injective _))
    fun _ => (⊥ : M.Sub Unit)
  have zero : E.supportFiltration.eval2 (s, 1) = 0 := by
    have := LocalModels.support_genericFiber_reindex_translate E₀ E (Fin.castLEEmb k.zero_le) 0 (fun v => v.elim0) (fun v => v.elim0)
      (fun _ _ => Filtration2.indicator_bot) (s, 1) 1 one_ne_zero
    simpa [LocalModels.supportFiltration_eval_zero E₀ _ (pointToModel_ne_zero s)] using this
  have le : (E.supportFiltration.eval2 (s, 1)).step 0 ≤ ((inducedGrading hM hc U).eval2 (s, 1)).step 0 :=
    LocalModels.SaturatedFamily.eval_mono (LocalModels.support_step_mono E (chartData3 c hc U) rfl (fun v a => by
      simp only [E, chartData3, Filtration2.step_indicator]; split_ifs <;> simp) 0) (s, 1)
  rw [zero, Filtration2.zero_step] at le
  exact top_le_iff.1 (by simpa using le)

theorem chart_fiber_step_eq_bot_of_card_lt (s : K) {a : ℝ} (ha : (k : ℝ) < a) :
    ((inducedGrading hM hc U).eval2 (s, 1)).step a = ⊥ := by
  have hI := (chartData3 c hc U).supportFiltration_eval_boundedBy (pointToModel_ne_zero s)
  have hR : (chartData3 c hc U).degree2 = k := by simp [LocalModels.Data2.degree2, chartData3]
  rw [hR] at hI
  have hk : (k : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [hI.1 a]
  exact eq_bot_iff.2 ((Filtration2.anti _ (by exact_mod_cast hk)).trans hI.2.2.le)

theorem chart_fiber_norm_sq_add_degree_le (s : K) : norm2 ((inducedGrading hM hc U).eval2 (s, 1)) ^ 2 + (inducedGrading hM hc U).degree4 ≤
    ∑ v, pairing2 (Filtration2.indicator2 (U v)) ((inducedGrading hM hc U).eval2 (c v, 1)) := by
  have hCombineSumEq : (inducedGrading hM hc U).genericInner (inducedGrading hM hc U) = ∑ v, (inducedGrading hM hc U).truncatedLocalPairing
      (LocalModels.chartMatrix (c v : OnePoint K)) (Filtration2.indicator2 (U v)) 1 - (inducedGrading hM hc U).degree4 :=
    (chartData3 c hc U).filtrationScore_supportFiltration.symm
  have node : ∀ v, (inducedGrading hM hc U).truncatedLocalPairing (LocalModels.chartMatrix (c v : OnePoint K)) (Filtration2.indicator2 (U v)) 1 ≤
      pairing2 (Filtration2.indicator2 (U v)) ((inducedGrading hM hc U).eval2 (c v, 1)) := fun v => by
    simpa [chartMatrix_coe] using
      (LocalModels.truncated_local_pairing_bounds (det_chart_matrix (c v)) (inducedGrading hM hc U) _ 1 (isIntegerStep_indicator (U v))).2
  linarith [chart_fiber_norm_sq hM hc U s,
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => node v]

theorem dist_chart_fiber_update_bot_le_one (v : Fin k) (s : K) :
    dist ((inducedGrading hM hc U).eval2 (s, 1)) ((inducedGrading hM hc (Function.update U v ⊥)).eval2 (s, 1)) ≤ 1 := by
  refine (LocalModels.dist_supportFiltration_eval_le (chartData3 c hc U) (chartData3 c hc (Function.update U v ⊥)) rfl _
    (pointToModel_ne_zero s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [chartData3, Function.update_of_ne hw])
    (by simp)]
  simp only [chartData3, Function.update_self]
  have sq : dist (Filtration2.indicator2 (U v)) (Filtration2.indicator2 ⊥) ^ 2 ≤ 1 := by
    rw [dist_sq_eq_norm_sq_sub_inner, Filtration2.norm_indicator_sq, Filtration2.norm_indicator_sq, Filtration2.inner_indicator_indicator, inf_bot_eq, CompleteValuedLattice.val_bot, ← hM]
    have hValULeM : val (U v) ≤ M.mass2 := Filtration2.val_le_total (U v)
    linarith
  nlinarith [dist_nonneg (x := Filtration2.indicator2 (U v)) (y := Filtration2.indicator2 ⊥)]

theorem chart_fiber_update_bot_eq_erase {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c)
    (U : Fin (k + 1) → M.Sub Unit) (v : Fin (k + 1)) (s : K) :
    (inducedGrading hM hc (Function.update U v ⊥)).eval2 (s, 1) =
      (inducedGrading hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).eval2 (s, 1) := by
  have := LocalModels.support_genericFiber_reindex_translate (chartData3 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (chartData3 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun _ => ⟨1, by simp [chartData3]⟩)
    (fun w => by simp [chartData3]) (fun w hw => ?_)
    (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by_contra fun h => hw (Fin.exists_succAbove_eq h)
    simp [chartData3, Filtration2.indicator_bot]

theorem dist_chart_fibers_le_two_of_agree_off {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit)
    (v : Fin k) (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((inducedGrading hM hc U).eval2 (s, 1)) ((inducedGrading hM hc' U').eval2 (s, 1)) ≤ 2 := by
  cases k with
  | zero => exact v.elim0
  | succ n =>
    have hUpdateFiberEq : (inducedGrading hM hc (Function.update U v ⊥)).eval2 (s, 1) =
        (inducedGrading hM hc' (Function.update U' v ⊥)).eval2 (s, 1) := by
      rw [chart_fiber_update_bot_eq_erase, chart_fiber_update_bot_eq_erase]
      congr 2 <;> funext w
      exacts [(h _ (v.succAbove_ne w)).1, (h _ (v.succAbove_ne w)).2]
    have hUpdateFiberDist : dist ((inducedGrading hM hc (Function.update U v ⊥)).eval2 (s, 1)) ((inducedGrading hM hc' U').eval2 (s, 1))
        ≤ 1 := by
      rw [hUpdateFiberEq, dist_comm]
      exact dist_chart_fiber_update_bot_le_one hM hc' U' v s
    exact (dist_triangle _ _ _).trans (by linarith [dist_chart_fiber_update_bot_le_one hM hc U v s])

end AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling
