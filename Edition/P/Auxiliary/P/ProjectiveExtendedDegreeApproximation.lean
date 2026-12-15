/- Reading edition
Identifies extended degree with a filtration defect, proves lower semicontinuity, and
approximates finite degree projective filtrations by finite range filtrations without
increasing degree.
-/

module

public import P.Auxiliary.P.ProjectiveFiltrationDegreeAndEvaluation
public import P.Auxiliary.F.FiltrationGramIntegralLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ValuedLattice
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace GrowthApproximation

def negativeDegree (x : ApproximableFamily Λ M) : EReal := -(x.degree4 : EReal)

theorem degree_top : ApproximableFamily.degree4 (⊤ : ApproximableFamily Λ M) = 0 := ApproximableFamily.const_top (Λ := Λ) (M := M) ▸ ApproximableFamily.energy_basic_eq_zero ⊤
theorem degree_bot : ApproximableFamily.degree4 (⊥ : ApproximableFamily Λ M) = 0 := ApproximableFamily.const_bot (Λ := Λ) (M := M) ▸ ApproximableFamily.energy_basic_eq_zero ⊥

omit [Infinite K] in
private theorem le_negativeDegree_iff {x : ApproximableFamily Λ M} {c : EReal} : c ≤ negativeDegree x ↔ c ≤ 0 ∧ x.degree4 ≤ (-c).toENNReal := by
  rw [negativeDegree, EReal.le_neg]
  refine ⟨fun h => ⟨EReal.neg_le_neg_iff.1 ?_, ?_⟩, fun h => ?_⟩
  · simpa using (EReal.coe_ennreal_nonneg _).trans h
  · simpa using EReal.toENNReal_le_toENNReal h
  · rw [← EReal.coe_toENNReal (x := -c) (by simpa using EReal.neg_le_neg_iff.2 h.1)]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h.2

theorem negativeDegree_satisfies_degree_axioms : Filtration2.DegreeAxioms (negativeDegree : ApproximableFamily Λ M → EReal) where
  bot := by simp [negativeDegree, degree_bot]
  top := by simp [negativeDegree, degree_top]
  ne_top x := by simp [negativeDegree]
  sup x y := by
    have neg : ∀ a b : ℝ≥0∞, -(a : EReal) + -(b : EReal) = -((a + b : ℝ≥0∞) : EReal) := fun a b => by
      rw [EReal.coe_ennreal_add, EReal.neg_add (by simp) (by simp), sub_eq_add_neg]
    rw [negativeDegree, negativeDegree, negativeDegree, negativeDegree, neg, neg, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact ApproximableFamily.energy_sup_add_inf_le x y
  upperSemicontinuous2 := by
    let := ValuedLattice.toMetricSpace2 (L := ApproximableFamily Λ M)
    refine upperSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
    exact le_negativeDegree_iff.2 ⟨(le_negativeDegree_iff.1 (hx 0)).1, ApproximableFamily.energy_le_of_tendsto x y _ (tendsto_iff_dist_tendsto_zero.1 lim)
      fun i => (le_negativeDegree_iff.1 (hx i)).2⟩

theorem supportFiltration_supports_score : Filtration2.IsSupportingFiltration (negativeDegree : ApproximableFamily Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [negativeDegree, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [Filtration2.zero_step]
  split_ifs <;> simp [negativeDegree, degree_top, degree_bot]

theorem defect_eq_extendedDegree (ξ : ProjectiveFiltration Λ M) : Filtration2.sectionMassDefect negativeDegree 0 ξ = ξ.extendedDegree := by
  simp [Filtration2.sectionMassDefect, ProjectiveFiltration.extendedDegree, negativeDegree, sub_eq_add_neg]

theorem lowerSemicontinuous_extendedDegree : LowerSemicontinuous (ProjectiveFiltration.extendedDegree : ProjectiveFiltration Λ M → ℝ≥0∞) :=
  funext (defect_eq_extendedDegree (Λ := Λ) (M := M)) ▸ supportFiltration_supports_score.lowerSemicontinuous_integratedDefect negativeDegree_satisfies_degree_axioms

theorem step_degree_ne_top_of_finite_range {ξ : ProjectiveFiltration Λ M} (fin : (range ξ.step).Finite) (h : ξ.HasFiniteDegree2) (a : ℝ) : (ξ.step a).degree4 ≠ ∞ := by
  obtain ⟨b, hb, e⟩ := Filtration2.exists_lt_step_eq fin a
  refine fun top => h (top_le_iff.1 (le_trans ?_ (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [← top, le_antisymm (ξ.anti hc.1 |>.trans e.le) (ξ.anti hc.2)]]
  simp [hb]

theorem extendedDegree_eq_ofReal_integral2 {ξ : ProjectiveFiltration Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).degree4 ≠ ∞) :
    ξ.extendedDegree = ENNReal.ofReal (∫ a, (ξ.step a).degree4.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (Filtration2.integrable_step_of_finite_range fin (fun S => S.degree4.toReal) (by simp [degree_bot]) (by simp [degree_top]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h _), ProjectiveFiltration.extendedDegree]

theorem exists_finite_approx_degree_le {ξ : ProjectiveFiltration Λ M} (h : ξ.HasFiniteDegree2) {ε : ℝ} (hε : 0 < ε) : ∃ y : ProjectiveFiltration Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).degree4 ≠ ∞) ∧ dist ξ y < ε ∧ y.degree4 ≤ ξ.degree4 := by
  obtain ⟨y, fin, -, controlled_approx_of_same_point, le⟩ := supportFiltration_supports_score.exists_finite_steps_defect_le negativeDegree_satisfies_degree_axioms ξ hε
  rw [defect_eq_extendedDegree, defect_eq_extendedDegree] at le
  exact ⟨y, fin, step_degree_ne_top_of_finite_range fin (ne_top_of_le_ne_top h le), controlled_approx_of_same_point, ENNReal.toReal_mono h le⟩

theorem exists_finite_range_approx_cost_le (ξ : ProjectiveFiltration Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : ProjectiveFiltration Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).degree4 ≠ ∞) ∧ dist ξ y < ε := by
  have dense := Filtration2.dense_finite_valued (𝒟 := {x : ApproximableFamily Λ M | x.degree4 ≠ ∞}) (by simp [degree_top]) (by simp [degree_bot])
    (fun x hx y hy => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (le_self_add.trans (ApproximableFamily.energy_sup_add_inf_le x y)))
    fun x δ hδ => by
      obtain ⟨f, 𝔟, h, controlled_approx_of_same_point⟩ := x.2 _ (half_pos hδ)
      exact ⟨ApproximableFamily.gen Λ f 𝔟 h, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ApproximableFamily.energy_gen_le f 𝔟 h),
        ((ApproximableFamily.dist_le_iff_forall x (ApproximableFamily.gen Λ f 𝔟 h) _).2 controlled_approx_of_same_point).trans_lt (half_lt_self hδ)⟩
  obtain ⟨y, hy, controlled_approx_of_same_point⟩ := Metric.mem_closure_iff.1 (dense ξ) ε hε
  exact ⟨y, hy.1, hy.2, controlled_approx_of_same_point⟩

end GrowthApproximation
end LocalModels
end AuxiliaryTheory
