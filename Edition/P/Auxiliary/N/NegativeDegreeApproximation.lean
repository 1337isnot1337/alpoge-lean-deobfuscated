/- Reading edition
Defines negative degree on approximable families, verifies degree axioms and support
conditions, shows extended degree is lower semicontinuous, and approximates finite-degree
filtrations by finitely stepped ones of no larger degree.
-/

module
public import P.Auxiliary.P.ProjectiveFiltrationOperations
public import P.Auxiliary.F.FiltrationIntegralLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ValuedLattice
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace StepIntegrability

def negativeDegree (x : ApproximableFamily Λ M) : EReal := -(x.degree4 : EReal)

theorem degree_top : ApproximableFamily.degree4 (⊤ : ApproximableFamily Λ M) = 0 := by
  simpa [ApproximableFamily.const_top] using ApproximableFamily.energy_basic_eq_zero (Λ := Λ) (⊤ : M.Sub Unit)
theorem degree_bot : ApproximableFamily.degree4 (⊥ : ApproximableFamily Λ M) = 0 := by
  simpa [ApproximableFamily.const_bot] using ApproximableFamily.energy_basic_eq_zero (Λ := Λ) (⊥ : M.Sub Unit)

theorem negative_degree_axioms : Filtration2.DegreeAxioms (negativeDegree : ApproximableFamily Λ M → EReal) := by
  refine ⟨by simp [negativeDegree, degree_bot], by simp [negativeDegree, degree_top], fun x => by simp [negativeDegree],
    fun x y => ?_, ?_⟩
  · simp only [negativeDegree]
    rcases eq_or_ne x.degree4 ∞ with hx | hx
    · simp [hx]
    rcases eq_or_ne y.degree4 ∞ with hy | hy
    · simp [hy]
    have hApproxPair := ApproximableFamily.energy_sup_add_inf_le x y
    have fin := ENNReal.add_ne_top.2 ⟨hx, hy⟩
    have hs : (x ⊔ y).degree4 ≠ ∞ := ne_top_of_le_ne_top fin (le_self_add.trans hApproxPair)
    have hi : (x ⊓ y).degree4 ≠ ∞ := ne_top_of_le_ne_top fin (le_add_self.trans hApproxPair)
    have r := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hs, hi⟩) fin).2 hApproxPair
    rw [ENNReal.toReal_add hs hi, ENNReal.toReal_add hx hy] at r
    rw [← EReal.coe_ennreal_toReal hx, ← EReal.coe_ennreal_toReal hy, ← EReal.coe_ennreal_toReal hs,
      ← EReal.coe_ennreal_toReal hi]
    exact_mod_cast (by linarith :
      -(x.degree4.toReal) + -(y.degree4.toReal) ≤ -((x ⊔ y).degree4.toReal) + -((x ⊓ y).degree4.toReal))
  · let _ := ValuedLattice.metricSpace2 (L := ApproximableFamily Λ M)
    have hLowerSemicontinuous : LowerSemicontinuous (ApproximableFamily.degree4 : ApproximableFamily Λ M → ℝ≥0∞) := fun x c hc => by
      by_contra hNonzero
      obtain ⟨u, hu, hle⟩ := frequently_iff_seq_forall.1 (not_eventually.1 hNonzero)
      exact (not_le.2 hc)
        (ApproximableFamily.energy_le_of_tendsto u x c (tendsto_iff_dist_tendsto_zero.1 hu) fun i => not_lt.1 (hle i))
    exact (continuous_neg.comp continuous_coe_ennreal_ereal).comp_lowerSemicontinuous_antitone hLowerSemicontinuous
      fun a b h => EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)

theorem supportFiltration_supports_score : Filtration2.IsSupportingFiltration (negativeDegree : ApproximableFamily Λ M → EReal) 0 := by
  refine ⟨fun S => by simp [negativeDegree, EReal.coe_ennreal_nonneg], fun a => ?_⟩
  rw [Filtration2.zero_step]
  split_ifs <;> simp [negativeDegree, degree_top, degree_bot]

theorem defect_eq_extendedDegree (ξ : ProjectiveFiltration Λ M) : Filtration2.sectionMassDefect negativeDegree 0 ξ = ξ.extendedDegree := by
  simp [Filtration2.sectionMassDefect, ProjectiveFiltration.extendedDegree, negativeDegree]

theorem lowerSemicontinuous_extendedDegree : LowerSemicontinuous (ProjectiveFiltration.extendedDegree : ProjectiveFiltration Λ M → ℝ≥0∞) := by
  have e : Filtration2.sectionMassDefect (negativeDegree (Λ := Λ) (M := M)) 0 = ProjectiveFiltration.extendedDegree := funext defect_eq_extendedDegree
  exact e ▸ supportFiltration_supports_score.lowerSemicontinuous_integratedDefect negative_degree_axioms

theorem step_degree_ne_top_of_finite_range {ξ : ProjectiveFiltration Λ M} (fin : (range ξ.step).Finite) (h : ξ.HasFiniteDegree2) (a : ℝ) : (ξ.step a).degree4 ≠ ∞ := by
  intro ha
  obtain ⟨b, hb, e⟩ := Filtration2.exists_lt_step_eq fin a
  refine h (top_unique ((le_of_eq ?_).trans (setLIntegral_le_lintegral (Icc b a) _)))
  rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => ∞) fun c hc => by
    rw [le_antisymm (e ▸ ξ.anti hc.1) (ξ.anti hc.2), ha]]
  rw [setLIntegral_const, Real.volume_Icc,
    ENNReal.top_mul (ENNReal.ofReal_pos.2 (sub_pos.2 hb)).ne']

theorem extendedDegree_eq_ofReal_integral2 {ξ : ProjectiveFiltration Λ M} (fin : (range ξ.step).Finite) (h : ∀ a, (ξ.step a).degree4 ≠ ∞) :
    ξ.extendedDegree = ENNReal.ofReal (∫ a, (ξ.step a).degree4.toReal) := by
  have int : Integrable fun a => (ξ.step a).degree4.toReal :=
    Filtration2.integrable_step_of_finite_range fin (fun S => S.degree4.toReal) (by simp [degree_bot]) (by simp [degree_top])
  rw [ProjectiveFiltration.extendedDegree, ofReal_integral_eq_lintegral_ofReal int (.of_forall fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a => (ENNReal.ofReal_toReal (h a)).symm

theorem exists_finite_approx_degree_le {ξ : ProjectiveFiltration Λ M} (h : ξ.HasFiniteDegree2) {ε : ℝ} (hε : 0 < ε) : ∃ y : ProjectiveFiltration Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).degree4 ≠ ∞) ∧ dist ξ y < ε ∧ y.degree4 ≤ ξ.degree4 := by
  obtain ⟨y, fin, -, controlled_approx_of_same_point, le⟩ := supportFiltration_supports_score.exists_finite_steps_defect_le negative_degree_axioms ξ hε
  rw [defect_eq_extendedDegree, defect_eq_extendedDegree] at le
  exact ⟨y, fin, step_degree_ne_top_of_finite_range fin (ne_top_of_le_ne_top h le), controlled_approx_of_same_point, ENNReal.toReal_mono h le⟩

theorem exists_finite_range_approx_cost_le (ξ : ProjectiveFiltration Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ y : ProjectiveFiltration Λ M,
    (range y.step).Finite ∧ (∀ a, (y.step a).degree4 ≠ ∞) ∧ dist ξ y < ε := by
  have sup : ∀ a b : ApproximableFamily Λ M, a.degree4 ≠ ∞ → b.degree4 ≠ ∞ → (a ⊔ b).degree4 ≠ ∞ := fun a b ha hb =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, hb⟩) (le_self_add.trans (ApproximableFamily.energy_sup_add_inf_le a b))
  have controlled_approx_of_same_point : ∀ x : ApproximableFamily Λ M, ∀ δ > 0, ∃ b : ApproximableFamily Λ M, b.degree4 ≠ ∞ ∧ ValuedLattice.dist2 x b < δ := fun x δ hδ => by
    obtain ⟨f, 𝔟, hb, controlled_approx_of_same_point⟩ := x.2 (δ / 2) (half_pos hδ)
    refine ⟨ApproximableFamily.gen Λ f 𝔟 hb, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ApproximableFamily.energy_gen_le f 𝔟 hb), ?_⟩
    exact ((ApproximableFamily.dist_le_iff_forall x (ApproximableFamily.gen Λ f 𝔟 hb) (δ / 2)).2 controlled_approx_of_same_point).trans_lt (half_lt_self hδ)
  have top : (⊤ : ApproximableFamily Λ M).degree4 ≠ ∞ := by simp [degree_top]
  have bot : (⊥ : ApproximableFamily Λ M).degree4 ≠ ∞ := by simp [degree_bot]
  have dense := Filtration2.dense_finite_valued (𝒟 := {x : ApproximableFamily Λ M | x.degree4 ≠ ∞}) top bot
    (fun a ha b hb => sup a b ha hb)
    fun x δ hδ => controlled_approx_of_same_point x δ hδ
  obtain ⟨y, hy, fin, hd⟩ := Metric.dense_iff.1 dense ξ ε hε
  refine ⟨y, fin, hd, ?_⟩
  rw [dist_comm]
  exact Metric.mem_ball.1 hy

end StepIntegrability
end LocalModels
end AuxiliaryTheory
