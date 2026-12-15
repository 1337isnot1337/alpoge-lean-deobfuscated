/- Reading edition
Shows that finitely valued basic step flows are stable under translation, scaling,
truncation, discretization, merging and modular action, and tracks how height changes,
yielding closure properties for rational approximation data.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
import P.Auxiliary.I.IntegratedDegreeLinearityAndIntegrability
import P.Auxiliary.I.IntegratedDegreeOfStepFiltrations
import P.Auxiliary.F.FiltrationSupportAndDensity
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiltrationDiscretizationEstimates
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.U.UltraproductFiltrationLimitClosure
import P.Auxiliary.G.GridBoundedFiltrations
import P.Auxiliary.G.GeneratedFamilyFiniteLatticeClosure
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.ExtHeight
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

section Basic
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {y z : h.W.M.F}

theorem mass_eq_one : mass2 (h.W.M.Sub Unit) = 1 := by
  rw [FiniteRankModel.lattice_unitDim_eq]; exact h.W.mass

theorem generated_top2 : h.W.Generated (⊤ : h.W.M.Sub Unit) := SubmoduleModel.Generated.gen h.W.top_mem_basicSubs

theorem generated_bot2 : h.W.Generated (⊥ : h.W.M.Sub Unit) := SubmoduleModel.Generated.bot Unit

theorem isFiniteBasic_of_step_cases (hy : h.isFiniteBasic y) {w : h.W.M.F}
    (hw : ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, y.step b = w.step a) : h.isFiniteBasic w := by
  refine ⟨((hy.1.insert ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rcases hw a with e | e | ⟨b, e⟩
    · rw [e]; exact Set.mem_insert _ _
    · rw [e]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rw [← e]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  · rcases hw a with e | e | ⟨b, e⟩
    · rw [e]; exact generated_top2 h
    · rw [e]; exact generated_bot2 h
    · rw [← e]; exact hy.2 b

theorem isFiniteBasic_zero : h.isFiniteBasic (0 : h.W.M.F) := by
  refine ⟨((Set.finite_singleton (⊥ : h.W.M.Sub Unit)).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [Filtration2.zero_step]; split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rw [Filtration2.zero_step]; split_ifs
    · exact generated_top2 h
    · exact generated_bot2 h

theorem integrable_score_step (hy : h.isFiniteBasic y) : Integrable fun a => h.normalizedDegreeScore (y.step a) := by
  exact Filtration2.integrable_step_of_finite_range hy.1 (fun S => h.normalizedDegreeScore S) h.score_bot h.score_top

theorem height_nonneg30 (hy : h.isFiniteBasic y) : 0 ≤ h.negativeDegreeIntegral y := by
  unfold Ext.negativeDegreeIntegral
  rw [neg_nonneg]
  exact integral_nonpos fun a => h.frobeniusFamilyScore_nonpos _ (hy.2 a)

theorem height_zero2 : h.negativeDegreeIntegral 0 = 0 := by
  have e : ∀ a, h.normalizedDegreeScore ((0 : h.W.M.F).step a) = 0 := fun a => by
    rw [Filtration2.zero_step]; split_ifs
    · exact h.score_top
    · exact h.score_bot
  simp [Ext.negativeDegreeIntegral, e]

theorem height_modularAction (g : finiteRenamingGroup CoordSlot) (hy : h.isFiniteBasic y) : h.negativeDegreeIntegral (h.W.modularAction g y) = h.negativeDegreeIntegral y := by
  unfold Ext.negativeDegreeIntegral
  congr 2
  funext a
  rw [h.W.actOn_step]
  exact h.score_act g _ (hy.2 a)

theorem height_smul_translate (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.negativeDegreeIntegral ((ξ • y).translate2 c) = ξ * h.negativeDegreeIntegral y := by
  unfold Ext.negativeDegreeIntegral
  by_cases hξ : ξ = 0
  · subst hξ
    have e : ∀ a, h.normalizedDegreeScore ((((0 : ℝ≥0) • y).translate2 c).step a) = 0 := fun a => by
      rw [Filtration2.step_translate, Filtration2.smul_eq_actOn, Filtration2.scale_zero, ← Filtration2.zero_eq_mk2, Filtration2.zero_step]; split_ifs
      · exact h.score_top
      · exact h.score_bot
    simp only [e, integral_zero, neg_zero, NNReal.coe_zero, zero_mul]
  · have e : ∀ a, h.normalizedDegreeScore (((ξ • y).translate2 c).step a) = h.normalizedDegreeScore (y.step ((a - c) / ξ)) := fun a => by
      rw [Filtration2.step_translate, Filtration2.smul_step_of_ne_zero hξ]
    simp only [e]
    rw [integral_sub_right_eq_self (fun b => h.normalizedDegreeScore (y.step (b / ξ))) c, Measure.integral_comp_div
      (fun b => h.normalizedDegreeScore (y.step b)) (ξ : ℝ)]
    simp only [NNReal.abs_eq, smul_eq_mul, mul_neg]

theorem isFiniteBasic_modularAction (g : finiteRenamingGroup CoordSlot) (hy : h.isFiniteBasic y) : h.isFiniteBasic (h.W.modularAction g y) := by
  refine ⟨(hy.1.image ((h.W.act.hom g).app Unit)).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨y.step a, ⟨a, rfl⟩, (h.W.actOn_step g y a).symm⟩
  · rw [h.W.actOn_step]; exact (hy.2 a).act2 g

theorem isFiniteBasic_smul_translate (ξ : ℝ≥0) (c : ℝ) (hy : h.isFiniteBasic y) : h.isFiniteBasic ((ξ • y).translate2 c) := by
  refine isFiniteBasic_of_step_cases h hy fun a => ?_
  rw [Filtration2.step_translate]
  by_cases hξ : ξ = 0
  · subst hξ
    rw [Filtration2.smul_eq_actOn, Filtration2.scale_zero, ← Filtration2.zero_eq_mk2, Filtration2.zero_step]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [Filtration2.smul_step_of_ne_zero hξ]; exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem isFiniteBasic_discretize {δ θ : ℝ} (hδ : 0 < δ) (hy : h.isFiniteBasic y) : h.isFiniteBasic (y.discretize δ θ hδ) := by
  refine isFiniteBasic_of_step_cases h hy fun a => ?_
  rw [Filtration2.step_discretize]; exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem isFiniteBasic_truncate (a : ℝ≥0) (hy : h.isFiniteBasic y) : h.isFiniteBasic (y.truncate2 a) := by
  refine isFiniteBasic_of_step_cases h hy fun b => ?_
  rw [Filtration2.step_truncate]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem is_finite_basic_box (hy : h.isFiniteBasic y) (hz : h.isFiniteBasic z) : h.isFiniteBasic (y ⊞₂ z) := by
  exact ⟨Filtration2.merge_finite_range hy.1 hz.1, Filtration2.merge_step_mem (𝒟 := {U | h.W.Generated U})
    (fun s hs hsub => FiniteRankModel.generated_sSup hs hsub) (fun s hs hsub => FiniteRankModel.generated_sInf hs hsub) hy.1 hz.1 hy.2 hz.2⟩

theorem height_truncate_le (hy : h.isFiniteBasic y) (a : ℝ≥0) : h.negativeDegreeIntegral (y.truncate2 a) ≤ h.negativeDegreeIntegral y := by
  unfold Ext.negativeDegreeIntegral
  rw [neg_le_neg_iff]
  refine integral_mono (integrable_score_step h hy) (integrable_score_step h (isFiniteBasic_truncate h a hy)) fun b => ?_
  simp only [Filtration2.step_truncate]
  split_ifs
  · rw [h.score_top]; exact h.frobeniusFamilyScore_nonpos _ (hy.2 b)
  · exact le_rfl
  · rw [h.score_bot]; exact h.frobeniusFamilyScore_nonpos _ (hy.2 b)

theorem exists_dyadic_approx (hy : h.isFiniteBasic y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.negativeDegreeIntegral (y.discretize δ θ hδ) ≤ h.negativeDegreeIntegral y := by
  obtain ⟨θ, hθ, hle⟩ := Filtration2.exists_shift_integral_le hy.1 hδ (fun S => -h.normalizedDegreeScore S) (by simp [h.score_bot])
    (by simp [h.score_top]) (fun a => neg_nonneg.2 (h.frobeniusFamilyScore_nonpos _ (hy.2 a)))
  refine ⟨θ, hθ, ?_⟩
  simpa only [Ext.negativeDegreeIntegral, integral_neg, neg_le_neg_iff] using hle

theorem height_translate (c : ℝ) (y : h.W.M.F) : h.negativeDegreeIntegral (y.translate2 c) = h.negativeDegreeIntegral y := by
  simpa using height_smul_translate h 1 c y

theorem isFiniteBasic_translate (c : ℝ) (hy : h.isFiniteBasic y) : h.isFiniteBasic (y.translate2 c) := by
  simpa using isFiniteBasic_smul_translate h 1 c hy

theorem boundedBy_modularAction (g : finiteRenamingGroup CoordSlot) {R : ℝ} (hy : IsBoundedBy y R) : IsBoundedBy (h.W.modularAction g y) R := by
  refine ⟨by rw [h.W.actOn_step, hy.1]; simp, fun a ha => by rw [h.W.actOn_step, hy.2 a ha]; simp⟩

end Basic

section Rat
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L} {y z : h.W.M.F} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' := by
  exact ⟨hr.fin, hr.mean, hr.range.mono hR, hr.ht.trans hB⟩

theorem topPath : h.IsRat 0 0 0 := by
  refine ⟨isFiniteBasic_zero h, Filtration2.first_moment_eq_zero2, ⟨by simp [Filtration2.zero_step], fun a ha => ?_⟩, (height_zero2 h).le⟩
  rw [Filtration2.zero_step, if_neg (not_le.2 ha)]

theorem modularAction (hr : h.IsRat y R B) (g : finiteRenamingGroup CoordSlot) : h.IsRat (h.W.modularAction g y) R B := by
  refine ⟨isFiniteBasic_modularAction h g hr.fin, ?_, boundedBy_modularAction h g hr.range, ?_⟩
  · rw [h.W.degree_actOn]; exact hr.mean
  · rw [height_modularAction h g hr.fin]; exact hr.ht

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) := by
  refine ⟨by simpa using isFiniteBasic_smul_translate h c 0 hr.fin, ?_, hr.range.smul c, ?_⟩
  · rw [Filtration2.degree_smul, hr.mean, mul_zero]
  · have e := height_smul_translate h c 0 y
    rw [Filtration2.translate_zero] at e
    rw [e]
    exact mul_le_mul_of_nonneg_left hr.ht c.2

theorem center2 (hy : h.isFiniteBasic y) (hR : IsBoundedBy y R) : h.IsRat y.center2 (R + |y.mean2|) (h.negativeDegreeIntegral y) := by
  have hr := hR.translate2 (-y.mean2)
  rw [abs_neg] at hr
  exact ⟨isFiniteBasic_translate h _ hy, Filtration2.degree_truncation (mass_eq_one h) y, hr, (height_translate h _ y).le⟩

theorem truncate2 (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.truncate2 a).center2 (a + |(y.truncate2 a).mean2|) B := by
  exact mono (center2 (isFiniteBasic_truncate h a hr.fin) (isBoundedBy_truncate a y)) le_rfl ((height_truncate_le h hr.fin a).trans hr.ht)

theorem discretize (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.isFiniteBasic w ∧ IsDiscreteBounded w δ R' ∧ h.negativeDegreeIntegral w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.mean2| ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := exists_dyadic_approx h hr.fin hδ
  have hm := mass_eq_one h
  have hW : y.SupportedIn R := ⟨fun a ha => by
    have e := y.anti ha
    rw [hr.range.1] at e
    exact top_unique e, hr.range.2⟩
  have hM := Filtration2.discretize_translate hδ hW hθ
  set r := y.discretize δ θ hδ
  refine ⟨r.translate2 (-θ), isFiniteBasic_translate h _ (isFiniteBasic_discretize h hδ hr.fin), ⟨hM.1, ?_⟩, ?_, ?_, ?_⟩
  · exact IsBoundedBy.mono ⟨hM.2.1, hM.2.2⟩ hR
  · rw [height_translate]; exact hle.trans hr.ht
  · have d1 := Ultralimit3.dist_translate_le r (-θ) 0
    have d2 := Filtration2.dist_discretize_le hδ y (θ := θ)
    rw [Filtration2.translate_zero, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle (r.translate2 (-θ)) r y
    rw [dist_comm r y] at this
    have hThetaCondition : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    linarith
  · have d1 := Ultralimit3.dist_translate_le r (-θ) 0
    have d2 := Filtration2.dist_discretize_le hδ y (θ := θ)
    rw [Filtration2.translate_zero, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle (r.translate2 (-θ)) r y
    rw [dist_comm r y] at this
    have hThetaCondition : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    have e := Filtration2.abs_degree_sub_le_dist hm (r.translate2 (-θ)) y
    rw [hr.mean, sub_zero] at e
    linarith

end Rat

end ZeroEstimates.Field.ExtHeight
