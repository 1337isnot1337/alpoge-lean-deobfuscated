/- Reading edition
Shows integrability of degree integrands for saturated filtrations and approximates
projective filtrations by generated filtrations of saturated ones at eventually all
Frobenius stages, with controlled normalized degree.
-/

module
public import P.Auxiliary.A.ApproximationByGeneratedFamilies

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ValuedLattice
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace StepIntegrability

omit [Infinite K] in
theorem integrable_step (c : SaturatedFiltration M) (χ : SaturatedFamily M → ℝ) (h₀ : χ (SaturatedFamily.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (SaturatedFamily.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_comp_of_eventually_const c.anti c.fin
    (fun a ha => le_antisymm (le_const_top _) (hlo.symm.trans_le (c.anti ha)))
    (fun a ha => le_antisymm ((c.anti ha).trans_eq hhi) (const_bot_le _)) χ h₀

omit [Infinite K] in
theorem integrable_step_degree (c : SaturatedFiltration M) : Integrable fun a => (c.step a).degree4 := by
  simpa [(SaturatedFamily.const_finiteDegree_and_degree_zero ⊤).2] using integrable_step c SaturatedFamily.degree4 (SaturatedFamily.const_finiteDegree_and_degree_zero ⊥).2

def mapProjectiveFiltration (y : ProjectiveFiltration Λ M) (fin : (range y.step).Finite) (F : ApproximableFamily Λ M → SaturatedFamily M)
    (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).HasFiniteDegree) (top : F ⊤ = SaturatedFamily.const ⊤)
        (bot : F ⊥ = SaturatedFamily.const ⊥) : SaturatedFiltration M where
  step a := F (y.step a)
  fin := (fin.image F).subset (by rintro _ ⟨a, rfl⟩; exact mem_image_of_mem F (mem_range_self a))
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := Filtration2.exists_lt_step_eq fin a
    exact ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F
      (le_antisymm ((y.anti (by linarith [hs.1] : b ≤ s)).trans_eq e) (y.anti hs.2))⟩
  low := by
    obtain ⟨R, hR⟩ := Filtration2.exists_bound_of_finite_range fin
    exact ⟨-R, (congrArg F (hR.low _ le_rfl)).trans top⟩
  high := by
    obtain ⟨R, hR⟩ := Filtration2.exists_bound_of_finite_range fin
    exact ⟨R + 1, (congrArg F (hR.high _ (by linarith))).trans bot⟩

theorem gen_eq_constantLift_of_eq_const {f : ℕ} {𝔟 : SaturatedFamily M} {S : M.Sub Unit} (e : 𝔟 = SaturatedFamily.const S) (h : 𝔟.HasFiniteDegree) :
    ApproximableFamily.gen Λ f 𝔟 h = ApproximableFamily.constantLift Λ S := by
  subst e
  exact ApproximableFamily.ext fun s => congrFun (gen_const_apply f S h) s

theorem eventually_approx_finite_steps_degree {y : ProjectiveFiltration Λ M} (fin : (range y.step).Finite)
    (hy : ∀ a, (y.step a).degree4 ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist y (c.generatedFiltration Λ f) ≤ ε ∧ c.degree4 / Λ.Q f ≤
        y.degree4 + ε := by
  obtain ⟨R, hR⟩ := Filtration2.exists_bound_of_finite_range fin
  have hR₀ : (0 : ℝ) ≤ R := R.2
  obtain ⟨δ, hδ, hDeltaMulLtMin⟩ := exists_pos_mul_lt (lt_min (pow_pos hε 2) hε) (16 * (R : ℝ) ^ 2 + 2 * R)
  have δ₁ : 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 :=
      by nlinarith [min_le_left (ε ^ 2) ε, mul_nonneg hR₀ hδ.le]
  have δ₂ : 2 * (R : ℝ) * δ ≤ ε :=
      by nlinarith [min_le_right (ε ^ 2) ε, mul_nonneg (sq_nonneg (R : ℝ)) hδ.le]
  have hs : ∀ x ∈ fin.toFinset, x.degree4 ≠ ∞ := fun x hx => by
    obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx
    exact hy a
  have chain : IsChain (· ≤ ·) (fin.toFinset : Set (ApproximableFamily Λ M)) := by
    rw [fin.coe_toFinset]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    rcases le_total a b with h | h
    exacts [Or.inr (y.anti h), Or.inl (y.anti h)]
  filter_upwards [eventually_monotone_approx_with_ends fin.toFinset chain hs hδ] with f ⟨F, mono, good, top, bot⟩
  rw [fin.coe_toFinset] at mono
  have hStepApprox : ∀ a, Good (y.step a) f (F (y.step a)) δ := fun a =>
      good _ (fin.mem_toFinset.2 (mem_range_self a))
  let c := mapProjectiveFiltration y fin F mono (fun a => (hStepApprox a).fin) top bot
  have step : ∀ a, (c.generatedFiltration Λ f).step a = ApproximableFamily.gen Λ f (F (y.step a)) (hStepApprox a).fin := fun a =>
      IsFiltration.toFiltration_step _ a
  refine ⟨c, ?_, ?_⟩
  ·
    have hW : Filtration2.SupportedIn (c.generatedFiltration Λ f) R :=
      ⟨fun a ha => by rw [step, gen_eq_constantLift_of_eq_const ((congrArg F (hR.low a ha)).trans top), ApproximableFamily.const_top],
        fun a ha => by rw [step, gen_eq_constantLift_of_eq_const ((congrArg F (hR.high a ha)).trans bot), ApproximableFamily.const_bot]⟩
    refine (Filtration2.dist_le_sqrt_of_rel_le (ε := δ) hR₀ hR hW (fun a => ?_) (fun a => ?_)).trans ?_
    · rw [step]
      exact (rel_le_dist4 _ _).trans (hStepApprox a).controlled_approx_of_same_point
    · rw [step]
      exact (rel_le_dist4 _ _).trans ((valDist_comm _ _).trans_le (hStepApprox a).controlled_approx_of_same_point)
    · exact (Real.sqrt_le_sqrt δ₁).trans_eq (Real.sqrt_sq hε.le)
  ·
    have hDegreeEqIntegral : y.degree4 = ∫ a, (y.step a).degree4.toReal := by
      rw [ProjectiveFiltration.degree4, extendedDegree_eq_ofReal_integral2 fin hy,
          ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
    have hStepDegreeIntegrable : Integrable fun a => (y.step a).degree4.toReal := by
      simpa [degree_top] using integrable_comp_of_eventually_const y.anti fin (fun a ha => hR.low a ha)
        (fun a (ha : (R : ℝ) + 1 ≤ a) => hR.high a (by linarith)) (fun x : ApproximableFamily Λ M => x.degree4.toReal)
            (by simp [degree_bot])
    have ii : Integrable ((Ioc (-(R : ℝ)) R).indicator fun _ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    rw [SaturatedFiltration.degree4, ← integral_div]
    refine (integral_mono (g := fun a =>
        (y.step a).degree4.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ => δ) a)
      ((integrable_step_degree c).div_const _) (hStepDegreeIntegrable.add ii) fun a => ?_).trans ?_
    · change (F (y.step a)).degree4 / (Λ.Q f : ℝ) ≤
        (y.step a).degree4.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ => δ) a
      by_cases ha : a ∈ Ioc (-(R : ℝ)) R
      · rw [indicator_of_mem ha]
        exact (hStepApprox a).dg
      · rw [indicator_of_notMem ha, add_zero]
        obtain ⟨S, e⟩ : ∃ S, F (y.step a) = SaturatedFamily.const S := (not_and_or.1 ha).elim
          (fun h => ⟨⊤, (congrArg F (hR.low a (not_lt.1 h))).trans top⟩)
          fun h => ⟨⊥, (congrArg F (hR.high a (not_le.1 h))).trans bot⟩
        rw [e, (SaturatedFamily.const_finiteDegree_and_degree_zero S).2, zero_div]
        exact ENNReal.toReal_nonneg
    · rw [integral_add hStepDegreeIntegrable ii, ← hDegreeEqIntegral, integral_indicator_const _ measurableSet_Ioc,
        Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      linarith

theorem eventually_exists_generated_approx (ξ : ProjectiveFiltration Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist ξ (c.generatedFiltration Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, d⟩ := exists_finite_range_approx_cost_le ξ (half_pos hε)
  filter_upwards [eventually_approx_finite_steps_degree fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith)⟩

theorem eventually_generated_approx_degree_le {ξ : ProjectiveFiltration Λ M} (h : ξ.HasFiniteDegree2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist ξ (c.generatedFiltration Λ f) ≤ ε ∧ c.degree4 / Λ.Q f ≤ ξ.degree4 + ε := by
  obtain ⟨y, fin, hy, d, hd⟩ := exists_finite_approx_degree_le h (half_pos hε)
  filter_upwards [eventually_approx_finite_steps_degree fin hy (half_pos hε)] with f ⟨c, hc, hcd⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith), by linarith⟩

end StepIntegrability
end LocalModels
end AuxiliaryTheory
