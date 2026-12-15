/- Reading edition
Constructs saturated filtrations from finite projective steps and proves eventual
approximation by generated filtrations with normalized degree control when the target has
finite degree.
-/

module

public import P.Auxiliary.M.MonotoneGrowthFunctionApproximation

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ValuedLattice
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace GrowthApproximation

omit [Infinite K] in
theorem integrable_centered_step (c : SaturatedFiltration M) (χ : SaturatedFamily M → ℝ) (h₀ : χ (SaturatedFamily.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (SaturatedFamily.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrable_comp_of_eventually_const c.anti c.fin (fun a ha => (le_const_top _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha).antisymm (const_bot_le _)) χ h₀

omit [Infinite K] in
theorem integrable_step_degree (c : SaturatedFiltration M) : Integrable fun a => (c.step a).degree4 := by
  simpa [(SaturatedFamily.const_finiteDegree_and_degree_zero _).2] using integrable_centered_step c SaturatedFamily.degree4 (SaturatedFamily.const_finiteDegree_and_degree_zero _).2

def saturatedFiltrationOfSteps (y : ProjectiveFiltration Λ M) (fin : (range y.step).Finite) (F : ApproximableFamily Λ M → SaturatedFamily M) (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).HasFiniteDegree) (top : F ⊤ = SaturatedFamily.const ⊤) (bot : F ⊥ = SaturatedFamily.const ⊥) : SaturatedFiltration M where
  step a := F (y.step a)
  fin := range_comp F y.step ▸ fin.image F
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := Filtration2.exists_lt_step_eq fin a
    refine ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F (le_antisymm (e ▸ y.anti ?_) (y.anti hs.2))⟩
    simpa using hs.1.le
  low := by
    obtain ⟨R, hR⟩ := Filtration2.exists_bound_of_finite_range fin
    exact ⟨-R, by rw [hR.low _ le_rfl, top]⟩
  high := by
    obtain ⟨R, hR⟩ := Filtration2.exists_bound_of_finite_range fin
    exact ⟨R + 1, by rw [hR.high _ (lt_add_one _), bot]⟩

theorem gen_eq_constantLift_of_eq_const {f : ℕ} {𝔟 : SaturatedFamily M} {S : M.Sub Unit} (e : 𝔟 = SaturatedFamily.const S) (h : 𝔟.HasFiniteDegree) :
    ApproximableFamily.gen Λ f 𝔟 h = ApproximableFamily.constantLift Λ S := by
  subst e; exact Subtype.ext (gen_const_apply f S h)

theorem eventually_approx_finite_steps_degree {y : ProjectiveFiltration Λ M} (fin : (range y.step).Finite) (hy : ∀ a, (y.step a).degree4 ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist y (c.generatedFiltration Λ f) ≤ ε ∧ c.degree4 / Λ.Q f ≤ y.degree4 + ε := by
  obtain ⟨R, hR⟩ := Filtration2.exists_bound_of_finite_range fin
  obtain ⟨δ, hδ, δ₁, δ₂⟩ : ∃ δ > 0, 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 ∧ 2 * R * δ ≤ ε := by
    have small : ∀ (C : ℝ) {e : ℝ}, 0 < e → ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ ≤ e := fun C e he =>
      nhdsWithin_le_nhds ((continuous_const_mul C).continuousAt.eventually_le_const (by simpa using he))
    exact (eventually_mem_nhdsWithin.and ((small _ (sq_pos_of_pos hε)).and (small _ hε))).exists
  have mem : ∀ a, y.step a ∈ fin.toFinset := fun a => fin.mem_toFinset.2 (mem_range_self a)
  filter_upwards [eventually_monotone_approx_with_ends fin.toFinset (by rw [fin.coe_toFinset]; exact y.anti.isChain_range)
    (fun x hx => by obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx; exact hy a) hδ] with f ⟨F, mono, good, top, bot⟩
  let c := saturatedFiltrationOfSteps y fin F (fin.coe_toFinset ▸ mono) (fun a => (good _ (mem a)).fin) top bot
  have hc : Filtration2.SupportedIn (c.generatedFiltration Λ f) R :=
    ⟨fun a ha => (gen_eq_constantLift_of_eq_const ((congrArg F (hR.low a ha)).trans top) (c.deg a)).trans ApproximableFamily.const_top,
      fun a ha => (gen_eq_constantLift_of_eq_const ((congrArg F (hR.high a ha)).trans bot) (c.deg a)).trans ApproximableFamily.const_bot⟩
  have controlled_approx_of_same_point : ∀ a, dist2 (y.step a) ((c.generatedFiltration Λ f).step a) ≤ δ := fun a => (good _ (mem a)).controlled_approx_of_same_point
  refine ⟨c, (Filtration2.dist_le_sqrt_of_rel_le R.coe_nonneg hR hc (fun a => (rel_le_valDist _ _).trans (controlled_approx_of_same_point a))
    fun a => (rel_le_valDist _ _).trans ((valDist_comm _ _).trans_le (controlled_approx_of_same_point a))).trans (Real.sqrt_le_iff.2 ⟨hε.le, δ₁⟩), ?_⟩
  have symmetricTowerExcess : ∫ a, ((c.step a).degree4 / Λ.Q f - (y.step a).degree4.toReal) ≤ 2 * R * δ :=
    hR.integrable_and_integral_le_of_nonneg R.coe_nonneg fin (fun x => (F x).degree4 / Λ.Q f - x.degree4.toReal)
      (by simp [bot, (SaturatedFamily.const_finiteDegree_and_degree_zero _).2, degree_bot]) (by simp [top, (SaturatedFamily.const_finiteDegree_and_degree_zero _).2, degree_top])
      fun a => sub_le_iff_le_add'.2 (good _ (mem a)).dg
  rw [integral_sub ((integrable_step_degree c).div_const _)
    (Filtration2.integrable_step_of_finite_range fin (fun S => S.degree4.toReal) (by simp [degree_bot]) (by simp [degree_top])), integral_div] at symmetricTowerExcess
  rw [ProjectiveFiltration.degree4, extendedDegree_eq_ofReal_integral2 fin hy, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  exact (sub_le_iff_le_add'.1 symmetricTowerExcess).trans (add_le_add_right δ₂ _)

theorem eventually_exists_generated_approx (ξ : ProjectiveFiltration Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist ξ (c.generatedFiltration Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, controlled_approx_of_same_point⟩ := exists_finite_range_approx_cost_le ξ (half_pos hε)
  filter_upwards [eventually_approx_finite_steps_degree fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.generatedFiltration Λ f)]⟩

theorem eventually_generated_approx_degree_le {ξ : ProjectiveFiltration Λ M} (h : ξ.HasFiniteDegree2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist ξ (c.generatedFiltration Λ f) ≤ ε ∧ c.degree4 / Λ.Q f ≤ ξ.degree4 + ε := by
  obtain ⟨y, fin, hy, controlled_approx_of_same_point, le⟩ := exists_finite_approx_degree_le h (half_pos hε)
  filter_upwards [eventually_approx_finite_steps_degree fin hy (half_pos hε)] with f ⟨c, hc, dg⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.generatedFiltration Λ f)], by linarith⟩

end GrowthApproximation
end LocalModels
end AuxiliaryTheory
