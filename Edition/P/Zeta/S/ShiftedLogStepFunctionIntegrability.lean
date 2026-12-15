/- Reading edition
Proves local constancy away from finitely many breakpoints, derives almost everywhere
strong measurability, and establishes integrability of bounded shifted logarithmic
products under a support condition.
-/

module

public import P.Zeta.F.FrobeniusShiftedPairingSum

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace ZetaTheory.LogBlockApproximation

theorem eventually_eq_shifted_log_step {a₀ b : ℝ} (ha : 0 < a₀) {f : ℝ → ℝ} {s : Finset ℝ}
    (hf : ∀ u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → f u = f u') {μ : ℝ} (hμ : 0 < μ)
    (hs : Real.log (a₀ / μ) - b ∉ s) :
    ∀ᶠ μ' in 𝓝 μ, f (Real.log (a₀ / μ') - b) = f (Real.log (a₀ / μ) - b) := by
  have hc : ContinuousAt (fun μ' => Real.log (a₀ / μ') - b) μ :=
    ((continuousAt_const.div continuousAt_id hμ.ne').log (div_pos ha hμ).ne').sub continuousAt_const
  have hWitness : ∀ v ∈ s, ∀ᶠ μ' in 𝓝 μ, v < min (Real.log (a₀ / μ') - b) (Real.log (a₀ / μ) - b) ∨
      max (Real.log (a₀ / μ') - b) (Real.log (a₀ / μ) - b) < v := by
    intro v hWitness
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hWitness hs) with h | h
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with μ' h'
      exact Or.inl (lt_min h' h)
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with μ' h'
      exact Or.inr (max_lt h' h)
  filter_upwards [(Filter.eventually_all_finset s).2 hWitness] with μ' h'
  exact hf _ _ h'

theorem aestronglyMeasurable_of_locally_const {φ : ℝ → ℝ} (T : Finset ℝ)
    (h : ∀ μ, 0 < μ → μ ∉ T → ∀ᶠ μ' in 𝓝 μ, φ μ' = φ μ) :
    AEStronglyMeasurable φ (volume.restrict (Set.Ioi 0)) := by
  have hT : (T : Set ℝ).Finite := T.finite_toSet
  have hO : MeasurableSet (Set.Ioi (0 : ℝ) \ (T : Set ℝ)) := measurableSet_Ioi.diff hT.measurableSet
  have hc : ContinuousOn φ (Set.Ioi 0 \ (T : Set ℝ)) := by
    intro μ hμ
    exact (continuousAt_const.congr (show φ =ᶠ[𝓝 μ] fun _ => φ μ from h μ hμ.1 hμ.2).symm).continuousWithinAt
  have := hc.aestronglyMeasurable (μ := volume) hO
  rwa [Measure.restrict_congr_set (diff_null_ae_eq_self (hT.measure_zero _))] at this

theorem aestronglyMeasurable_shifted_log_comp {a₀ b : ℝ} (ha : 0 < a₀) {f : ℝ → ℝ} {s : Finset ℝ}
    (hf : ∀ u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → f u = f u') (Φ : ℝ → ℝ) :
    AEStronglyMeasurable (fun μ => Φ (f (Real.log (a₀ / μ) - b))) (volume.restrict (Set.Ioi 0)) := by
  classical
  refine aestronglyMeasurable_of_locally_const (s.image fun v => a₀ * Real.exp (-(v + b))) ?_
  intro μ hμ hT
  have hs : Real.log (a₀ / μ) - b ∉ s := by
    intro hmem
    apply hT
    refine Finset.mem_image.2 ⟨_, hmem, ?_⟩
    rw [sub_add_cancel, Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
    field_simp
  filter_upwards [eventually_eq_shifted_log_step ha hf hμ hs] with μ' h'
  rw [h']

theorem integrableOn_shifted_log_product {a₀ b β X B : ℝ} (ha : 0 < a₀) (hβ : 0 < β) {f g : ℝ → ℝ} {s t : Finset ℝ}
    (hf : ∀ u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → f u = f u')
    (hg : ∀ u u', (∀ v ∈ t, v < min u u' ∨ max u u' < v) → g u = g u')
    (hfB : ∀ u, |f u| ≤ B) (hgB : ∀ u, |g u| ≤ B)
    (hsupp : ∀ u, g u ≠ 0 → β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ X) :
    IntegrableOn (fun μ => f (Real.log (a₀ / μ) - b) * g (Real.log (a₀ / μ))) (Set.Ioi 0) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hfB 0)
  have h1 := aestronglyMeasurable_shifted_log_comp (b := b) ha hf id
  have h2 := aestronglyMeasurable_shifted_log_comp (b := 0) ha hg id
  have hm : AEStronglyMeasurable (fun μ => f (Real.log (a₀ / μ) - b) * g (Real.log (a₀ / μ)))
      (volume.restrict (Set.Ioi 0)) :=
    (h1.mul h2).congr (ae_of_all _ fun μ => by simp)
  have hG : Integrable ((Set.Ioc β X).indicator fun _ => B * B) (volume.restrict (Set.Ioi 0)) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Ioc_lt_top).ne
  refine Integrable.mono' hG hm ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun μ (hμ : 0 < μ) => ?_
  have hExpNegLogRatio : a₀ * Real.exp (-Real.log (a₀ / μ)) = μ := by
    rw [Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
    field_simp
  by_cases hz : g (Real.log (a₀ / μ)) = 0
  · rw [hz, mul_zero, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => mul_nonneg hB hB) _
  · obtain ⟨hl, hr⟩ := hsupp _ hz
    rw [hExpNegLogRatio] at hl hr
    rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨hl, hr⟩), norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hfB _) (hgB _) (abs_nonneg _) hB

end ZetaTheory.LogBlockApproximation
