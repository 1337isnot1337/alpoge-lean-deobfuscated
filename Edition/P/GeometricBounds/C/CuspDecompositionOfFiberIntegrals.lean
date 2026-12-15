/- Reading edition
Expresses mass as a complex plane integral, proves finiteness away from cusp
neighborhoods, and decomposes fiber sums near cusps using Puiseux parametrizations.
-/

import P.GeometricBounds.C.CompactPreimageAndCuspGlobalBounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.FiberIntegration
open Hyperbolic2 (ComplexVec normSq2)

open CurveData3

variable {X : Type} [TopologicalSpace X] {C : BranchedDomain X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r ρ : ℝ}

omit [TopologicalSpace X] in
theorem mass_eq_lintegral_fiber_tsum (C : BranchedDomain X 1) (g : X → ℝ≥0∞) :
    C.mass2 g = ∫⁻ z : ℂ, ∑' x : C.stableLead (fun _ => z), g x := by
  have h := (volume_preserving_funUnique (Fin 1) ℂ).symm _
  exact (h.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).symm.measurableEmbedding _).symm

theorem lintegral_fiber_off_cusps_lt_top (sh : BranchedDomainBasicProperties) (hC : C.IsFiniteCover) (hρ : 0 < ρ) {g : X → ℝ≥0}
    (hg : ContinuousOn g C.Ω) : ∫⁻ z in (boundaryNeighborhood C.Δ ρ)ᶜ, ∑' x : C.stableLead (fun _ => z), (g x : ℝ≥0∞) < ⊤ := by
  obtain ⟨c, hc⟩ := exists_abs_bound_over_compact sh hC (is_compact_compl_cusp_neighborhood C.Δ ρ)
    (fun z hz => eval_ne_zero_outside_cusp_nbhd hρ hz) (NNReal.continuous_coe.comp_continuousOn hg)
  refine lt_of_le_of_lt (setLIntegral_mono' (g := fun _ => (C.indexWeight : ℝ≥0∞) * ENNReal.ofReal c)
    (is_open_cusp_neighborhood C.Δ ρ).measurableSet.compl fun z hz => ?_) ?_
  · obtain ⟨t, ht, τ, -, -, hτ⟩ := exists_ball_sections_bij_on_fibers sh hC (eval_ne_zero_outside_cusp_nbhd hρ hz)
    have hb := hτ _ (mem_ball_self ht)
    rw [tsum_eq_sum_of_bijOn hb fun x => (g x : ℝ≥0∞)]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal c) fun i _ => ?_).trans (by simp)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hc z hz _ (hb.mapsTo (mem_univ i))))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)
      (is_compact_compl_cusp_neighborhood C.Δ ρ).measure_lt_top

theorem indicator_fiber_sum_eq_cusp_sum (h : C.HasCuspCharts β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (g : X → ℝ≥0∞) (z : ℂ) :
    (boundaryNeighborhood C.Δ ρ).indicator (fun z => ∑' x : C.stableLead (fun _ => z), g x) z =
      ∑ i, ∑' s : ↥(puncturedRootDisc (e i) ρ ∩ puiseuxCoord (β i) (e i) ⁻¹' {z}), g (σ i s) := by
  by_cases hz : z ∈ boundaryNeighborhood C.Δ ρ
  · have hb := bij_on_branch_fiber h hρ hρr hz
    rw [indicator_of_mem hz, ← (hb.equiv _).tsum_eq fun x => g x,
      ← tsum_fintype (L := SummationFilter.unconditional _), ← ENNReal.tsum_sigma]
    exact (Equiv.subtypeProdEquivSigmaSubtype fun i s => s ∈ puncturedRootDisc (e i) ρ ∩ puiseuxCoord (β i) (e i) ⁻¹' {z}).tsum_eq
      fun w => g (σ w.1 w.2)
  · rw [indicator_of_notMem hz]
    refine (Finset.sum_eq_zero fun i _ => ENNReal.tsum_eq_zero.2 fun s => absurd ?_ hz).symm
    rw [← mem_singleton_iff.1 (mem_preimage.1 s.2.2)]
    exact (branch_map_mem_iff h hρ hρr i (punctured_power_disk_mono _ hρr s.2.1)).2 s.2.1

end ArithmeticCore.MilnorWood2.ChartCover2.FiberIntegration
