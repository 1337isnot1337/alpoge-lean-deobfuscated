/- Reading edition
Uses a common covering realization built from box estimates and field arithmetic inputs to
compare two polynomial-differential representations of the same Laurent form and prove
representation invariance.
-/

import P.GeometricBounds.D.DifferentialNormByChangeOfVariables

noncomputable section

open MeasureTheory Set Filter Topology Polynomial
open scoped LaurentSeries ENNReal

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials
open Hyperbolic2 (ComplexVec)

open DifferentialNormInvariance in
theorem differential_rep_independence : DifferentialMassIndependenceFromEstimates := by
  intro L E A γ ψ a ψ' a' D D' ω hA hc hψ hψ' hr hr'
  obtain ⟨k, φ, b, U, x, hφ, hb, H⟩ := exists_connected_evaluation_cover E hA hc
  have hU := H.smooth_chart
  obtain ⟨σ, hσ⟩ : ∃ σ, IsLocalSectionFamily U σ := by
    choose! r hr σ hσ using fun z hz => ChartCover2.exists_local_section_ball (x := z) L.hAddition3 hU.1 hz
    exact ⟨σ, fun z hz => ⟨_, (hσ z hz).1, Metric.mem_ball_self (hr z hz), (hσ z hz).2⟩⟩
  obtain ⟨P, hP, hPEq⟩ := exists_comparison_factor hb hφ hψ hψ' hr hr'
  rw [H.differential_mass_eq_chart_deriv_mass L hσ hψ a hr.1, H.differential_mass_eq_chart_deriv_mass L hσ hψ' a' hr'.1]
  refine ChartCover2.mass_congr_off_null_image (((H.finite_zero_set_of_ne_zero _ (H.hData27 P) (H.exists_ne_zero P hP)).image _).measure_zero _)
    fun z hz => ?_
  obtain ⟨O, hO, hzMemO, hOMaps⟩ := hσ z hz.1
  have hpz : (fun _ => U.p z 0) = U.p z := funext fun i => by rw [Subsingleton.elim i 0]
  have hDiffAt : DifferentiableAt ℂ (fun (s : ℂ) (_ : Fin 1) => s) (U.p z 0) :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have hn : O ∈ 𝓝 fun _ => U.p z 0 := hO.1.mem_nhds (hpz ▸ hzMemO)
  have hd : ∀ y : A, DifferentiableAt ℂ (fun s => x (σ z fun _ => s) y) (U.p z 0) := fun y =>
    DifferentiableAt.comp (g := fun ξ => x (σ z ξ) y) (U.p z 0) (((H.hData27 y).1 O _ hO).differentiableAt hn) hDiffAt
  have key := hPEq (fun s => x (σ z fun _ => s)) (U.p z 0) _ _ ?_ (hd ψ).hasDerivAt (hd ψ').hasDerivAt ?_
  · rw [hpz, hOMaps] at key
    exact congrArg (‖·‖ₑ ^ 2) key
  · filter_upwards [hDiffAt.continuousAt hn] with s hs
    exact (H.proj _ (hO.2.2 _ hs).1).trans (congrFun (hO.2.2 _ hs).2 0)
  · rw [hpz, hOMaps]
    exact fun h => hz.2 ⟨hz.1, h⟩

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
