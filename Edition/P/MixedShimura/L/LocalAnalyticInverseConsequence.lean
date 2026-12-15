/- Reading edition
Uses a local analytic inverse for injective coordinate families to derive a consequence
about separated coordinate data on the uniformization domain.
-/

import Mathlib
import P.MixedShimura.A.AlgebraicFieldsAndLogDerivatives
import P.Siegel.E.EquivariantDerivativeAndAdmissibleAlgebra
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem local_inverse_consequence : CoordinateInverseReduction := by
  intro hLocalInput hUniformizationInput G m _ U f hsep v hV hinj
  obtain ⟨ψ, hψ, h1, -⟩ := hUniformizationInput _ (fun y p => U.x y (f p)) v
    (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.hAnalytic2 v hV) _) hinj
  obtain ⟨N, hN, hNOpen, hVMemN⟩ := _root_.eventually_nhds_iff.1 h1
  obtain ⟨K, hK1, hK2, hKSpec⟩ := U.proper _ (isCompact_closedBall (U.x v) 1)
  have hO : IsOpen {y | y ∈ U.Ω ∧ ∃ γ ∈ U.Γ, act5 γ y ∈ N} := isOpen_iff_mem_nhds.2 fun y ⟨hy, γ, hγ, h⟩ =>
    Filter.Eventually.and (U.isOpen.mem_nhds hy)
      ((((hLocalInput G y).2 γ (U.boundary_condition_of_approx γ hγ y hy)).1.continuousAt.eventually (hNOpen.mem_nhds h)).mono fun _ h => ⟨γ, hγ, h⟩)
  have hc := ((hK2.diff hO).image_of_continuousOn (U.hAnalytic2.continuousOn.mono fun _ h => hK1 h.1)).isClosed
  refine ⟨ψ, hψ, hN v hVMemN, ?_⟩
  filter_upwards [closedBall_mem_nhds (U.x v) one_pos, hc.isOpen_compl.mem_nhds (by
    rintro ⟨y, hy, h⟩
    obtain ⟨γ, hγ, h2⟩ := hsep y (hK1 hy.1) v hV h
    exact hy.2 ⟨hK1 hy.1, γ, hγ, h2 ▸ hVMemN⟩)]
  rintro _ h2 h3 ⟨y, hy, rfl⟩
  obtain ⟨γ, hγ, h4⟩ := hKSpec y hy h2
  obtain ⟨h5, δ, hδ, hDeltaActMemN⟩ : act5 γ y ∈ {y | y ∈ U.Ω ∧ ∃ γ ∈ U.Γ, act5 γ y ∈ N} :=
    by_contra fun h => h3 ⟨_, ⟨h4, h⟩, (U.exists_stabilize_of_monotone γ hγ y hy).2⟩
  rw [← (U.exists_stabilize_of_monotone γ hγ y hy).2, ← (U.exists_stabilize_of_monotone δ hδ _ h5).2]
  exact congrArg U.x (hN _ hDeltaActMemN)

end MixedShimura2.AnalyticUniformization
