/- Reading edition
Shows that connected components are neighbourhoods within the domain and that combination
systems are preserved when restricting to the component through a point.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open Filter Topology

namespace ArithmeticCore.MilnorWood2.Core.FiniteBaseLocusGivesSystem.ComponentRestriction

variable {X : Type} [TopologicalSpace X] {n : ℕ}

theorem connected_component_in_mem_nhds_within (hS : BranchedDomainBasicProperties) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {x : X}
    (hx : x ∈ U.Ω) : connectedComponentIn U.Ω x ∈ 𝓝[U.Ω] x := by
  have hSU := hS n X U hU
  have hΔ : MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1 x hx
  have hopen : IsOpen {ξ : Hyperbolic2.ComplexVec n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (U.p x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := hSU.2.2.1 (Metric.ball (U.p x) ε) Metric.isOpen_ball (convex_ball _ _)
    (fun ξ hξ => hball hξ)
  have hxf : x ∈ U.stableLead (U.p x) := ⟨hx, rfl⟩
  obtain ⟨i, -, hi⟩ := (hbij (U.p x) (Metric.mem_ball_self hε)).surjOn hxf
  have hloc := hSU.2.2.2.1 _ (σ i) (hσ i) (U.p x) (Metric.mem_ball_self hε)
  simp only at hi
  rw [hi] at hloc
  have hpx : ∀ᶠ y in 𝓝[U.Ω] x, U.p y ∈ Metric.ball (U.p x) ε :=
    (hSU.1 x hx).tendsto.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  have hconn : IsPreconnected (σ i '' Metric.ball (U.p x) ε) :=
    (convex_ball (U.p x) ε).isPreconnected.image _ (hσ i).2.1
  have hsub : σ i '' Metric.ball (U.p x) ε ⊆ connectedComponentIn U.Ω x :=
    hconn.subset_connectedComponentIn ⟨U.p x, Metric.mem_ball_self hε, hi⟩
      (by rintro _ ⟨ξ, hξ, rfl⟩; exact ((hσ i).2.2 ξ hξ).1)
  filter_upwards [hloc, hpx] with y hy hyb
  exact hsub ⟨U.p y, hyb, hy⟩

theorem combination_system_restrict_component (hS : BranchedDomainBasicProperties) {U : BranchedDomain X (n + 1)} (hU : U.IsFiniteCover) {c μ : ℕ} {x : X} (hx : x ∈ U.Ω)
    (h : U.CombinationSystem c x μ) : (U.comp x).CombinationSystem c x μ := by
  set K := connectedComponentIn U.Ω x
  have hKSubOmega : K ⊆ U.Ω := connectedComponentIn_subset _ _
  have hK : K ∈ 𝓝[U.Ω] x := connected_component_in_mem_nhds_within hS hU hx
  obtain ⟨c', hc'⟩ := h
  refine ⟨c', fun l => ?_⟩
  obtain ⟨F, hF, hind⟩ := hc' l
  refine ⟨fun i => K.indicator (F i), fun i => ?_, fun a ha => hind a ?_⟩
  · obtain ⟨hHolo, -, C, hC⟩ := hF i
    refine ⟨fun O σ hσ => ?_, fun y hy => Set.indicator_of_notMem hy _, C, fun y hy => ?_⟩
    · have hSigmaGood : U.IsLocalSection O σ := ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hKSubOmega (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩
      refine (hHolo O σ hSigmaGood).congr fun ξ hξ => ?_
      simp only [Function.comp_apply]
      exact Set.indicator_of_mem (hσ.2.2 ξ hξ).1 _
    · have hyK : y ∈ K := hy
      show ‖K.indicator (F i) y‖ ^ 2 ≤ C * Real.exp (((l * c + c' : ℕ) : ℝ) * U.α y)
      rw [Set.indicator_of_mem hyK]
      exact hC y (hKSubOmega hyK)
  · obtain ⟨C, hC⟩ := ha
    refine ⟨C, ?_⟩
    filter_upwards [nhdsWithin_le_of_mem hK hC, hK] with z hz hAlgebraic
    have heq : (∑ i, a i • fun y => K.indicator (F i) y) z = (∑ i, a i • F i) z := by
      simp only [Finset.sum_apply, Pi.smul_apply, Set.indicator_of_mem hAlgebraic]
    rw [← heq]
    exact hz

end ArithmeticCore.MilnorWood2.Core.FiniteBaseLocusGivesSystem.ComponentRestriction
