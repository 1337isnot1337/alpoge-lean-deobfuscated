/- Reading edition
Shows a continuous function dependent on no variables is constant on a preconnected set,
and uses this with local analytic balls to prove the normalized evaluation bound.
-/

import P.PureShimura.A.AnalyticActionAlgebraicCoverFramework

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura2.FunctionalTranscendence
open Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization

private lemma constant_of_dependent_on_empty {d : Type} [IsEmpty d] {D : Set ℂ} (hD : IsPreconnected D)
    {ξ : ℂ → d → ℂ} {φ : ℂ → ℂ} (hφ : ContinuousOn φ D) (h : isAlgebraicOver D ξ φ) {w w' : ℂ}
    (hw : w ∈ D) (hw' : w' ∈ D) : φ w = φ w' := by
  obtain ⟨P, hP, hP2⟩ := h
  let e : d → ℂ := isEmptyElim
  have hξ : ∀ v, ξ v = e := fun v => Subsingleton.elim _ _
  have hinj : Function.Injective (MvPolynomial.eval e : MvPolynomial d ℂ →+* ℂ) := by
    intro x y hxy
    rw [MvPolynomial.eq_C_of_isEmpty x, MvPolynomial.eq_C_of_isEmpty y] at hxy ⊢
    simpa using hxy
  have hq : P.map (MvPolynomial.eval e) ≠ 0 := by
    intro hq
    apply hP
    apply Polynomial.map_injective _ hinj
    simpa using hq
  have hmaps : Set.MapsTo φ D ((P.map (MvPolynomial.eval e)).roots.toFinset : Set ℂ) := by
    intro v hV
    have := hP2 v hV
    rw [polyEvalAt, hξ v] at this
    simpa [Polynomial.mem_roots hq] using this
  exact hD.constant_of_mapsTo (Set.Finite.isDiscrete (Finset.finite_toSet _)) hφ hmaps hw hw'

theorem normalized_evaluation_bound_proof : EvaluationBoundFromTransfer := by
  intro n1 hN hAux hMid g m _ U α C hα hnc
  classical
  obtain ⟨r, hr, hAnalyticBall⟩ := hα.exists_ball_analyticOnNhd
  obtain ⟨ε, hε, hBallPreimage⟩ := Metric.mem_nhds_iff.1
    (hα.continuousAt.preimage_mem_nhds (C.isOpen.mem_nhds C.mem))
  set ρ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  set D : Set ℂ := ball 0 ρ
  have hAnalyticD : AnalyticOnNhd ℂ α D := hAnalyticBall.mono (ball_subset_ball (min_le_left _ _))
  have hMapsTo : Set.MapsTo α D C.W := fun u hu => hBallPreimage (ball_subset_ball (min_le_right _ _) hu)
  have hDOpen : IsOpen D := isOpen_ball
  have hDPreconn : IsPreconnected D := (convex_ball 0 ρ).isPreconnected
  have hZeroMem : (0 : ℂ) ∈ D := mem_ball_self hρ
  have hDNonempty : D.Nonempty := ⟨0, hZeroMem⟩
  have hxW : ∀ j, AnalyticOnNhd ℂ (fun v => U.x v j) C.W := fun j =>
    (analyticOnNhd_pi_iff.1 (U.hAnalytic2.mono C.sub)) j
  have hAnalyticComp : ∀ p, AnalyticOnNhd ℂ (fun u => α u p) D := fun p => analyticOnNhd_pi_iff.1 hAnalyticD p
  have hCoordAnalytic : ∀ j, AnalyticOnNhd ℂ (fun u => U.x (α u) j) D := fun j => (hxW j).comp hAnalyticD hMapsTo
  let F : ℂ → archimedeanSum g ⊕ archimedeanSum g → ℂ := fun u => Sum.elim (α u) (fun p => U.x (α u) (C.f p))
  have hF : ∀ i, AnalyticOnNhd ℂ (fun u => F u i) D := by
    rintro (p | p)
    · exact hAnalyticComp p
    · exact hCoordAnalytic (C.f p)
  let pulledG : ℂ → hNLeMul3 g × hNLeMul3 g → ℂ := fun u e => C.G (α u) e.1 e.2
  have hGf : ∀ e, AnalyticOnNhd ℂ (fun u => pulledG u e) D := by
    intro e u hu
    have hW := hMapsTo hu
    have hμ : AnalyticAt ℂ (fun u => (C.μ (α u))⁻¹) u :=
      ((C.analytic2 _ hW).comp (hAnalyticD u hu)).inv (C.ne _ hW).1
    have hG : AnalyticAt ℂ (fun u => C.baseForm (α u) e.1 e.2) u :=
      (C.entryAnalytic e.1 e.2 _ (C.sub hW)).comp (hAnalyticD u hu)
    have hEntryEq : (fun u => pulledG u e) = fun u => (C.μ (α u))⁻¹ * C.baseForm (α u) e.1 e.2 := by
      funext u
      simp [pulledG, LocalChartModel.G]
    rw [hEntryEq]
    exact hμ.mul hG
  obtain ⟨s, hsSpec, hsRest⟩ := (hMid ℂ (archimedeanSum g ⊕ archimedeanSum g) D F).1 hDNonempty
  have hFs : AnalyticOnNhd ℂ (fun u (i : s) => F u i.1) D :=
    analyticOnNhd_pi_iff.2 fun i => hF i.1
  have hsNonempty : Nonempty s := by
    rcases s.eq_empty_or_nonempty with h | h
    · exfalso
      subst h
      apply hnc
      filter_upwards [hDOpen.mem_nhds hZeroMem] with u hu
      funext p
      exact constant_of_dependent_on_empty hDPreconn (hAnalyticComp p).continuousOn (hsRest (.inl p)) hu hZeroMem
    · exact h.to_subtype
  obtain ⟨t, htSpec, htRest⟩ := (hMid ℂ (hNLeMul3 g × hNLeMul3 g) D pulledG).2 s (fun u (i : s) => F u i.1) hsSpec
  refine ⟨s, t, ρ, fun u => Sum.elim (fun i : s => F u i.1) (fun i : t => pulledG u i.1),
    ⟨hρ, hAnalyticD, hMapsTo, ?_, htSpec, hsNonempty, fun p => hsRest (.inl p), ?_, fun i j => htRest (i, j)⟩,
    (n1 s).2 D _ hDPreconn hFs hsSpec 0 hZeroMem⟩
  · refine analyticOnNhd_pi_iff.2 ?_
    rintro (i | i)
    · exact hF i.1
    · exact hGf i.1
  · intro j
    obtain ⟨R, ⟨v0, ⟨u0, hu0, rfl⟩, hv0Spec⟩, hR⟩ :=
      hN (archimedeanSum g) C.W (α '' D) (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen
        (analyticOnNhd_pi_iff.2 fun p => hxW (C.f p)) C.chart2 (hxW j).continuousOn (C.exists_poly_eval_ne_zero j)
        (Set.image_subset_iff.2 hMapsTo) (hDNonempty.image α)
    exact hAux ℂ s (archimedeanSum g) D (fun u (i : s) => F u i.1) (fun u p => U.x (α u) (C.f p))
      (fun u => U.x (α u) j) R hDOpen hDPreconn (fun i => hF i.1)
      (fun k => ⟨hF (.inr k), hsRest (.inr k)⟩) ⟨u0, hu0, hv0Spec⟩
      (fun u hu => hR (α u) ⟨u, hu, rfl⟩)

end PureShimura2.FunctionalTranscendence
