/- Reading edition
Combines affine point and cover conditions with openness of connected components and
restriction of regular functions to obtain the required realization.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

open Set Topology Filter Metric

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec)

private lemma is_section_mono_domain {X : Type} [TopologicalSpace X] {n : ℕ} {Ω Ω' : Set X} {p : X → ComplexVec n}
    {Δ : MvPolynomial (Fin n) ℂ} (h : Ω ⊆ Ω') {O : Set (ComplexVec n)} {σ : ComplexVec n → X}
    (hs : BranchedDomain.IsLocalSection ⟨Ω, p, Δ⟩ O σ) : BranchedDomain.IsLocalSection ⟨Ω', p, Δ⟩ O σ :=
  ⟨hs.1, hs.2.1, fun ζ hζ => ⟨h (hs.2.2 ζ hζ).1, (hs.2.2 ζ hζ).2⟩⟩

private lemma regular_restrict_domain {X : Type} [TopologicalSpace X] {n : ℕ} {Ω Ω' : Set X} {p : X → ComplexVec n}
    {Δ : MvPolynomial (Fin n) ℂ} (h : Ω ⊆ Ω') {f : X → ℂ} (hf : BranchedDomain.IsRegularFunction ⟨Ω', p, Δ⟩ f) :
    BranchedDomain.IsRegularFunction ⟨Ω, p, Δ⟩ f := by
  obtain ⟨hfLocal, a, C, hC⟩ := hf
  exact ⟨fun O σ hs => hfLocal O σ (is_section_mono_domain h hs), a, C, fun x hx => hC x (h hx)⟩

private lemma isOpen_component_of_finite_cover (hAddition3 : BranchedDomainBasicProperties) {X : Type} [TopologicalSpace X] {n : ℕ}
    (p : X → ComplexVec n) (Δ : MvPolynomial (Fin n) ℂ) (hU : BranchedDomain.IsFiniteCover ⟨univ, p, Δ⟩) (x : X) :
    IsOpen (connectedComponent x) := by
  have hL := hAddition3 n X ⟨univ, p, Δ⟩ hU
  have hp : Continuous p := continuousOn_univ.mp hL.1
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [connectedComponent_eq hy]
  have hΔ : MvPolynomial.eval (p y) Δ ≠ 0 := hU.2.1 y (mem_univ y)
  have hopen : IsOpen {ζ : ComplexVec n | MvPolynomial.eval ζ Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval Δ) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (p y) hΔ
  obtain ⟨σ, hσ, hbij⟩ := hL.2.2.1 (ball (p y) r) isOpen_ball (convex_ball _ _) hball
  obtain ⟨i, -, hi⟩ := (hbij (p y) (mem_ball_self hr)).surjOn ⟨mem_univ y, rfl⟩
  have hconn : IsPreconnected (σ i '' ball (p y) r) :=
    (convex_ball _ r).isPreconnected.image _ (hσ i).2.1
  have hsub : σ i '' ball (p y) r ⊆ connectedComponent y :=
    hconn.subset_connectedComponent ⟨p y, mem_ball_self hr, hi⟩
  have hLocalProp := hL.2.2.2.1 (ball (p y) r) (σ i) (hσ i) (p y) (mem_ball_self hr)
  simp only [hi, nhdsWithin_univ] at hLocalProp
  filter_upwards [hLocalProp, hp.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))]
    with z hz hzb
  exact hsub ⟨p z, hzb, hz⟩

theorem realization_from_affine_cover : AdaptedChartExistenceReduction := by
  intro hAddLaws hSetup discr_props cover_props cartier_derivation_eq_zero computable_iterated_row_schedule shift_props k K ι _ _ _ _ _ n ξ D u hM hξ hD
  obtain ⟨t, Δ, Z, hFibreInterp, hu⟩ := hSetup k K ι n ξ u hM hξ
  obtain ⟨-, -, hΔ, hZProp, -⟩ := discr_props k K n ξ t Δ Z hFibreInterp
  obtain ⟨hCoverFst, ⟨x⟩, hCoverProp⟩ := cover_props k K n ξ t Δ Z hFibreInterp
  have hDegResult := cartier_derivation_eq_zero k K n ξ t Δ Z hFibreInterp D hD
  have hRowSchedule := computable_iterated_row_schedule k K n ξ t Δ Z hFibreInterp
  have hShiftProps := shift_props k K n ξ t Δ Z hFibreInterp
  have hL := hAddLaws.hAddition3 n _ _ hCoverFst
  have hclosed := isClosed_connectedComponent (x := x)
  have hopen := isOpen_component_of_finite_cover hAddLaws.hAddition3 _ _ hCoverFst x
  have hsub : connectedComponentIn univ x ⊆ univ := subset_univ _
  refine ⟨primitiveAlgebra ξ t Δ, primitiveCover ξ t Δ (connectedComponentIn univ x), ⟨?_, hL.2.2.2.2.2.2.2 x (mem_univ x), ?_,
    rfl, fun s hs => regular_restrict_domain hsub (hCoverProp s hs), fun s hs j => ⟨(hDegResult s hs j).1, fun O τ hτ =>
      (hDegResult s hs j).2 O τ (is_section_mono_domain hsub hτ)⟩, hRowSchedule, hShiftProps _ ?_⟩, fun i => ?_⟩
  · exact Subalgebra.fg_def.mpr ⟨_, ((finite_range ξ).insert _).insert _, rfl⟩
  · rw [connectedComponentIn_univ]
    exact ⟨hclosed, hopen⟩
  · rw [connectedComponentIn_univ]
    exact ⟨hclosed, hopen⟩
  · obtain ⟨S, hS⟩ := hu i
    have hinv : (MvPolynomial.aeval ξ Δ)⁻¹ ∈ primitiveAlgebra ξ t Δ :=
      Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))
    have hmem := mul_mem hinv (hZProp S).1
    rwa [hS, inv_mul_cancel_left₀ hΔ] at hmem

end ArithmeticCore.MilnorWood2.ArithmeticModel
