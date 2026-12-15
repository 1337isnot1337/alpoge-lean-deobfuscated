/- Reading edition
Combines level bounds, monodromy Lie algebra results and stability inputs to produce
rational Lie algebras with dimension bounds along analytic arcs, including the identity
projection for equivariant covers.
-/

import Mathlib
import P.Siegel.L.LieAlgebraBoundAssembly
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem uniform_level_bound3 : levelBoundFromInputs := by
  intro c1 hAnalyticInput hSmallInput hSmall hScaledBound hTagCapacity hFrame hFrameBound t1 g m d1 d2 _ _ _ _ _ U v1 C α ρ a hP X
  obtain ⟨han, hDetAux, hHouseOneLe, hSmallAux, hRestrict⟩ := hSmall g m d1 d2 U v1 C α ρ a X
  have hSmallAtX := hSmallInput g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨hLeMul3, hu2, hsum, hSum19, hmem⟩ := hScaledBound (d1 ⊕ d2) (hNLeMul3 g) X.c a X.Δ X.D X.arithmetic_action_preserves_curve han hDetAux hHouseOneLe hSmallAux
  have hw0 : a hLeMul3 ∈ X.D := X.arithmetic_action_preserves_curve.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a hLeMul3), w ∈ X.D := X.arithmetic_action_preserves_curve.isOpenDomain.mem_nhds hw0
  have hCapacityAtX := hTagCapacity (d1 ⊕ d2) (hNLeMul3 g) X.c X.D _ X.arithmetic_action_preserves_curve.isOpenDomain X.arithmetic_action_preserves_curve.conv han hDetAux hmem ⟨a hLeMul3, hw0, hHouseOneLe hLeMul3 hu2⟩
  let σ : (d1 ⊕ d2 → ℂ) → StepFiber g (hNLeMul3 g × hNLeMul3 g) := fun w => (X.s w, fun e => X.hgZero2 w e.1 e.2)
  have hσ : ∀ w ∈ X.D, AnalyticAt ℂ σ w := fun w hw =>
    (X.analytic3 w hw).prod (analyticAt_pi_iff.2 fun e => X.coeff_mem6 e.1 e.2 w hw)
  have hSigmaPointwise : ∀ w ∈ X.D, MatchedBasic U X.Q w (σ w) := fun w hw =>
    ⟨(X.frameEquations w hw).1, C.sub (X.mem_props w hw).1, fun j => by
      have := (X.frameEquations w hw).2 j
      rw [← (hSmallAtX w hw).1] at this
      exact this⟩
  have hSigmaGraphMem : ∀ w ∈ X.D, (w, σ w) ∈ exists_two_coordinate_family U X.Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (X.arithmetic_action_preserves_curve.isOpenDomain.mem_nhds hw) hSigmaPointwise⟩
  obtain ⟨Γ, hΓ, hcov⟩ := hAnalyticInput g _ _ X.Q.h _ U.Γ (c1 g m _ _ U X.Q) (a hLeMul3, σ (a hLeMul3)) (hSigmaGraphMem _ hw0)
  have hgr : ∀ w ∈ X.D, (w, σ w) ∈ connectedComponentIn (exists_two_coordinate_family U X.Q) (a hLeMul3, σ (a hLeMul3)) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' X.D) := X.arithmetic_action_preserves_curve.conv.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a hLeMul3, σ (a hLeMul3))) ⟨_, hw0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact hSigmaGraphMem w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have hPos22 : ∀ p ∈ connectedComponentIn (exists_two_coordinate_family U X.Q) (a hLeMul3, σ (a hLeMul3)), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (hSigmaGraphMem _ hw0)
  have hg0 : matrixAnalyticOn ℂ X.hgZero2 {a hLeMul3} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.coeff_mem6 i j _ hw0
  have hWitness : ∀ i : d2, ev (sym (α hLeMul3)) (logDeriv2 X.c (.inr i) (a hLeMul3)) = 0 := fun i => by
    have hz := (hSmallAtX _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [hRestrict _ hw0 _ hz.2, ← (X.val hLeMul3 hu2).1]
    exact hFrame g _ X.hgZero2 X.σ _ _ hg0 (X.hAnalyticLeft _ hw0) (hD.mono fun w hw => (hSmallAtX w hw).2.1) (X.mem_props _ hw0).2.1 hz.1
  obtain ⟨E, hE, hEBound19⟩ := hFrameBound g d1 d2 (sym (α hLeMul3)) (fun i => logDeriv2 X.c i (a hLeMul3))
    (fun i => deriv (fun t => a t i) hLeMul3) hWitness hsum (X.sigma_equivariant hLeMul3 hu2)
  refine ⟨hLeMul3, hu2, _, Γ, _, E, hΓ, hcov, hconn, hPos22, fun w hw => ⟨hgr w hw, hmem w hw⟩, rfl, hSum19, ?_, hE, hEBound19⟩
  exact t1 g m _ U v1 C X.Q.h _ Γ _ X.s X.hgZero2 (a hLeMul3) hcov hconn.isPreconnected hΓ hPos22 (X.analytic3 _ hw0).continuousAt hg0
    (by rw [X.extensionCandidates hLeMul3 hu2]; exact (X.val hLeMul3 hu2).2.2)
    (hD.mono fun w hw => ⟨hgr w hw, (X.mem_props w hw).1, hCapacityAtX w hw⟩)

def PeriodicAnalyticData.identityProjection {g : ℕ} {d e : Type} [Fintype d] [Fintype e] (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g))
    (h : ∀ p ∈ S, p.2.1 ∈ heightSubmodule g) : PeriodicAnalyticData S Γ g where
  pr := id
  π := Γ.subtype
  hAnalytic2 := fun p hp => ⟨analyticAt_id, h p hp⟩
  stab := fun _ _ _ => rfl

theorem lie_bound_of_level_bound : bounded_projection_tensor_assembly := by
  intro hFirstCond core mon hRigidity routingDepth a3 hStepInput t2 g m d1 d2 _ _ _ U v1 C α ρ a hU hP X
  classical
  obtain ⟨hLeMul3, hu2, S, Γ, 𝔥, E, -, hcov, hconn, hPos22, hgr, -, hSum19, hGraphAux, hE, hEBound19⟩ :=
    core g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨𝔫, hn⟩ := mon g _ _ _ S Γ hcov hconn g (PeriodicAnalyticData.identityProjection S Γ fun p hp => hU (hPos22 p hp))
  have hAlphaMemImage : ∀ u ∈ X.Δ, α u ∈ (fun p : ParameterFiberPair g (d1 ⊕ d2) (hNLeMul3 g × hNLeMul3 g) =>
      (PeriodicAnalyticData.identityProjection S Γ fun p hp => hU (hPos22 p hp)).pr p.2.1) '' S := fun u hu =>
    ⟨_, (hgr _ (X.arithmetic_action_preserves_curve.maps hu)).1, X.extensionCandidates u hu⟩
  have hH : sym (α hLeMul3) ∈ siegelProof g := hU (C.sub (hP.mem (X.sub hu2)))
  refine ⟨hLeMul3, X.sub hu2, 𝔫, hn.sp, hn.normal _ (hAlphaMemImage _ hu2), ?_, ?_⟩
  · exact Filter.mem_of_superset (X.arithmetic_action_preserves_curve.isOpen.mem_nhds hu2) fun u hu => hn.diff _ (hAlphaMemImage u hu) _ (hAlphaMemImage _ hu2)
  · have hr : (PeriodicAnalyticData.identityProjection S Γ fun p hp => hU (hPos22 p hp)).π.range = Γ := Subgroup.range_subtype Γ
    have h2 := t2 g Γ 𝔥 (𝔫 : Set (MatrixFamily g ℚ)) hSum19
      (fun γ hγ b hb => hGraphAux γ hγ 𝔥 b hSum19 fun c hc => by
        have := 𝔥.neg_mem (hb c hc)
        rwa [neg_sub] at this)
      (fun c hc => ((hRigidity g Γ).2 c (hr ▸ hn.span c hc)).2)
    have h3 := a3 g (imagPartMatrix (α hLeMul3)) _ (hFirstCond g _ hH).2.1 ((routingDepth g 𝔫).2 hn.sp) (routingDepth g 𝔫).1 (hn.normal _ (hAlphaMemImage _ hu2))
    have h4 := hStepInput g _ hH (realSpan2 (𝔫 : Set (MatrixFamily g ℚ)) ⊓ pp (imagPartMatrix (α hLeMul3))) E inf_le_right
      (fun c hc => hEBound19 _ (h2 c (h3 hc)))
    omega

theorem arc_lie_bound_assembly : arcLieBoundAssembly := by
  intro routingDepth hPeriod hAnalyticComparison hComparisonAux hAdSumTripleMulZero hOrthogonalReduction g m _ U α C hU hα hnc
  obtain ⟨s, t, ρ, a, hP, hind⟩ := hPeriod g m U α C hα hnc
  obtain ⟨R⟩ := hAnalyticComparison g m s t U _ C α ρ a hP
  obtain ⟨X⟩ := hComparisonAux g m s t U _ C α ρ a hP R
  obtain ⟨hLeMul3, hu2, 𝔫, hLieAux, hLieCond, hEBound19, hdim⟩ := hOrthogonalReduction g m s t U _ C α ρ a hU hP X
  have h := hAdSumTripleMulZero g α (ball 0 ρ) _ (convex_ball 0 ρ).isPreconnected hP.analytic (fun u hu => hU (C.sub (hP.mem hu)))
    hLeMul3 hu2 hLieCond (routingDepth g 𝔫).1 hEBound19
  have h0 := h 0 (mem_ball_self hP.pos)
  refine ⟨𝔫, hLieAux, h0.1, ?_, s, hind, ?_⟩
  · refine Filter.mem_of_superset (ball_mem_nhds 0 hP.pos) fun u hu => ?_
    have := Submodule.sub_mem _ (h u hu).2.1 h0.2.1
    rwa [sub_sub_sub_cancel_right] at this
  · rw [h0.2.2]
    simpa using hdim

theorem monodromy_lie_algebra_of_inputs : AdmissibleSpanFromInputs := by
  intro hFirstCond hCoreInput hMonodromyInput hLieInput hMatrixAux3 hRigidity g d e _ _ h S Γ hcov hconn g' X
  set T := (fun p : ParameterFiberPair g d e => X.pr p.2.1) '' S with hT
  let A : Set (MatrixFamily g' ℚ) := {b | ∃ v ∈ T, ∃ v' ∈ T, ∃ l : ℝ →ₗ[ℚ] ℚ, b = (imagPartMatrix v - imagPartMatrix v').map l}
  obtain ⟨⟨L, hL⟩, hRigidityRel⟩ := hRigidity g' X.π.range
  have hle : LieSubalgebra.lieSpan ℚ (MatrixFamily g' ℚ) A ≤ L := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨q', hq', rfl⟩, l, rfl⟩
    refine (hL _).2 ⟨(hMatrixAux3 g' X.π.range _ l).2 ?_, (hMatrixAux3 g' X.π.range _ l).1 (hMonodromyInput g d e h S Γ hcov hconn g' X q hq q' hq')⟩
    have h1 : IsSymplecticLieSubalgebra (imagPartMatrix (X.pr q.2.1)) := (hFirstCond g' _ (X.hAnalytic2 q hq).2).2.1.2.1
    have h2 : IsSymplecticLieSubalgebra (imagPartMatrix (X.pr q'.2.1)) := (hFirstCond g' _ (X.hAnalytic2 q' hq').2).2.1.2.1
    unfold IsSymplecticLieSubalgebra at h1 h2 ⊢
    rw [transpose_sub, sub_mul, mul_sub, sub_add_sub_comm, h1, h2, sub_zero]
  have hdiff : ∀ v ∈ T, ∀ v' ∈ T,
      imagPartMatrix v - imagPartMatrix v' ∈ realSpan2 (LieSubalgebra.lieSpan ℚ (MatrixFamily g' ℚ) A : Set (MatrixFamily g' ℚ)) := fun v hWitness v' hv' =>
    (hLieInput g' _ _).2 fun l => Submodule.subset_span (LieSubalgebra.subset_lieSpan ⟨v, hWitness, v', hv', l, rfl⟩)
  refine ⟨LieSubalgebra.lieSpan ℚ (MatrixFamily g' ℚ) A, fun b hb => ((hL b).1 (hle hb)).1, hdiff, fun 𝔪 hm => ?_, ?_,
    fun b hb => ((hL b).1 (hle hb)).2⟩
  · rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨v, hWitness, v', hv', l, rfl⟩
    have := (hLieInput g' _ _).1 (hm v hWitness v' hv') l
    exact (Submodule.span_le (p := 𝔪.toSubmodule)).2 (fun _ hx => hx) this
  · rintro _ ⟨q, hq, rfl⟩ b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨s, k, hs, hk⟩ := (hRigidityRel c ((hL c).1 (hle hc)).2).1
      have := hk (imagPartMatrix (X.pr q.2.1))
      rw [← neg_sub, this]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ ?_)
      obtain ⟨δ, rfl⟩ := hs γ hγ
      rw [← ((hCoreInput g').2.2 _).2 _ (X.hAnalytic2 q hq).2, ← X.stab δ q hq]
      exact hdiff _ ⟨_, hcov.exists_stabilize_of_monotone δ.1 δ.2 q hq, rfl⟩ _ ⟨q, hq, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul t x _ hx =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ _ hx

end Siegel2.AnalyticUniformization
