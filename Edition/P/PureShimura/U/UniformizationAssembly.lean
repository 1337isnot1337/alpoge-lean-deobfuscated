/- Reading edition
Combines chart, bound, frame and propagation statements to prove the uniformization
implication and the final branch implication, locating points in finite theta-coordinate
charts.
-/

import P.PureShimura.T.ThetaCoordinateDominanceBounds
import P.Siegel.F.FrameChartAndUniformizationAssembly
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.PureShimura.S.StructureConstantAdjointAlgebra
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FunctionalTranscendence
open Matrix Complex Filter Topology Metric Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization
open Siegel2 (NonzeroScalarProportional HasTranscendenceDegreeAtMost)
variable {D : Datum2} {M : ℕ}

theorem exists_chart_containing3 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯} (h : Siegel2.F.ImportedModel X θ 𝒯) {y : A} (hy : y ∈ X) {c₀ : κ}
    (h0 : θ y c₀ ≠ 0) : ∃ T ∈ 𝒯, ∃ 𝒰 : Finset κ, T ⊆ 𝒰 ∧ c₀ ∈ 𝒰 ∧ y ∈ nonvanishingLocus X θ 𝒰 := by
  classical
  obtain ⟨T, hT, n⟩ := h.ratIndicator y hy
  exact ⟨T, hT, insert c₀ T, Finset.subset_insert _ _, Finset.mem_insert_self _ _, hy, Finset.prod_ne_zero_iff.2 fun k hk =>
    (Finset.mem_insert.1 hk).elim (fun e => e ▸ h0) (Finset.prod_ne_zero_iff.1 n k)⟩

theorem uniformization_from_inputs (n1 : hNPos4) (t1 : Siegel2.HolomorphicTranscendenceDegreeRules) : UniformizationFromInputs := by
  intro chartBound_scale hPeriod hAnalyticComparison hComparisonAux core mon top hLocal ub conn D M κ _ θ 𝒯 hM h3 hB y c₀ arithmetic_action_preserves_curve h0
  classical
  obtain ⟨c, hc⟩ := chartBound_scale D
  obtain ⟨a₀, ρ₀, WeightControlled, AdmissibleSubspaceSequence, hWeightCtrl, h₁, h₂⟩ := hc M
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hSurj := fun t ht => c.bij.2 _ (arithmetic_action_preserves_curve.2.1 t ht)
  obtain ⟨A, hA⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have lin : ∀ t ∈ ball (0 : ℂ) 1, ∀ p, c.cd (y t) p = ∑ i, LinearMap.toMatrix' A p i * D.co D.y₀ (y t) i := fun t ht p =>
    (congrFun (LinearMap.congr_fun hA _) p).symm.trans (by
      rw [← (hSurj t ht).2.2]; exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p)
  have holomorphic : Siegel2.IsHolomorphicAtIdentity fun t => c.cd (y t) := fun p =>
    (DifferentiableOn.fun_sum fun i _ => (arithmetic_action_preserves_curve.1 i).const_mul _).congr fun t ht => lin t ht p
  have han : AnalyticOnNhd ℂ (fun t => c.cd (y t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (holomorphic p).analyticOnNhd isOpen_ball t ht
  obtain ⟨T, hT, 𝒰, s1, s2, hModelProp3⟩ := exists_chart_containing3 hB.model (arithmetic_action_preserves_curve.2.1 0 hz) (h0 0 hz)
  obtain ⟨U, -, hPos22, hx, -, -, zc, im⟩ := ub D c M a₀ ρ₀ WeightControlled AdmissibleSubspaceSequence h₁ h₂ hWeightCtrl κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  have m0 : c.cd (y 0) ∈ U.Ω := hPos22 ▸ ⟨(hSurj 0 hz).1, by rwa [Set.mem_preimage, (hSurj 0 hz).2.1]⟩
  obtain ⟨P, hP⟩ := zc ⟨_, m0⟩
  obtain ⟨f, hf⟩ := im _ m0
  obtain ⟨C, hConn⟩ := conn D c M a₀ ρ₀ WeightControlled AdmissibleSubspaceSequence h₁ h₂ hWeightCtrl κ θ 𝒯 U P c₀ f hM h3 hB hP
    (fun v hvMem => ⟨Finset.prod_ne_zero_iff.1 (hPos22.subset hvMem).2.2 _ s2, fun k => by rw [hx]; rfl⟩) _ m0 hf
  obtain ⟨s, t, ρ, a, hP, hind⟩ := hPeriod _ _ U (fun t => c.cd (y t)) C (han 0 hz) fun h => by
    obtain ⟨t, ht, n⟩ := arithmetic_action_preserves_curve.2.2
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht
    exact n ((hSurj t ht).2.1.symm.trans ((congrArg c.pt this).trans (hSurj 0 hz).2.1))
  have hBallSubRho : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  replace hP : FrameReduction C _ (min ρ 1) a := ⟨p0, hP.analytic.mono hBallSubRho, hP.mem.mono_left hBallSubRho, hP.analyticOnNhd_of_differentiableOn.mono hBallSubRho, fun Q h =>
    (n1 _).2 _ a (convex_ball _ _).isPreconnected hP.analyticOnNhd_of_differentiableOn hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.coordAnalytic p).imp fun _ x => ⟨x.1, fun w h => x.2 w (hBallSubRho h)⟩,
    fun p => (hP.exists_poly_eval_ne_zero p).imp fun _ x => ⟨x.1, fun w h => x.2 w (hBallSubRho h)⟩,
    fun i j => (hP.analytic_entries i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (hBallSubRho h)⟩⟩
  obtain ⟨R⟩ := hAnalyticComparison _ _ s t U _ C _ _ a hP
  obtain ⟨X⟩ := hComparisonAux _ _ s t U _ C _ _ a hP R
  obtain ⟨u, hu, S, Γ, 𝔥, E, -, hCastVal, cn, -, sec, -, lie, hLieProp, hE, hEval⟩ := core _ _ s t U _ C _ _ a hP X
  obtain ⟨V, hV⟩ := mon D c M a₀ ρ₀ WeightControlled AdmissibleSubspaceSequence h₁ h₂ hWeightCtrl _ _ _ S Γ hCastVal cn
  have hDeltaBall : ∀ u ∈ X.Δ, u ∈ ball (0 : ℂ) 1 := fun u h => ball_subset_ball (min_le_right _ _) (X.sub h)
  have hS := fun u (h : u ∈ X.Δ) => (congrArg c.pt (X.extensionCandidates u h)).trans (hSurj u (hDeltaBall u h)).2.1
  have hFinMod := (top D c M a₀ ρ₀ WeightControlled AdmissibleSubspaceSequence h₁ h₂ hWeightCtrl _ Γ V 𝔥 E _ (hSurj u (hDeltaBall u hu)).1 · hV lie hLieProp hEval rfl)
  replace hFinMod := hFinMod ⟨_, (sec _ (X.arithmetic_action_preserves_curve.maps hu)).1, congrArg c.pt (X.extensionCandidates u hu)⟩
  obtain ⟨hTraceLift, hTraceRest⟩ := hV.hConv2 _ ⟨_, (sec _ (X.arithmetic_action_preserves_curve.maps hu)).1, hS u hu⟩
  obtain ⟨hkAddTwo, hLower, hWeightedLe⟩ := hLocal D V y u arithmetic_action_preserves_curve (hDeltaBall u hu) hTraceLift.1 (mem_of_superset (X.arithmetic_action_preserves_curve.isOpen.mem_nhds hu)
    fun w hw => hTraceRest ⟨_, (sec _ (X.arithmetic_action_preserves_curve.maps hw)).1, hS w hw⟩)
  refine ⟨V, hkAddTwo, hWeightedLe, fun a' b ha hb => ?_⟩
  have h1 := card_le_of_transcendence_bound s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((t1 _ _ a' _ _ arithmetic_action_preserves_curve.1 holomorphic ha).2 fun p => ⟨Polynomial.X - Polynomial.C (∑ i, MvPolynomial.C (LinearMap.toMatrix' A p i) *
      MvPolynomial.X i), ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩, fun t ht => by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        lin t ht p]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_self]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_of_transcendence_bound s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u h => by
        rw [Sum.elim_inr, hConn, hx]
        exact congrArg (Siegel2.F.embed2 θ c₀ · (f p)) (hSurj u h).2.1⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [(hSurj u (hDeltaBall u hu)).2.1, ← hLower] at hFinMod
  rw [Fintype.card_coe] at hE
  omega

theorem final_branch_from_inputs : FinalBranchFromInputs := by
  intro chartBound_scale hFinMod hModel hStep hRoute mon ub D M κ _ θ 𝒯 hM h3 hB W hW
  obtain ⟨c, hc⟩ := chartBound_scale D
  obtain ⟨a, ρ, WeightControlled, AdmissibleSubspaceSequence, hWeightCtrl, h₁, h₂⟩ := hc M
  obtain ⟨-, -, -, -, holomorphic⟩ := hFinMod D c
  have hWs : ∀ y ∈ W, y ∈ D.X := fun y h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨pointInW, hy1⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hB.model.ne pointInW (hWs _ hy1))
  obtain ⟨T, hT, 𝒰, s1, s2, hModelProp3⟩ := exists_chart_containing3 hB.model (hWs _ hy1) h0
  obtain ⟨U, -, hPos22, hx, sep, -⟩ := ub D c M a ρ WeightControlled AdmissibleSubspaceSequence h₁ h₂ hWeightCtrl κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨hhom, hprime⟩ := hModel _ _ D.X θ 𝒰 _ s2
  obtain ⟨P, hP, hPCondition, hiff⟩ := hprime (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨pointInW, hy1, hModelProp3⟩
  have hxp : ∀ v, U.x v = ratioCoords2 θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  have hChartCoordEq : ∀ y ∈ nonvanishingLocus D.X θ 𝒰, c.cd y ∈ U.Ω ∧ U.x (c.cd y) = ratioCoords2 θ c₀ 𝒰 y := fun y h =>
    ⟨hPos22 ▸ ⟨(c.bij.2 y h.1).1, by rwa [Set.mem_preimage, (c.bij.2 y h.1).2.1]⟩, by rw [hxp, (c.bij.2 y h.1).2.1]⟩
  obtain ⟨n, i, Q, S, Γ, -, hcov, hconn, hS, hCoverConclusion⟩ := hRoute _ _ U P hP fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hPCondition hz
    exact ⟨_, (hChartCoordEq y hy).1, (hChartCoordEq y hy).2⟩
  have hO := fun p hp => hPos22.subset (hS p hp).1.2.1
  have ac := fun (γ : D.level2 M) p hp => (congrArg c.pt (act_of_mem γ (hO p hp).1)).trans (hWeightCtrl.point2 γ (hO p hp).1)
  obtain ⟨V, hV⟩ := mon D c M a ρ WeightControlled AdmissibleSubspaceSequence h₁ h₂ hWeightCtrl _ _ _ S Γ hcov hconn
  obtain ⟨Φ, hΦ, hPhiSpec⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at hPhiSpec
  have hPointMemW : ∀ p ∈ S, c.pt p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp).2).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => c.pt p.2.1) '' S, Φ, V, ?_, hΦ, ?_, fun y hy h0 => ?_, fun f f' hf hf' h => ?_, hV.hConv2,
    fun x hx => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hPointMemW p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, hPointMemW p hp, (hPhiSpec _ (hO p hp).2.1).2 ⟨(hO p hp).2, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (hPhiSpec _ (hWs y hy)).1 h0
    obtain ⟨p, hp, hpx⟩ := hCoverConclusion _ ((hiff _ h3).2 hy) h4
    obtain ⟨γ, -, hh⟩ := sep _ (hS p hp).1.2.1 _ (hChartCoordEq y h3).1 (hpx.trans (hChartCoordEq y h3).2.symm)
    exact ⟨γ.1, γ.2, _, ⟨p, hp, rfl⟩, (c.bij.2 y h3.1).2.1.symm.trans ((congrArg c.pt hh).trans (ac γ p hp))⟩
  · simp only [Set.forall_mem_image] at h ⊢
    exact hStep _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1)) (fun p => f' (c.pt p.2.1)) fun p hp =>
      ⟨((holomorphic f).1 hf _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl,
        ((holomorphic f').1 hf' _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl, h hp⟩
  · obtain ⟨m, t, γ, h1, h2⟩ := hV.span x hx
    have lv : ∀ j, γ j ∈ D.level2 M := fun j => (h1 j).elim fun δ z => z.2 ▸ δ.2
    refine ⟨m, t, γ, fun j => ⟨lv j, ?_⟩, Matrix.ext_of_mulVec_single fun k => L.ad_injective D.mem ?_⟩
    · obtain ⟨δ, hδ, e⟩ := h1 j
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hcov.exists_stabilize_of_monotone δ hδ p hp, (ac δ p hp).trans (congrArg (act2 · _) e)⟩
    · rw [L.ad_bracket_eq_commutator, h2, sum_mulVec, L.ad_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [smul_mulVec, L.ad_smul, sub_mulVec, one_mulVec, L.ad_sub, L.ad_mul_vec_eq_conjugate (HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (lv j))]
end PureShimura2.FunctionalTranscendence
