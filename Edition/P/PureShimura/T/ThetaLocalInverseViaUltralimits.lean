/- Reading edition
Proves analytic local invertibility of projective theta coordinates. Ultrafilter limits of
congruence translates are kept inside the domain, and the inverse function theorem is
applied to the chart.
-/

import P.PureShimura.R.RationalMatrixActionsAndCongruence
import P.PureShimura.T.ThetaCoordinateDominanceBounds
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.PureShimura.C.CayleyParametrizationOfDomain

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.Z.logT
open Matrix Filter Topology Metric PureShimura2.Datum2 PureShimura2.H PureShimura2.L PureShimura2.LinearGroup
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
variable {M : ℕ} {D : Datum2} {γ : IntGL D.n} {y : Vec2 D.n ℝ} {κ I : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {z : I → Vec2 D.n ℝ} {c₀ : κ} {u : κ → ℂ}

theorem proportional_normalized {x : Vec2 D.n ℝ} (h : NonzeroScalarProportional (θ x) (θ y)) : embed2 θ c₀ y = embed2 θ c₀ x := funext (ratio_eq_of_proportional2 h c₀)
theorem tendsto_arithmeticAction_within {l : Filter I} (g : γ ∈ D.level2 M) (t : Tendsto z l (𝓝[D.X] y)) :
    Tendsto (fun i => act2 γ (z i)) l (𝓝[D.X] act2 γ y) :=
  (((continuous_const.matrix_mulVec continuous_id : Continuous (act2 γ)).continuousWithinAt).tendsto_nhdsWithin
    fun _ => action_mem_domain2 g).comp t
theorem mul_inv_mem_iff_congr {N : ℕ} {β : IntGL D.n} (g : γ ∈ D.level2 N) (b : β ∈ D.level2 N) : γ * β⁻¹ ∈ D.level2 M ↔ sameValueAt M γ.1 β.1 := by
  refine ⟨fun h => ?_, fun h => mem_congruence_of_congr (mul_mem g (inv_mem b)) ?_⟩
  · have := sameValueAt_mul2 (congr_one_of_mem_congruence h) (congr_refl2 (A := β.1))
    rwa [one_mul, ← Units.val_mul, inv_mul_cancel_right] at this
  · have := sameValueAt_mul2 h (congr_refl2 (A := β⁻¹.1))
    rwa [β.mul_inv] at this
theorem weightLevelSet (M0 : 0 < M) (𝒰 : Ultrafilter I) {g : I → IntGL D.n} (h : ∀ᶠ i in (𝒰 : Filter I), g i ∈ D.level2 3) :
    ∃ γ ∈ D.level2 3, ∀ᶠ i in (𝒰 : Filter I), γ * (g i)⁻¹ ∈ D.level2 M := by
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨t, e⟩ := (𝒰.map fun i => (g i).1.map (Int.castRingHom (ZMod M))).eq_pure_of_finite
  have k : ∀ᶠ i in (𝒰 : Filter I), (g i).1.map (Int.castRingHom (ZMod M)) = t :=
    show {t} ∈ 𝒰.map fun i => (g i).1.map (Int.castRingHom (ZMod M)) by rw [e]; exact Ultrafilter.mem_pure.2 rfl
  obtain ⟨j, a, b⟩ := (h.and k).exists
  exact ⟨g j, a, (h.and k).mono fun i c => (mul_inv_mem_iff_congr a c.1).2 (congr_iff_reduce_eq2.2 (b.trans c.2.symm))⟩
variable (c : ThetaCoordinateChange D) (h : D.Base M θ 𝒯)
include c h
theorem continuous_level_four_map : ContinuousOn θ D.X := continuousOn_pi.2 fun k =>
  (((EntrywiseAnalyticAt.P.holomorphic_iff_chart c).1 (h.holomorphic k).1).continuousOn.comp c.hAnalytic2.2 fun y m => (c.bij.2 y m).1).congr fun y m =>
    (congrArg (θ · k) (c.bij.2 y m).2.1).symm
theorem limit_theta_nonzero_and_eq {l : Filter I} [l.NeBot] {x : I → Vec2 D.n ℝ} (m : y ∈ D.X) (t : Tendsto z l (𝓝[D.X] y))
    (n : ∀ᶠ i in l, θ (x i) c₀ ≠ 0 ∧ NonzeroScalarProportional (θ (x i)) (θ (z i))) (r : Tendsto (fun i => embed2 θ c₀ (x i)) l (𝓝 u)) :
    θ y c₀ ≠ 0 ∧ embed2 θ c₀ y = u := by
  have t1 := (continuous_level_four_map c h y m).tendsto.comp t
  have e : θ y = θ y c₀ • u := tendsto_nhds_unique_of_eventuallyEq t1 ((tendsto_pi_nhds.1 t1 c₀).smul r)
    (n.mono fun i a => funext fun b => (mul_div_cancel₀ _ ((ne_zero_iff_of_proportional3 a.2 c₀).2 a.1)).symm.trans (congrArg _ (ratio_eq_of_proportional2 a.2 c₀ b)))
  have n0 : θ y c₀ ≠ 0 := fun w => h.model.ne y m (by rw [e, w, zero_smul])
  exact ⟨n0, funext fun b => (div_eq_iff n0).2 ((congrFun e b).trans (mul_comm _ _))⟩
theorem exists_translates_converging_in_domain (M0 : 0 < M) (𝒰 : Ultrafilter I) (n : ∀ᶠ i in (𝒰 : Filter I), z i ∈ D.X ∧ θ (z i) c₀ ≠ 0)
    (r : Tendsto (fun i => embed2 θ c₀ (z i)) 𝒰 (𝓝 u)) {T : Finset κ} (hT : T ∈ 𝒯) (u0 : ∏ k ∈ T, u k ≠ 0) :
    ∃ (g : I → IntGL D.n) (y : Vec2 D.n ℝ), y ∈ D.X ∧ (∀ᶠ i in (𝒰 : Filter I), g i ∈ D.level2 M) ∧
      Tendsto (fun i => act2 (g i) (z i)) 𝒰 (𝓝[D.X] y) ∧ θ y c₀ ≠ 0 ∧ embed2 θ c₀ y = u := by
  obtain ⟨C, hC⟩ := ((eventually_all_finset T).2 fun k a => (tendsto_id.atTop_mul_const
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 u0 k a))).eventually_gt_atTop ‖u‖).exists
  obtain ⟨𝒞, fin, hCSpec, low⟩ := h.low
  choose! b hb using fun a ha => (low a ha).elim fun Θ x => FunctionalTranscendence.exists_norm_bound_of_dominant (θ := θ) c M0 hT subset_rfl C x.1 x.2
  obtain ⟨b₀, b1⟩ := (fin.image b).bddAbove
  have k : ∀ᶠ i in (𝒰 : Filter I), ∃ γ, γ ∈ D.level2 M ∧ act2 γ (z i) ∈ closedBall 0 b₀ ∩ D.X := by
    filter_upwards [n, (eventually_all_finset T).2 fun k a => r.norm.eventually_lt
      ((tendsto_pi_nhds.1 r k).norm.const_mul C) (hC k a)] with i a e
    obtain ⟨γ, g, s, s1, s2⟩ := hCSpec _ a.1
    have p : NonzeroScalarProportional (embed2 θ c₀ (z i)) (θ (z i)) := ⟨_, a.2, funext fun b => (mul_div_cancel₀ _ a.2).symm⟩
    exact ⟨γ, g, mem_closedBall_zero_iff.2 ((hb s s1 _ s2 fun k w => (FunctionalTranscendence.norm_dominance_iff_of_rel (theta_proportional_under_congruence h g a.1)).2
      ((FunctionalTranscendence.norm_dominance_iff_of_rel p).2 (e k w).le)).trans (b1 ⟨s, s1, rfl⟩)), action_mem_domain2 g a.1⟩
  obtain ⟨g, hg⟩ := k.choice
  obtain ⟨y, m, t⟩ := ((isCompact_closedBall 0 b₀).inter_right (cayley_param_bijection _ _ _ D.mem).2.2.2.1).ultrafilter_le_nhds
    (𝒰.map fun i => act2 (g i) (z i)) (le_principal_iff.2 (hg.mono fun _ a => a.2))
  have t' : Tendsto (fun i => act2 (g i) (z i)) 𝒰 (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2 ⟨t, hg.mono fun _ a => a.2.2⟩
  exact ⟨g, y, m.2, hg.mono fun _ a => a.1, t', limit_theta_nonzero_and_eq c h m.2 t'
    ((n.and hg).mono fun i a => ⟨a.1.2, theta_proportional_under_congruence h a.2.1 a.1.1⟩) r⟩
omit c h

theorem exists_int_lift_of_reduction (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (ci : Siegel2.AnalyticUniformization.InverseFunctionTheorem2) : BoundedResidueBasisDegree := by
  intro D M κ _ θ 𝒯 M0 _ h c c₀ v hvMem h0
  obtain ⟨-, -, -, -, holomorphic⟩ := hFinMod D c
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω := fun k => (holomorphic _).1 (h.holomorphic k).1
  obtain ⟨f, hf⟩ := FunctionalTranscendence.chart2 h hA hvMem h0
  obtain ⟨ψ, a1, a2, -⟩ := ci _ (fun y p => embed2 θ c₀ (c.pt y) (f p)) v
    (analyticAt_pi_iff.2 fun p => (hA _ v hvMem).div (hA _ v hvMem) h0) hf
  refine ⟨fun u => ψ (u ∘ f), AnalyticAt.comp (g := ψ) (f := fun u : κ → ℂ => u ∘ f) a1 (analyticAt_pi_iff.2 fun p =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => ℂ) (f p)).analyticAt _), a2, mem_iff_ultrafilter.2 fun 𝒰 le => ?_⟩
  by_cases e : ∀ᶠ u in (𝒰 : Filter (κ → ℂ)), ∃ x, x ∈ D.X ∧ θ x c₀ ≠ 0 ∧ embed2 θ c₀ x = u
  swap
  · exact (Ultrafilter.eventually_not.2 e).mono fun u a b => absurd b a
  obtain ⟨z, hz⟩ := e.choice
  obtain ⟨m, hmSpec⟩ := c.bij.1 v hvMem
  obtain ⟨T, hT, t0⟩ := h.model.ratIndicator _ m
  obtain ⟨g, y, hOneLeY, y2, hCubeAux, hNormDelta, hAuxEq⟩ := exists_translates_converging_in_domain c h M0 𝒰 (hz.mono fun _ a => ⟨a.1, a.2.1⟩)
    ((tendsto_id'.2 le).congr' (hz.mono fun u a => a.2.2.symm)) hT
    (Finset.prod_ne_zero_iff.2 fun k a => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 k a) h0)
  obtain ⟨β, b1, hBetaSpec⟩ := (h.sep _ hOneLeY _ m).1 (proportional_of_div_eq hNormDelta h0 fun b => (congrFun hAuxEq b).symm)
  have t := tendsto_arithmeticAction_within b1 hCubeAux
  rw [← hBetaSpec] at t
  have t' := (c.hAnalytic2.2 _ m).tendsto.comp t
  rw [hmSpec] at t'
  change ∀ᶠ u in (𝒰 : Filter (κ → ℂ)), _ → embed2 θ c₀ (c.pt (ψ (u ∘ f))) = u
  filter_upwards [hz, y2, t'.eventually a2] with u a b d _
  have w := action_mem_domain2 b a.1
  have k := (proportional_normalized (theta_proportional_under_congruence h b1 w)).trans ((proportional_normalized (theta_proportional_under_congruence h b a.1)).trans a.2.2)
  have p := (c.bij.2 _ (action_mem_domain2 b1 w)).2.1
  change ψ (embed2 θ c₀ (c.pt (c.cd (act2 β (act2 (g u) (z u))))) ∘ f) = c.cd (act2 β (act2 (g u) (z u))) at d
  rw [p, k] at d
  exact (congrArg (fun s => embed2 θ c₀ (c.pt s)) d).trans ((congrArg _ p).trans k)

end PureShimura2.Z.logT
