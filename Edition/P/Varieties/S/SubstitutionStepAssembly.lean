/- Reading edition
Combines saturation, slope and core inputs into a substitution step bounding derivations
over finitely generated algebras.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.I.IteratedDerivativeMultilinearFrames
import P.Varieties.G.GramDeterminantContinuityAndExpansion
import P.Varieties.F.FiberIntegralsAndLowerBoundEstimates
import P.Varieties.A.AnalyticityOfPolynomialFamilies
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology SmoothHypersurfaces2 MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace ProjectiveVarieties2
open IteratedDerivativeFrames FiberIntegralEstimates

theorem bounded_of_chart_inputs : DirectionsIncluded → LocalAnalyticChartExists → chartDerivativeAndLocalization → HolomorphicSpecialization → IrreducibilityStatement → meanValueBoundOffHypersurface → Bounded2 := by
  intro _ hFormulaSet sl co hAux hScaleChain k E _ _ _ _ p m A₀ τ δ₀ δ₁ y hb hr hδ c
  obtain ⟨B₁, c₁, hB1Prop, hs⟩ := hFormulaSet k E p m A₀ τ δ₀ δ₁ y hb hr hδ
  obtain ⟨C, hC⟩ := hScaleChain p
  refine ⟨(c₁ + c) * (2 * p) + 2, ?_⟩
  rintro Δ A h δ σ J J' _ _ u u' θ ϑ ν G G' P B₀ hDeltaNeZero hA hShiftDeriv S ⟨B', c', hsup⟩ ⟨M, hM⟩ hFinal
  refine ⟨(1 + p) * (|C| * M * (B₁ * (1 + |B₀| * 2 ^ c)) ^ (2 * p) * 2 ^ ((c₁ + c) * (2 * p) + 2)), fun φ => ?_⟩
  obtain ⟨R, hRDef⟩ : ∃ R, R = 1 + ‖fun i => φ (Subalgebra.inclusion h (y i))‖ := ⟨_, rfl⟩
  have hOneLeR : 1 ≤ R := hRDef ▸ le_add_of_nonneg_right (norm_nonneg _)
  have hNormLeR : ∀ i, ‖φ (Subalgebra.inclusion h (y i))‖ ≤ R := fun i => hRDef ▸
    (norm_le_pi_norm (fun i => φ (Subalgebra.inclusion h (y i))) i).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨Φ₀, s₀, e₀, n₀⟩ := hs (φ.comp (Subalgebra.inclusion h)) R hOneLeR hNormLeR
  obtain ⟨un, Φ, s₁, e₁⟩ := (sl k E p m A₀ τ δ₀ δ₁ y hb hr hδ _ Φ₀ s₀).2 Δ A h hDeltaNeZero hA
  obtain ⟨hR1, r1, r2⟩ := inv_scale_bounds (B₀ := B₀) c₁ c hB1Prop hOneLeR
  have d0 : aeval (fun i => (φ.comp (Subalgebra.inclusion h)) (τ i)) Δ ≠ 0 := (un φ φ).1
  generalize (fun i => (φ.comp (Subalgebra.inclusion h)) (τ i)) = w₀ at s₀ e₀ n₀ s₁ e₁ d0
  have hEvalMap : ∀ w : Fin p → ℂ, eval w (map (algebraMap k ℂ) Δ) = aeval w Δ := fun w => eval_map _ w Δ
  obtain ⟨V, hVDef⟩ : ∃ V, V = {w ∈ Metric.ball w₀ (B₁ * (1 + |B₀| * 2 ^ c) * R ^ (c₁ + c))⁻¹ |
    eval w (map (algebraMap k ℂ) Δ) ≠ 0} := ⟨_, rfl⟩
  have hVOpen : IsOpen V := hVDef ▸ Metric.isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have sub : ∀ w ∈ V, w ∈ Metric.ball w₀ (B₁ * R ^ c₁)⁻¹ ∧ aeval w Δ ≠ 0 := fun w a => by
    rw [hVDef] at a
    exact ⟨Metric.ball_subset_ball r1 a.1, hEvalMap w ▸ a.2⟩
  have m₀ : w₀ ∈ V := hVDef ▸ ⟨Metric.mem_ball_self hR1, (hEvalMap w₀).symm ▸ d0⟩
  have sV : IsLocalSection (fun i => Subalgebra.inclusion h (τ i)) V Φ :=
    ⟨hVOpen, fun a => (s₁.2.1 a).mono sub, fun w a => s₁.2.2 w (sub w a)⟩
  have hPhiW0 : Φ w₀ = φ := (un _ _).2 ((e₁ w₀ (sub _ m₀).1 d0).trans e₀)
  have lo : ∀ w ∈ V, R / 2 ≤ 1 + ∑ i, ‖Φ w (Subalgebra.inclusion h (y i))‖ ^ 2 ∧
      ∀ i, ‖Φ w (Subalgebra.inclusion h (y i))‖ ≤ 2 * R := fun w a => hRDef ▸ low fun i => by
    have t := n₀ w (sub w a).1 i
    rw [← e₁ w (sub w a).1 (sub w a).2] at t
    exact t
  obtain ⟨hFirst, e'⟩ := iterate_eq_on_analytic_family (p := p) co S hVOpen sV.2.1
  have e : ∀ w ∈ V, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), iteratedFamilyDerivative ϑ (fun w => quarterMin (Φ w : A →+* ℂ) G')
      (fun w => P.quarterMin (Φ w : A →+* ℂ)) w v = iteratedDerivativeVector ϑ δ G' P (Φ w) v := fun w a j v =>
    e' δ w j v v fun i x => hShiftDeriv V Φ sV w a x (v i)
  have h1 := hC (fun w => ‖iteratedDerivativeVector ϑ δ G' P (Φ w) ![]‖ ^ 2) w₀ _ _
    (ν (quarterMin (Φ w₀ : A →+* ℂ) G') (P.quarterMin (Φ w₀ : A →+* ℂ)) * (B' * (2 * R) ^ c') ^ 2) _ hR1 r2 ((hEvalMap w₀).symm ▸ d0) fun w a b => by
      have hwMemV : w ∈ V := hVDef ▸ ⟨a, b⟩
      have n0 := norm_pos_iff.2 (IteratedDerivativeFrames.iteratedDerivative_ne_zero co S δ (Φ w))
      refine ⟨?_, by positivity, ?_, fun z => ?_⟩
      · obtain ⟨n, T, hTProp, -, holomorphic⟩ := S.iter.holomorphic p _ _ _ _ hFirst w hwMemV
        obtain ⟨η, hEtaHolo, eη⟩ := holomorphic 0 ![]
        refine ((continuousAt_norm hTProp hEtaHolo.continuousAt).pow 2).congr ?_
        filter_upwards [eη, hVOpen.mem_nhds hwMemV] with w' a b
        exact congrArg (fun t => ‖t‖ ^ 2) (a.symm.trans (e w' b _ _))
      · rw [← e w hwMemV, eq_of_locally_constant_on_preconnected (f := fun w => ν (quarterMin (Φ w : A →+* ℂ) G') (P.quarterMin (Φ w : A →+* ℂ))) (hVDef ▸ hAux p w₀ _ _)
          (S.iter.const p _ _ _ _ hFirst) m₀ hwMemV]
        refine S.iter.sup p _ _ _ _ hFirst w hwMemV _ fun x hxMem β h0 t ht => ?_
        have o := (on_gen_iff_mem_cone G' _ x).2 hxMem
        have hEvalNeZero : eval₂ (Φ w : A →+* ℂ) x (P.h β) ≠ 0 := eval_map (Φ w : A →+* ℂ) x (P.h β) ▸ h0
        simp only [pointToModel_map] at ht
        have q := hsup (Φ w) (2 * R) (by linarith) (lo w hwMemV).2 x o β hEvalNeZero t fun i =>
          ⟨fun a => (mem_tangent_map_iff (((S.patch.periodPoints2 ℂ _ x o).2 β hEvalNeZero).1 i) _).1 ((ht i).1 a), (ht i).2⟩
        simpa only [PatchPolynomials.quarterMin, eval_map] using q
      · have hEventuallyMem : ∀ᶠ s : ℂ in 𝓝 0, w + s • z ∈ V :=
          (by fun_prop : ContinuousAt (fun s : ℂ => w + s • z) 0).eventually_mem (hVOpen.mem_nhds (by simpa using hwMemV))
        refine FiberIntegralEstimates.hasLogSupport_of_eventuallyEq_of_le (S.iter.first p _ _ _ _ hFirst w hwMemV (e w hwMemV _ _ ▸ IteratedDerivativeFrames.iteratedDerivative_ne_zero co S δ (Φ w)) z)
          (hEventuallyMem.mono fun s a => by rw [e _ a]) (neg_le_neg ?_)
        rw [e w hwMemV, e w hwMemV, div_le_iff₀ (by positivity), ← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hFinal (Φ w) (2 * R) z (by linarith) (lo w hwMemV).2) 2
  rw [← hVDef, hPhiW0] at h1
  refine mul_le_of_volume_bounds (sq_nonneg _) (by positivity) hOneLeR h1 ?_ ?_
  · obtain ⟨D, x, β, hD, hm⟩ := S.iter.mass p _ _ _ _ hFirst ((S.ne φ).elim fun _ h => h.elim fun β _ => ⟨β⟩)
    refine le_trans ?_ (hM V Φ D x β sV fun i => ⟨(hD i).1, fun z a => ?_⟩)
    swap
    · obtain ⟨a1, a2, a3, hEventually, hLast⟩ := (hD i).2 z a
      exact ⟨a1, a2, eval_map (Φ z.1 : A →+* ℂ) (x i z) (P.h (β i)) ▸ a3, hEventually.mono fun _ b => (on_gen_iff_mem_cone G' _ _).2 b, hLast⟩
    have t := lintegral_fiber_tsum D (fun i z => ‖(P.quarterMin (Φ z.1 : A →+* ℂ)).liftValue (RingHom.id ℂ) (β i) (x i z)
      fun a => fderiv ℂ (x i) z (0, Pi.single a 1)‖ₑ ^ 2) (fun i => (hD i).1) fun i z a => by
        obtain ⟨a1, a2, a3, -⟩ := (hD i).2 z a
        have b := (((ProjectiveVarieties2.OperatorModel.analyticity_hypothesis_holds σ J J' p _ _ _ _ hFirst z.1 a1 (x i z) (β i)).2.2 a3).2
          fun a => fderiv ℂ (x i) z (0, Pi.single a 1)).continuousAt
        have b' : ContinuousAt (fun z => ((x i z, z.1), fun a : Fin σ.r × Fin σ.n => fderiv ℂ (x i) z (0, Pi.single a 1))) z :=
          (a2.continuousAt.prodMk continuousAt_fst).prodMk (continuousAt_pi.2 fun a =>
            a2.fderiv.continuousAt.clm_apply continuousAt_const)
        exact ((ENNReal.continuous_pow 2).continuousAt.comp (ContinuousAt.comp (f := fun z => ((x i z, z.1),
          fun a : Fin σ.r × Fin σ.n => fderiv ℂ (x i) z (0, Pi.single a 1))) b b').enorm).continuousWithinAt
    refine (mul_le_mul_left (((setLIntegral_mono' hVOpen.measurableSet fun w a => e w a _ _ ▸ hm w a).trans
      (setLIntegral_le_lintegral _ _)).trans_eq t) _).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (hD i).1 fun z a => ?_
    rw [chartValue_map]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (lo _ ((hD i).2 z a).1).1 _)) _
  · have t : ∑ i, ‖φ (Subalgebra.inclusion h (τ i))‖ ^ 2 ≤ ∑ _i : Fin p, R ^ 2 := Finset.sum_le_sum fun i _ => by
      obtain ⟨l, hl⟩ := hr.mem ⟨i, rfl⟩
      rw [← (Subtype.ext hl : y l = τ i)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hNormLeR l) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at t
    nlinarith [one_le_pow₀ (n := 2) hOneLeR]

end ProjectiveVarieties2
