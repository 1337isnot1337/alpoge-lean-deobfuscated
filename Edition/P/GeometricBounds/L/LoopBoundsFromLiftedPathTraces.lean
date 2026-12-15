/- Reading edition
Combines continuous path lifting through a covering map with lifted curve section facts
and trace estimates to derive the loop bound.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open MeasureTheory Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Order

private theorem exists_continuous_interval_lift {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {π : Z → X} {Ω : Set X} (hπ : IsCoveringMapOn π Ω) {x : ℝ → X} {l : ℝ} (hl : 0 < l)
    (hx : ContinuousOn x (Icc 0 l)) (hxMem20 : ∀ θ ∈ Icc 0 l, x θ ∈ Ω) (z₀ : Z) (hz₀ : π z₀ = x 0) :
    ∃ γ : ℝ → Z, Continuous γ ∧ ∀ θ ∈ Icc 0 l, π (γ θ) = x θ := by
  have hmem : ∀ t : unitInterval, l * (t : ℝ) ∈ Icc 0 l := fun t =>
    ⟨mul_nonneg hl.le t.2.1, mul_le_of_le_one_right hl.le t.2.2⟩
  let γ₁ : C(unitInterval, Ω) :=
    ⟨fun t => ⟨x (l * t), hxMem20 _ (hmem t)⟩,
      ((hx.comp_continuous (continuous_const.mul continuous_subtype_val) hmem).subtype_mk _)⟩
  have hz : π z₀ ∈ Ω := hz₀ ▸ hxMem20 0 ⟨le_rfl, hl.le⟩
  obtain ⟨Γ, hΓ, -⟩ := hπ.isCoveringMap_restrictPreimage.exists_path_lifts γ₁ ⟨z₀, hz⟩
    (Subtype.ext (by simp [γ₁, hz₀]))
  refine ⟨fun θ => (Γ (projIcc 0 1 zero_le_one (θ / l))).1, continuous_subtype_val.comp
    (Γ.continuous.comp (continuous_projIcc.comp (continuous_id.div_const l))), ?_⟩
  intro θ hθ
  have h2 : θ / l ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hθ.1 hl.le, (div_le_one hl).2 hθ.2⟩
  have h1 := congrArg Subtype.val (congrFun hΓ (projIcc 0 1 zero_le_one (θ / l)))
  simp only [Function.comp_apply, Set.restrictPreimage, γ₁, ContinuousMap.coe_mk,
    projIcc_of_mem _ h2, MapsTo.val_restrict_apply] at h1
  show π (Γ (projIcc 0 1 zero_le_one (θ / l))).1 = x θ
  rw [projIcc_of_mem _ h2, h1, mul_div_cancel₀ θ hl.ne']

theorem loop_bound_from_trace_estimates : LoopBoundFromTraceEstimates := by
  intro _ hPrior htrace X Z G T _ _ _ _ _ C π c w μ a u x η l m hC hπ hconn hl hx hη hxC hxl hm
  obtain ⟨ha, hμ, -⟩ := htrace X Z G T C π c w μ a u hC hπ hconn
  obtain ⟨-, -, -, hCover, hVanishSpec⟩ := hPrior X Z G C π hC hπ
  have h0 : (0 : ℝ) ∈ Icc 0 l := ⟨le_rfl, hl.le⟩
  have hlm : l ∈ Icc 0 l := ⟨hl.le, le_rfl⟩
  obtain ⟨z₀, hz₀⟩ := hπ.surj (x 0) (hxC 0 h0).1
  obtain ⟨γ, hγ, hγx⟩ :=
    exists_continuous_interval_lift hπ.covering hl hx (fun θ hθ => (hxC θ hθ).1) z₀ hz₀
  have hGammaMem : π (γ 0) ∈ C.Ω := (hγx 0 h0).symm ▸ (hxC 0 h0).1
  obtain ⟨g, hg, -⟩ := hπ.trans (γ 0) (γ l) hGammaMem (by rw [hγx l hlm, hγx 0 h0, hxl])
  obtain ⟨b, hb⟩ := hm γ hγ.continuousOn hγx g hg.symm
  set h : ℝ → ℝ := fun θ => u (γ θ) b with hh
  have hDiff2 : h l - h 0 = -m := by
    have hGMem : π (g • γ 0) ∈ C.Ω := (hπ.inv g (γ 0)).symm ▸ hGammaMem
    have e1 := hconn.shift (g • γ 0) b (g • b) m hGMem hb
    have e2 := hconn.inv g (γ 0) b hGammaMem
    simp only [hh, ← hg]
    linarith
  have hloc : ∀ pivot8 ∈ Icc 0 l, ∃ φ : ℂ → ℝ, (∀ᶠ θ in 𝓝[Icc 0 l] pivot8, h θ = φ (η θ)) ∧
      DifferentiableAt ℝ φ (η pivot8) ∧ ‖a (x pivot8) + fderiv ℝ φ (η pivot8)‖ ^ 2 ≤ μ (x pivot8) := by
    intro pivot8 hθ₀
    have hz : π (γ pivot8) ∈ C.Ω := (hγx pivot8 hθ₀).symm ▸ (hxC pivot8 hθ₀).1
    have hp : ∀ θ ∈ Icc 0 l, C.p (π (γ θ)) 0 = η θ := fun θ hθ => by
      rw [hγx θ hθ]; exact (hxC θ hθ).2
    obtain ⟨O, τ, hτ, hO, hNbhd⟩ := hCover (γ pivot8) hz
    rw [hp pivot8 hθ₀] at hO hNbhd
    have hLocalEq9 := ((hVanishSpec O τ hτ).2.1 (η pivot8) hO).1
    rw [hNbhd] at hLocalEq9
    have ht : Tendsto γ (𝓝[Icc 0 l] pivot8) (𝓝[π ⁻¹' C.Ω] (γ pivot8)) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun θ hθ => show π (γ θ) ∈ C.Ω from
          (hγx θ hθ).symm ▸ (hxC θ hθ).1⟩
    obtain ⟨-, -, hu1, hbound⟩ := hconn.leaf O τ hτ
    refine ⟨fun t => u (τ t) b, ?_, ((hu1 b).differentiableOn one_ne_zero (η pivot8) hO).differentiableAt
      (hτ.1.mem_nhds hO), ?_⟩
    · filter_upwards [ht.eventually hLocalEq9, self_mem_nhdsWithin] with θ e hθ
      rw [hp θ hθ] at e
      simp only [hh, e]
    · have := (hbound (η pivot8) hO).2.2 b
      rwa [hNbhd, hγx pivot8 hθ₀] at this
  have hDiff : Differentiable ℝ η := hη.differentiable one_ne_zero
  have hDerivCont : Continuous (deriv η) := hη.continuous_deriv le_rfl
  have hUIcc : uIcc 0 l = Icc 0 l := uIcc_of_le hl.le
  have hcont : ContinuousOn h (Icc 0 l) := fun pivot8 hθ₀ => by
    obtain ⟨φ, hLocalEq9, hφ, -⟩ := hloc pivot8 hθ₀
    exact (hφ.continuousAt.comp hDiff.continuous.continuousAt).continuousWithinAt.congr_of_eventuallyEq
      hLocalEq9 (hLocalEq9.self_of_nhdsWithin hθ₀)
  have hderiv : ∀ pivot8 ∈ Ioo 0 l, HasDerivAt h (deriv h pivot8) pivot8 ∧
      |a (x pivot8) (deriv η pivot8) + deriv h pivot8| ≤ √(μ (x pivot8)) * ‖deriv η pivot8‖ := by
    intro pivot8 hθ₀
    obtain ⟨φ, hLocalEq9, hφ, hb⟩ := hloc pivot8 (Ioo_subset_Icc_self hθ₀)
    have hEventuallyEq : h =ᶠ[𝓝 pivot8] φ ∘ η := by
      rwa [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hθ₀.1 hθ₀.2)] at hLocalEq9
    have hd : HasDerivAt h (fderiv ℝ φ (η pivot8) (deriv η pivot8)) pivot8 :=
      (hφ.hasFDerivAt.comp_hasDerivAt pivot8 (hDiff pivot8).hasDerivAt).congr_of_eventuallyEq hEventuallyEq
    rw [hd.deriv]
    refine ⟨hd, ?_⟩
    have hn : ‖a (x pivot8) + fderiv ℝ φ (η pivot8)‖ ≤ √(μ (x pivot8)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hb
    calc |a (x pivot8) (deriv η pivot8) + fderiv ℝ φ (η pivot8) (deriv η pivot8)|
        = ‖(a (x pivot8) + fderiv ℝ φ (η pivot8)) (deriv η pivot8)‖ := by
          rw [Real.norm_eq_abs, add_apply]
      _ ≤ ‖a (x pivot8) + fderiv ℝ φ (η pivot8)‖ * ‖deriv η pivot8‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ √(μ (x pivot8)) * ‖deriv η pivot8‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  have hmaps : MapsTo x (Icc 0 l) C.Ω := fun θ hθ => (hxC θ hθ).1
  have hContOn : ContinuousOn (fun θ => a (x θ) (deriv η θ)) (Icc 0 l) :=
    (ha.comp hx hmaps).clm_apply hDerivCont.continuousOn
  have hBc : ContinuousOn (fun θ => √(μ (x θ)) * ‖deriv η θ‖) (Icc 0 l) :=
    (hμ.comp hx hmaps).sqrt.mul (continuous_norm.comp hDerivCont).continuousOn
  have hA : IntervalIntegrable (fun θ => a (x θ) (deriv η θ)) volume 0 l :=
    (hUIcc ▸ hContOn).intervalIntegrable
  have hB : IntervalIntegrable (fun θ => √(μ (x θ)) * ‖deriv η θ‖) volume 0 l :=
    (hUIcc ▸ hBc).intervalIntegrable
  obtain ⟨boundC, hBoundC⟩ := isCompact_Icc.exists_bound_of_continuousOn hContOn
  obtain ⟨boundB, hBoundB⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  have hD : IntervalIntegrable (deriv h) volume 0 l := by
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).2
      (IntegrableOn.of_bound measure_Ioo_lt_top (stronglyMeasurable_deriv h).aestronglyMeasurable
        (boundB + boundC) (ae_restrict_of_forall_mem measurableSet_Ioo fun θ hθ => ?_))
    have e1 := (hderiv θ hθ).2
    have e2 := hBoundC θ (Ioo_subset_Icc_self hθ)
    have hBound := hBoundB θ (Ioo_subset_Icc_self hθ)
    rw [Real.norm_eq_abs] at e2 hBound ⊢
    have hLeAbs := le_abs_self (√(μ (x θ)) * ‖deriv η θ‖)
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have hIntegral : ∫ θ in (0 : ℝ)..l, deriv h θ = h l - h 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le hcont
      (fun θ hθ => (hderiv θ hθ).1) hD
  have hsum : (∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m =
      ∫ θ in (0 : ℝ)..l, (a (x θ) (deriv η θ) + deriv h θ) := by
    rw [intervalIntegral.integral_add hA hD, hIntegral, hDiff2, sub_eq_add_neg]
  rw [hsum]
  refine (intervalIntegral.abs_integral_le_integral_abs hl.le).trans ?_
  exact intervalIntegral.integral_mono_on_of_le_Ioo hl.le (hA.add hD).abs hB
    fun θ hθ => (hderiv θ hθ).2

end ArithmeticCore.MilnorWood2.Order
