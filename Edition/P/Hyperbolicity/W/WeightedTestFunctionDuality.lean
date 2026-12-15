/- Reading edition
Constructs a weighted conjugate sum of antiholomorphic derivatives of test functions and
proves its square integrability and conjugate linearity for the duality argument.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.W.WirtingerTestFunctionIntegration
import P.Hyperbolicity.O.OrthogonalComplementProjectionEstimate
import P.Hyperbolicity.W.WeightedDbarTestFunctionEstimate

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate InnerProductSpace

namespace ArithmeticCore.Hyperbolic2

variable {n : ℕ}


private lemma dbar_zero3 (y v : ComplexVec n) : wirtingerDbar (fun _ : ComplexVec n => (0 : ℂ)) y v = 0 := by
  simp [wirtingerDbar]

private lemma dbar_add2 {θ θ' : ComplexVec n → ℂ} {y : ComplexVec n} (h : DifferentiableAt ℝ θ y)
    (h' : DifferentiableAt ℝ θ' y) (v : ComplexVec n) :
    wirtingerDbar (fun z => θ z + θ' z) y v = wirtingerDbar θ y v + wirtingerDbar θ' y v := by
  have := fderiv_add h h'
  simp only [wirtingerDbar, show (fun z => θ z + θ' z) = θ + θ' from rfl, this, ContinuousLinearMap.add_apply]
  ring

private lemma dbar_const_mul (c : ℂ) {θ : ComplexVec n → ℂ} {y : ComplexVec n} (h : DifferentiableAt ℝ θ y)
    (v : ComplexVec n) : wirtingerDbar (fun z => c * θ z) y v = c * wirtingerDbar θ y v := by
  simp only [wirtingerDbar, show (fun z => c * θ z) = c • θ from rfl, fderiv_const_smul h c, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma continuous_dbar_of_smooth {θ : ComplexVec n → ℂ} (hθ : ContDiff ℝ ∞ θ) (v : ComplexVec n) :
    Continuous fun y => wirtingerDbar θ y v := by
  have h := hθ.continuous_fderiv (by simp)
  exact ((h.clm_apply continuous_const).add (continuous_const.mul (h.clm_apply continuous_const))).div_const 2

private lemma dbar_eq_zero_of_notMem_tsupport2 {θ : ComplexVec n → ℂ} {y : ComplexVec n} (hy : y ∉ tsupport θ) (v : ComplexVec n) :
    wirtingerDbar θ y v = 0 := by
  have : fderiv ℝ θ y = 0 := by
    have h := mt (fun h => tsupport_fderiv_subset (𝕜 := ℝ) h) hy
    exact image_eq_zero_of_notMem_tsupport h
  simp [wirtingerDbar, this]

private lemma memLp_two_mul_of_compact_support {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω) {u w : ComplexVec n → ℂ}
    (hu : ContinuousOn u Ω) (hw : Continuous w) (hwc : HasCompactSupport w) (hws : tsupport w ⊆ Ω) :
    MemLp (fun y => u y * w y) 2 (volume.restrict Ω) := by
  have hc : Continuous fun y => u y * w y := by
    refine continuous_of_tsupport fun y hy => ?_
    have hMem121 : y ∈ Ω := hws (tsupport_mul_subset_right hy)
    exact ((hu y hMem121).continuousAt (hOpen28.mem_nhds hMem121)).mul hw.continuousAt
  exact (hc.memLp_of_hasCompactSupport hwc.mul_left).restrict _

private def dualityWeight (φ ψ : ComplexVec n → ℝ) (y : ComplexVec n) : ℝ := Real.exp ((φ y - 2 * ψ y) / 2)

private lemma duality_weight_pos (φ ψ : ComplexVec n → ℝ) (y : ComplexVec n) : 0 < dualityWeight φ ψ y := Real.exp_pos _

private lemma continuousOn_duality_weight {Ω : Set (ComplexVec n)} {φ ψ : ComplexVec n → ℝ} (hφ : ContinuousOn φ Ω)
    (hψ : ContinuousOn ψ Ω) : ContinuousOn (dualityWeight φ ψ) Ω :=
  ((hφ.sub (continuousOn_const.mul hψ)).div_const 2).rexp

private def weightedConjDbarSum (φ ψ : ComplexVec n → ℝ) (θ : Fin n → ComplexVec n → ℂ) (y : ComplexVec n) : ℂ :=
  (dualityWeight φ ψ y : ℂ) * conj (∑ j, wirtingerDbar (θ j) y (restrictToVar j))

private lemma dbar_sum_zero_outside_tsupports {θ : Fin n → ComplexVec n → ℂ} {y : ComplexVec n} (hy : y ∉ ⋃ j, tsupport (θ j)) :
    ∑ j, wirtingerDbar (θ j) y (restrictToVar j) = 0 :=
  Finset.sum_eq_zero fun j _ => dbar_eq_zero_of_notMem_tsupport2 (fun h => hy (mem_iUnion.2 ⟨j, h⟩)) _

private lemma memLp_two_weighted_conj_dbar_sum {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω) {φ ψ : ComplexVec n → ℝ}
    (hφ : ContinuousOn φ Ω) (hψ : ContinuousOn ψ Ω) {θ : Fin n → ComplexVec n → ℂ} (hθ : ∀ j, isTestFunctionOn Ω (θ j)) :
    MemLp (weightedConjDbarSum φ ψ θ) 2 (volume.restrict Ω) := by
  have hK : IsCompact (⋃ j, tsupport (θ j)) := isCompact_iUnion fun j => (hθ j).2.1
  have hKc : IsClosed (⋃ j, tsupport (θ j)) := isClosed_iUnion_of_finite fun j => isClosed_tsupport _
  have hSuppSub : (⋃ j, tsupport (θ j)) ⊆ Ω := iUnion_subset fun j => (hθ j).2.2
  have hw : Continuous fun y => conj (∑ j, wirtingerDbar (θ j) y (restrictToVar j)) :=
    continuous_conj.comp (continuous_finsetSum _ fun j _ => continuous_dbar_of_smooth (hθ j).1 _)
  have hsupp : tsupport (fun y => conj (∑ j, wirtingerDbar (θ j) y (restrictToVar j))) ⊆ ⋃ j, tsupport (θ j) :=
    closure_minimal (fun y hy => by
      by_contra h
      exact hy (by simp [dbar_sum_zero_outside_tsupports h])) hKc
  exact memLp_two_mul_of_compact_support hOpen28 (continuous_ofReal.comp_continuousOn
    (continuousOn_duality_weight hφ hψ)) hw (hK.of_isClosed_subset (isClosed_tsupport _) hsupp)
    (hsupp.trans hSuppSub)

private lemma test_function_zero {Ω : Set (ComplexVec n)} : isTestFunctionOn Ω (0 : ComplexVec n → ℂ) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

private lemma test_function_add {Ω : Set (ComplexVec n)} {θ θ' : ComplexVec n → ℂ} (h : isTestFunctionOn Ω θ) (h' : isTestFunctionOn Ω θ') :
    isTestFunctionOn Ω fun z => θ z + θ' z :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, (tsupport_add θ θ').trans (union_subset h.2.2 h'.2.2)⟩

private lemma test_function_const_mul {Ω : Set (ComplexVec n)} (c : ℂ) {θ : ComplexVec n → ℂ} (h : isTestFunctionOn Ω θ) :
    isTestFunctionOn Ω fun z => c * θ z :=
  ⟨contDiff_const.mul h.1, h.2.1.mul_left, (tsupport_mul_subset_right).trans h.2.2⟩

private lemma weighted_conj_dbar_sum_add (φ ψ : ComplexVec n → ℝ) {θ θ' : Fin n → ComplexVec n → ℂ}
    (h : ∀ j, ContDiff ℝ ∞ (θ j)) (h' : ∀ j, ContDiff ℝ ∞ (θ' j)) (y : ComplexVec n) :
    weightedConjDbarSum φ ψ (fun j z => θ j z + θ' j z) y = weightedConjDbarSum φ ψ θ y + weightedConjDbarSum φ ψ θ' y := by
  simp only [weightedConjDbarSum, dbar_add2 ((h _).differentiable (by simp) y) ((h' _).differentiable (by simp) y),
    Finset.sum_add_distrib, map_add, mul_add]

private lemma weighted_conj_dbar_sum_conj_mul (φ ψ : ComplexVec n → ℝ) (c : ℂ) {θ : Fin n → ComplexVec n → ℂ}
    (h : ∀ j, ContDiff ℝ ∞ (θ j)) (y : ComplexVec n) :
    weightedConjDbarSum φ ψ (fun j z => conj c * θ j z) y = c * weightedConjDbarSum φ ψ θ y := by
  simp only [weightedConjDbarSum, dbar_const_mul _ ((h _).differentiable (by simp) y), ← Finset.mul_sum, map_mul,
    conj_conj]
  ring

private lemma continuous_mul_of_tsupport_subset {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω) {u w : ComplexVec n → ℂ}
    (hu : ContinuousOn u Ω) (hw : Continuous w) (hws : tsupport w ⊆ Ω) : Continuous fun y => u y * w y := by
  refine continuous_of_tsupport fun y hy => ?_
  have hMem121 : y ∈ Ω := hws (tsupport_mul_subset_right hy)
  exact ((hu y hMem121).continuousAt (hOpen28.mem_nhds hMem121)).mul hw.continuousAt

private lemma integral_norm_sq_eq_lp_norm_sq {Ω : Set (ComplexVec n)} (X : Lp ℂ 2 (volume.restrict Ω)) :
    ∫ a in Ω, ‖X a‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [← @inner_self_eq_norm_sq ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner X X)]
  exact integral_congr_ae (ae_of_all _ fun a => (inner_self_eq_norm_sq (𝕜 := ℂ) (X a)).symm)

private lemma tsupport_dbar_subset {θ : ComplexVec n → ℂ} (v : ComplexVec n) :
    tsupport (fun y => wirtingerDbar θ y v) ⊆ tsupport θ :=
  closure_minimal (fun y hy => by
    by_contra h
    exact hy (dbar_eq_zero_of_notMem_tsupport2 h v)) (isClosed_tsupport _)

private lemma integrable_mul_dbar_test {Ω : Set (ComplexVec n)} (hOpen28 : IsOpen Ω) {u θ : ComplexVec n → ℂ}
    (hu : ContinuousOn u Ω) (hθ : isTestFunctionOn Ω θ) (v : ComplexVec n) : Integrable fun y => u y * wirtingerDbar θ y v :=
  (continuous_mul_of_tsupport_subset hOpen28 hu (continuous_dbar_of_smooth hθ.1 v) ((tsupport_dbar_subset v).trans hθ.2.2)
    ).integrable_of_hasCompactSupport
    (show HasCompactSupport (fun y => wirtingerDbar θ y v) from
      hθ.2.1.of_isClosed_subset (isClosed_tsupport _) (tsupport_dbar_subset v)).mul_left

theorem weighted_test_duality_step : CombinedAuxiliaryConditionStep := by
  intro _ hW hSolve n Ω g F φ₀ φ ψ hOpen28 hD hφ hψ hCutoff hη hg hf
  obtain ⟨η, b, hEtaProp, hEtaBound9, hEtaRest⟩ := hη
  by_cases hM : mass2 Ω F (φ - 2 • ψ) = ⊤
  · exact ⟨fun _ => 0, differentiableOn_const _, by rw [hM]; simp⟩
  have hM' : mass2 Ω F (φ - 2 • ψ) < ⊤ := lt_top_iff_ne_top.2 hM
  have hOmegaMeas : MeasurableSet Ω := hOpen28.measurableSet
  have hφc : ContinuousOn φ Ω := hφ.continuousOn
  have hPsiCont : ContinuousOn ψ Ω := hψ.continuousOn
  have hgCont : ContinuousOn g Ω := hD.1.continuousOn
  have hwc : ContinuousOn (dualityWeight φ ψ) Ω := continuousOn_duality_weight hφc hPsiCont
  have hWeightSq : ∀ y, ((dualityWeight φ ψ y)⁻¹) ^ 2 = Real.exp (-(φ - 2 • ψ) y) := fun y => by
    simp only [dualityWeight, Pi.sub_apply, Pi.smul_apply, ← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hInvCont : ContinuousOn (fun y => (dualityWeight φ ψ y : ℂ)⁻¹) Ω :=
    (continuous_ofReal.comp_continuousOn hwc).inv₀ fun y _ => Complex.ofReal_ne_zero.2 (duality_weight_pos φ ψ y).ne'
  have hInvNorm : ∀ y, ‖(dualityWeight φ ψ y : ℂ)⁻¹‖ = (dualityWeight φ ψ y)⁻¹ := fun y => by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (duality_weight_pos φ ψ y)]
  have hMemLp : MemLp (fun y => g y * (dualityWeight φ ψ y : ℂ)⁻¹) 2 (volume.restrict Ω) := by
    have hcont : ContinuousOn (fun y => g y * (dualityWeight φ ψ y : ℂ)⁻¹) Ω := hgCont.mul hInvCont
    have hmeas : AEStronglyMeasurable (fun y => g y * (dualityWeight φ ψ y : ℂ)⁻¹) (volume.restrict Ω) :=
      hcont.aestronglyMeasurable hOmegaMeas
    refine (memLp_two_iff_integrable_sq_norm hmeas).2 ⟨hmeas.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)]
    have : ∫⁻ y in Ω, ENNReal.ofReal (‖g y * (dualityWeight φ ψ y : ℂ)⁻¹‖ ^ 2) =
        mass2 Ω (fun y => ‖g y‖ ^ 2) (φ - 2 • ψ) := by
      unfold mass2
      refine lintegral_congr fun y => ?_
      rw [norm_mul, mul_pow, hInvNorm, hWeightSq]
    rw [this]; exact hg
  set μ := volume.restrict Ω with hμ
  set G : Lp ℂ 2 μ := hMemLp.toLp _ with hG
  have hMemLpAll : ∀ θ : Fin n → ComplexVec n → ℂ, (∀ j, isTestFunctionOn Ω (θ j)) → MemLp (weightedConjDbarSum φ ψ θ) 2 μ :=
    fun θ hθ => memLp_two_weighted_conj_dbar_sum hOpen28 hφc hPsiCont hθ
  let V : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {x | ∃ θ : Fin n → ComplexVec n → ℂ, ∃ hθ : ∀ j, isTestFunctionOn Ω (θ j), x = (hMemLpAll θ hθ).toLp _}
      add_mem' := by
        rintro x x' ⟨θ, hθ, rfl⟩ ⟨θ', hThetaAlt, rfl⟩
        refine ⟨fun j z => θ j z + θ' j z, fun j => test_function_add (hθ j) (hThetaAlt j), ?_⟩
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y =>
          (weighted_conj_dbar_sum_add φ ψ (fun j => (hθ j).1) (fun j => (hThetaAlt j).1) y).symm)
      zero_mem' := by
        refine ⟨fun _ => 0, fun _ => test_function_zero, ?_⟩
        rw [← MemLp.toLp_zero]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => by
          simp [weightedConjDbarSum, show (0 : ComplexVec n → ℂ) = fun _ => 0 from rfl, dbar_zero3])
        exact MemLp.zero
      smul_mem' := by
        rintro c x ⟨θ, hθ, rfl⟩
        refine ⟨fun j z => conj c * θ j z, fun j => test_function_const_mul _ (hθ j), ?_⟩
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun y => (weighted_conj_dbar_sum_conj_mul φ ψ c (fun j => (hθ j).1) y).symm) }
  have hgd : ContDiffOn ℝ 1 g Ω := hD.1.of_le (by simp)
  have hInnerBound : ∀ x ∈ V, ‖⟪x, G⟫_ℂ‖ ^ 2 ≤ 2 * (mass2 Ω F (φ - 2 • ψ)).toReal * ‖x‖ ^ 2 := by
    rintro x ⟨θ, hθ, rfl⟩
    have hinner : ⟪(hMemLpAll θ hθ).toLp _, G⟫_ℂ = -∑ j, ∫ y, wirtingerDbar g y (restrictToVar j) * θ j y := by
      rw [MeasureTheory.L2.inner_def]
      calc ∫ y, ⟪((hMemLpAll θ hθ).toLp _ : Lp ℂ 2 μ) y, G y⟫_ℂ ∂μ
          = ∫ y in Ω, ∑ j, g y * wirtingerDbar (θ j) y (restrictToVar j) := by
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp (hMemLpAll θ hθ), MemLp.coeFn_toLp hMemLp] with y h1 h2
            rw [h1, h2, RCLike.inner_apply', weightedConjDbarSum, map_mul, conj_conj, Complex.conj_ofReal]
            have hc : (dualityWeight φ ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (duality_weight_pos φ ψ y).ne'
            rw [show ∀ a b c : ℂ, c * a * (b * c⁻¹) = b * a * c * c⁻¹ from fun a b c => by ring,
              mul_inv_cancel_right₀ hc, Finset.mul_sum]
        _ = ∑ j, ∫ y in Ω, g y * wirtingerDbar (θ j) y (restrictToVar j) :=
            integral_finsetSum _ fun j _ => (integrable_mul_dbar_test hOpen28 hgCont (hθ j) _).restrict
        _ = ∑ j, ∫ y, g y * wirtingerDbar (θ j) y (restrictToVar j) := Finset.sum_congr rfl fun j _ =>
            setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              rw [dbar_eq_zero_of_notMem_tsupport2 (fun h => hy ((hθ j).2.2 h)), mul_zero]
        _ = -∑ j, ∫ y, wirtingerDbar g y (restrictToVar j) * θ j y := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ =>
              WirtingerTestFunctionIntegration.integral_mul_dbar_eq_neg hOpen28 hgd (hθ j) _
    have hnorm : ‖((hMemLpAll θ hθ).toLp _ : Lp ℂ 2 μ)‖ ^ 2 =
        ∫ y in Ω, ‖∑ j, wirtingerDbar (θ j) y (restrictToVar j)‖ ^ 2 * Real.exp (φ y - 2 * ψ y) := by
      rw [← integral_norm_sq_eq_lp_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hMemLpAll θ hθ)] with y h1
      rw [h1, weightedConjDbarSum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (duality_weight_pos φ ψ y),
        Complex.norm_conj, mul_pow, dualityWeight, ← Real.exp_nat_mul, mul_comm]
      congr 2; push_cast; ring
    rw [hinner, norm_neg, hnorm]
    exact WeightedDbarDualEstimate.weighted_dbar_test_pairing_bound hW hOpen28 hD hφ hψ hCutoff η b hEtaProp hEtaBound9 hEtaRest hf hM' θ hθ
  set hL := Vᗮ.starProjection G with hReduction6
  have hLPerp : hL ∈ Vᗮ := Vᗮ.starProjection_apply_mem G
  have hbound : ‖G - hL‖ ^ 2 ≤ 2 * (mass2 Ω F (φ - 2 • ψ)).toReal :=
    OrthogonalProjectionBounds.sub_orthogonal_projection_sq_le V G _ (by positivity) hInnerBound
  have hOrth : ∀ θ, isTestFunctionOn Ω θ → ∀ j, ∫ y in Ω, (dualityWeight φ ψ y : ℂ) * hL y * wirtingerDbar θ y (restrictToVar j) = 0 := by
    intro θ hθ j
    have hθs : ∀ i, isTestFunctionOn Ω (if i = j then θ else 0) := fun i => by
      split_ifs
      · exact hθ
      · exact test_function_zero
    have hsum : ∀ y, ∑ i, wirtingerDbar (if i = j then θ else 0) y (restrictToVar i) = wirtingerDbar θ y (restrictToVar j) := fun y => by
      rw [Finset.sum_eq_single j (fun i _ hij => by
        rw [ite_eq_right_iff.2 (fun h => absurd h hij), show (0 : ComplexVec n → ℂ) = fun _ => 0 from rfl, dbar_zero3]) (by simp)]
      simp
    have h0 := (Submodule.mem_orthogonal V hL).1 hLPerp _ ⟨_, hθs, rfl⟩
    rw [MeasureTheory.L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hMemLpAll _ hθs)] with y h1
    rw [h1, RCLike.inner_apply', weightedConjDbarSum, hsum, map_mul, conj_conj, Complex.conj_ofReal]
    ring
  have hloc : LocallyIntegrableOn (fun y => (dualityWeight φ ψ y : ℂ) * hL y) Ω :=
    (locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp hL).locallyIntegrable
      (by norm_num))).continuousOn_mul (continuous_ofReal.comp_continuousOn hwc) hOpen28.isLocallyClosed
  obtain ⟨h, hdiff, hae⟩ := hSolve n Ω _ hOpen28 hloc hOrth
  refine ⟨h, hdiff, ?_⟩
  have hfin : mass2 Ω (fun y => ‖g y - h y‖ ^ 2) (φ - 2 • ψ) = ENNReal.ofReal (‖G - hL‖ ^ 2) := by
    rw [← integral_norm_sq_eq_lp_norm_sq, ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _))
      (ae_of_all _ fun _ => by positivity)]
    unfold mass2
    refine lintegral_congr_ae ?_
    filter_upwards [hae, Lp.coeFn_sub G hL, MemLp.coeFn_toLp hMemLp] with y h1 h2 h3
    have hc : (dualityWeight φ ψ y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (duality_weight_pos φ ψ y).ne'
    have hLEq : hL y = h y * (dualityWeight φ ψ y : ℂ)⁻¹ := by
      rw [← h1]; field_simp
    have hGEq : G y = g y * (dualityWeight φ ψ y : ℂ)⁻¹ := h3
    rw [h2]
    simp only [Pi.sub_apply]
    rw [hGEq, hLEq, ← sub_mul, norm_mul, mul_pow, hInvNorm, hWeightSq]
    rfl
  rw [hfin]
  calc ENNReal.ofReal (‖G - hL‖ ^ 2) ≤ ENNReal.ofReal (2 * (mass2 Ω F (φ - 2 • ψ)).toReal) :=
        ENNReal.ofReal_le_ofReal hbound
    _ = 2 * mass2 Ω F (φ - 2 • ψ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hM]; simp

end ArithmeticCore.Hyperbolic2
