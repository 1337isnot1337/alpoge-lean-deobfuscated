/- Reading edition
Constructs a smooth truncated negative reciprocal and rescales it to bound its
antiholomorphic derivative by a constant times ε⁻².
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace cutoff_construction_step

open Filter Topology Metric
open scoped ContDiff

def radialCutoff (w : ℂ) : ℝ := Real.smoothTransition (8 * ‖w‖ ^ 2 - 1)

def negCutoffDiv (w : ℂ) : ℂ := -((radialCutoff w : ℂ) * w⁻¹)

lemma cutoff_zero_of_norm_sq_lt {w : ℂ} (hw : ‖w‖ ^ 2 < 1 / 8) : radialCutoff w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma radial_cutoff_eq_one_of_half_le_norm {w : ℂ} (hw : 1 / 2 ≤ ‖w‖) : radialCutoff w = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

lemma contDiff_radial_cutoff : ContDiff ℝ ∞ radialCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)

lemma contDiff_truncated_reciprocal : ContDiff ℝ ∞ negCutoffDiv := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · have hU : IsOpen {u : ℂ | ‖u‖ ^ 2 < 1 / 8} :=
      isOpen_lt (continuous_norm.pow 2) continuous_const
    have hmem : w ∈ {u : ℂ | ‖u‖ ^ 2 < 1 / 8} := by simp [hw]
    have hEventuallyEq16 : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 w] negCutoffDiv := by
      filter_upwards [hU.mem_nhds hmem] with u hu
      simp [negCutoffDiv, cutoff_zero_of_norm_sq_lt hu]
    exact contDiffAt_const.congr_of_eventuallyEq hEventuallyEq16.symm
  · have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => (radialCutoff u : ℂ)) w :=
      (Complex.ofRealCLM.contDiff.comp contDiff_radial_cutoff).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun u : ℂ => u⁻¹) w := contDiffAt_inv ℝ hw
    exact (h1.mul h2).neg

lemma contDiff_scaled_reciprocal (ε : ℝ) : ContDiff ℝ ∞ (fun z : ℂ => ε⁻¹ • negCutoffDiv (ε⁻¹ • z)) :=
  (contDiff_truncated_reciprocal.comp (contDiff_const_smul ε⁻¹)).const_smul ε⁻¹

lemma one_add_mul_truncated_reciprocal (w : ℂ) : 1 + w * negCutoffDiv w = ((1 - radialCutoff w : ℝ) : ℂ) := by
  by_cases hw : w = 0
  · subst hw
    have : radialCutoff 0 = 0 := cutoff_zero_of_norm_sq_lt (by simp)
    simp [negCutoffDiv, this]
  · simp only [negCutoffDiv]
    have : w * -((radialCutoff w : ℂ) * w⁻¹) = -(radialCutoff w : ℂ) := by field_simp
    rw [this]; push_cast; ring

lemma dbar_zero_outside_half_disk {w : ℂ} (hw : 1 / 2 < ‖w‖) : Hyperbolic2.wirtingerDbar negCutoffDiv w 1 = 0 := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw; linarith
  have hU : IsOpen {u : ℂ | 1 / 2 < ‖u‖} := isOpen_lt continuous_const continuous_norm
  have hEventuallyEq16 : negCutoffDiv =ᶠ[𝓝 w] fun u => -u⁻¹ := by
    filter_upwards [hU.mem_nhds hw] with u hu
    simp [negCutoffDiv, radial_cutoff_eq_one_of_half_le_norm (le_of_lt hu)]
  have hd : HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => -u⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(-(w ^ 2)⁻¹))).restrictScalars ℝ) w :=
    ((hasDerivAt_inv hw0).neg).hasFDerivAt.restrictScalars ℝ
  rw [Hyperbolic2.wirtingerDbar, hEventuallyEq16.fderiv_eq, hd.fderiv]
  simp
  ring_nf
  simp [Complex.I_sq]

lemma exists_uniform_dbar_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ w, ‖Hyperbolic2.wirtingerDbar negCutoffDiv w 1‖ ≤ B := by
  have hc : Continuous fun w => fderiv ℝ negCutoffDiv w :=
    contDiff_truncated_reciprocal.continuous_fderiv (by simp)
  have hg : Continuous fun w => Hyperbolic2.wirtingerDbar negCutoffDiv w 1 := by
    unfold Hyperbolic2.wirtingerDbar
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ 1
  · exact (hC w (by simpa using hw)).trans (le_max_left _ _)
  · rw [dbar_zero_outside_half_disk (by linarith)]; simp

end cutoff_construction_step

theorem cutoff_construction_step : CutoffConstructionStep := by
  intro _
  obtain ⟨B, hB0, hB⟩ := TensorValuationExtension.cutoff_construction_step.exists_uniform_dbar_bound
  refine ⟨B, fun ε hε => ⟨fun z => ε⁻¹ • TensorValuationExtension.cutoff_construction_step.negCutoffDiv (ε⁻¹ • z), ?_, fun z => ?_⟩⟩
  · exact TensorValuationExtension.cutoff_construction_step.contDiff_scaled_reciprocal ε
  have key : 1 + z * (ε⁻¹ • TensorValuationExtension.cutoff_construction_step.negCutoffDiv (ε⁻¹ • z))
      = ((1 - TensorValuationExtension.cutoff_construction_step.radialCutoff (ε⁻¹ • z) : ℝ) : ℂ) := by
    rw [mul_smul_comm, ← smul_mul_assoc, TensorValuationExtension.cutoff_construction_step.one_add_mul_truncated_reciprocal]
  have hm := (TensorValuationExtension.cutoff_construction_step.contDiff_truncated_reciprocal.differentiable (by simp) (ε⁻¹ • z)).hasFDerivAt
  have hi : HasFDerivAt (fun x : ℂ => ε⁻¹ • x) (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_smul ε⁻¹
  have hh : HasFDerivAt (fun z => ε⁻¹ • TensorValuationExtension.cutoff_construction_step.negCutoffDiv (ε⁻¹ • z))
      (ε⁻¹ • (fderiv ℝ TensorValuationExtension.cutoff_construction_step.negCutoffDiv (ε⁻¹ • z)).comp
        (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
    (hm.comp z hi).const_smul ε⁻¹
  have hd : Hyperbolic2.wirtingerDbar (fun z => ε⁻¹ • TensorValuationExtension.cutoff_construction_step.negCutoffDiv (ε⁻¹ • z)) z 1
      = ((ε⁻¹) ^ 2 : ℝ) • Hyperbolic2.wirtingerDbar TensorValuationExtension.cutoff_construction_step.negCutoffDiv (ε⁻¹ • z) 1 := by
    rw [Hyperbolic2.wirtingerDbar, Hyperbolic2.wirtingerDbar, hh.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul]
    simp only [Complex.real_smul]
    push_cast
    ring
  refine ⟨?_, ?_, fun hz => ?_⟩
  · rw [key, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h0 := Real.smoothTransition.nonneg (8 * ‖ε⁻¹ • z‖ ^ 2 - 1)
    have h1 := Real.smoothTransition.le_one (8 * ‖ε⁻¹ • z‖ ^ 2 - 1)
    simp only [TensorValuationExtension.cutoff_construction_step.radialCutoff]
    constructor <;> linarith
  · rw [hd, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (ε⁻¹) ^ 2 * ‖Hyperbolic2.wirtingerDbar TensorValuationExtension.cutoff_construction_step.negCutoffDiv (ε⁻¹ • z) 1‖ ≤ (ε⁻¹) ^ 2 * B := by
          gcongr; exact hB _
      _ = B / ε ^ 2 := by field_simp
  · rw [key, TensorValuationExtension.cutoff_construction_step.radial_cutoff_eq_one_of_half_le_norm]
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [le_inv_mul_iff₀ hε]
      linarith

end ArithmeticCore.MilnorWood2.TensorValuationExtension
