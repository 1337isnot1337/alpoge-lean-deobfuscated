/- Reading edition
Shows the antiholomorphic derivative vanishes for holomorphic and constant maps, expands
complex linear functionals in coordinates, and assembles a uniform constant bound from
logarithmic and analytic inputs.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace uniform_constant_of_log_input

open Hyperbolic2 (ComplexVec normSq2 leviForm2 exists_conjugating wirtingerDbar restrictToVar)
open MeasureTheory Metric Set Filter Topology
open scoped ComplexConjugate ContDiff

theorem dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (v : ℂ) :
    wirtingerDbar f z v = 0 := by
  unfold Hyperbolic2.wirtingerDbar
  rw [hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
  ring

theorem dbar_const {m : ℕ} (c : ℂ) (y v : ComplexVec m) : wirtingerDbar (fun _ => c) y v = 0 := by
  simp [Hyperbolic2.wirtingerDbar]

theorem dbar_eq_zero_outside_half_ball {h : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ z : ℂ, ε / 2 ≤ ‖z‖ → 1 + z * h z = 0) {z : ℂ} (hz' : ε / 2 < ‖z‖) :
    wirtingerDbar h z 1 = 0 := by
  have hzNe : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz'
    linarith
  have hEventuallyEq : h =ᶠ[𝓝 z] fun w => -w⁻¹ := by
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hz'] with w hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw
      linarith
    have := hz w hw.le
    field_simp
    linear_combination this
  have hd : DifferentiableAt ℂ (fun w : ℂ => -w⁻¹) z := (differentiableAt_inv hzNe).neg
  have := dbar_eq_zero_of_differentiableAt hd 1
  unfold Hyperbolic2.wirtingerDbar at this ⊢
  rwa [hEventuallyEq.fderiv_eq]

theorem dbar_basis_eq_zero_of_differentiableAt (hF : FirstOrderComplexCalculus) {m : ℕ} {f : ComplexVec m → ℂ} {y : ComplexVec m}
    (hf : DifferentiableAt ℂ f y) (j : Fin m) : wirtingerDbar f y (restrictToVar j) = 0 := by
  have := (hF.holomorphic_criterion m f y (hf.restrictScalars ℝ)).1 hf
  exact congrFun this j

theorem clm_eq_sum_coord_mul {m : ℕ} (F : ComplexVec m →L[ℂ] ℂ) (w : ComplexVec m) :
    F w = ∑ j, w j * F (restrictToVar j) := by
  conv_lhs => rw [show w = ∑ j, w j • restrictToVar j by
    ext i
    simp [Hyperbolic2.restrictToVar, Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul]

theorem extension_bound_of_cutoff_and_log_estimates : DeriveTubeCutoffCorrection := by
  intro K hShiftAnalytic hBound hLog
  obtain ⟨c0, hc0⟩ := hBound
  refine ⟨4 * c0 ^ 2, ?_⟩
  intro n Y _ _ C a g ε hC hε hg
  obtain ⟨h, hh, hhBound⟩ := hc0 ε hε
  have hF : FirstOrderComplexCalculus := K.first
  have hAnalytic : ∀ z, AnalyticAt ℂ (affineGraphEquation a) z := fun z => ((hShiftAnalytic n a).1 z).1
  have hDiffC : ∀ z, DifferentiableAt ℂ (affineGraphEquation a) z := fun z => (hAnalytic z).differentiableAt
  have hDiffR : ∀ z, DifferentiableAt ℝ (affineGraphEquation a) z := fun z => (hDiffC z).restrictScalars ℝ
  have hlc : Continuous (affineGraphEquation a) := continuous_iff_continuousAt.2 fun z => (hDiffC z).continuousAt
  have hContDiff : ∀ z, ContDiffAt ℝ ∞ (affineGraphEquation a) z := fun z => ((hAnalytic z).contDiffAt).restrict_scalars ℝ
  have hhDiff : ∀ z, DifferentiableAt ℝ h z := fun z => hh.differentiable (by simp) z
  have hCompContDiff : ∀ z, ContDiffAt ℝ ∞ (fun z => h (affineGraphEquation a z)) z := fun z => hh.contDiffAt.comp z (hContDiff z)
  have hCompDiff : ∀ z, DifferentiableAt ℝ (fun z => h (affineGraphEquation a z)) z := fun z => (hhDiff _).comp z (hDiffR z)
  have hDbarZero : ∀ z : ℂ, ε / 2 < ‖z‖ → wirtingerDbar h z 1 = 0 :=
    fun z hz => dbar_eq_zero_outside_half_ball hε (fun w hw => (hhBound w).2.2 hw) hz
  have hchain : ∀ y (j : Fin (n + 1)), wirtingerDbar (fun z => h (affineGraphEquation a z)) y (restrictToVar j) =
      wirtingerDbar h (affineGraphEquation a y) 1 * conj (fderiv ℂ (affineGraphEquation a) y (restrictToVar j)) :=
    fun y j => hF.chain (n + 1) h (affineGraphEquation a) y (restrictToVar j) (hhDiff _) (hDiffC y)
  have hGerm := K.germ (n + 1) Y C hC
  have hSo : IsOpen (C.base ∩ {z | ‖affineGraphEquation a z‖ < ε}) :=
    hC.isOpen.inter (isOpen_lt (continuous_norm.comp hlc) continuous_const)
  have hGermRestr := K.germ (n + 1) Y _ (hGerm.restrict _ hSo inter_subset_left)
  have hgA : ∀ x ∈ C.domain4, ‖affineGraphEquation a (C.p x)‖ < ε →
      AnalyticAt ℂ (fun z => g (C.sec x z)) (C.p x) :=
    fun x hx hlt => (hGermRestr.holomorphic_criterion g hg).2.1 x (show C.p x ∈ C.base ∩ {z | ‖affineGraphEquation a z‖ < ε} from ⟨hx, hlt⟩)
  have hEventuallyGt : ∀ y, ε ≤ ‖affineGraphEquation a y‖ → ∀ᶠ ξ in 𝓝 y, ε / 2 < ‖affineGraphEquation a ξ‖ := fun y hy =>
    continuousAt_const.eventually_lt (continuous_norm.comp hlc).continuousAt (by linarith)
  refine ⟨fun x => (1 + affineGraphEquation a (C.p x) * h (affineGraphEquation a (C.p x))) * g x,
    fun x j => g x * wirtingerDbar h (affineGraphEquation a (C.p x)) 1 * conj (fderiv ℂ (affineGraphEquation a) (C.p x) (restrictToVar j)),
    ?_, ?_, ?_⟩
  · intro x hx
    have hsn := hGerm.secLocal x hx
    by_cases hlt : ‖affineGraphEquation a (C.p x)‖ < ε
    · refine ⟨fun z => g (C.sec x z) * h (affineGraphEquation a z), ?_⟩
      filter_upwards [(hgA x hx hlt).eventually_analyticAt, hsn] with ξ hAnalytic60 hξ
      refine ⟨(hAnalytic60.contDiffAt.restrict_scalars ℝ).mul (hCompContDiff ξ), ?_⟩
      funext j
      have hA : DifferentiableAt ℝ (fun z => g (C.sec x z)) ξ :=
        hAnalytic60.differentiableAt.restrictScalars ℝ
      show wirtingerDbar _ ξ (restrictToVar j) = g (C.sec x ξ) * wirtingerDbar h (affineGraphEquation a (C.p (C.sec x ξ))) 1 *
        conj (fderiv ℂ (affineGraphEquation a) (C.p (C.sec x ξ)) (restrictToVar j))
      rw [(hF.ring (n + 1) (fun z => g (C.sec x z)) (fun z => h (affineGraphEquation a z)) ξ (restrictToVar j) hA
        (hCompDiff ξ)).2.2.2.2.2, hchain, dbar_basis_eq_zero_of_differentiableAt hF hAnalytic60.differentiableAt, hξ.2.1]
      ring
    · refine ⟨fun _ => 0, ?_⟩
      filter_upwards [hEventuallyGt _ (not_lt.1 hlt), hsn] with ξ hξ hXi5
      refine ⟨contDiffAt_const, ?_⟩
      funext j
      show wirtingerDbar _ ξ (restrictToVar j) = g (C.sec x ξ) * wirtingerDbar h (affineGraphEquation a (C.p (C.sec x ξ))) 1 *
        conj (fderiv ℂ (affineGraphEquation a) (C.p (C.sec x ξ)) (restrictToVar j))
      rw [dbar_const, hXi5.2.1, hDbarZero _ hξ]
      simp
  · intro u hu x hx
    have hsn := hGerm.secLocal x hx
    have hSecEq : C.sec x (C.p x) = x := hGerm.secAtPoint x hx
    have huDiff : DifferentiableAt ℝ (fun z => u (C.sec x z)) (C.p x) :=
      (hu.1 x hx).differentiableAt (by simp)
    have hDbarFormula : ∀ j, wirtingerDbar (fun z => u (C.sec x z)) (C.p x) (restrictToVar j) =
        g x * wirtingerDbar h (affineGraphEquation a (C.p x)) 1 * conj (fderiv ℂ (affineGraphEquation a) (C.p x) (restrictToVar j)) :=
      fun j => congrFun (hu.2 x hx) j
    have hlu : ∀ j, wirtingerDbar (fun z => affineGraphEquation a z * u (C.sec x z)) (C.p x) (restrictToVar j) =
        affineGraphEquation a (C.p x) * (g x * wirtingerDbar h (affineGraphEquation a (C.p x)) 1 *
          conj (fderiv ℂ (affineGraphEquation a) (C.p x) (restrictToVar j))) := by
      intro j
      rw [(hF.ring (n + 1) (affineGraphEquation a) (fun z => u (C.sec x z)) (C.p x) (restrictToVar j) (hDiffR _)
        huDiff).2.2.2.2.2, hDbarFormula, dbar_basis_eq_zero_of_differentiableAt hF (hDiffC _)]
      ring
    show DifferentiableAt ℂ (fun z => (1 + affineGraphEquation a (C.p (C.sec x z)) * h (affineGraphEquation a (C.p (C.sec x z)))) *
      g (C.sec x z) - affineGraphEquation a (C.p (C.sec x z)) * u (C.sec x z)) (C.p x)
    by_cases hlt : ‖affineGraphEquation a (C.p x)‖ < ε
    · have hA := hgA x hx hlt
      have hgDiff : DifferentiableAt ℝ (fun z => g (C.sec x z)) (C.p x) :=
        hA.differentiableAt.restrictScalars ℝ
      have h1 : DifferentiableAt ℝ (fun z => 1 + affineGraphEquation a z * h (affineGraphEquation a z)) (C.p x) :=
        ((hDiffR _).mul (hCompDiff _)).const_add 1
      have hk : DifferentiableAt ℝ (fun z => (1 + affineGraphEquation a z * h (affineGraphEquation a z)) * g (C.sec x z) -
          affineGraphEquation a z * u (C.sec x z)) (C.p x) := (h1.mul hgDiff).sub ((hDiffR _).mul huDiff)
      refine DifferentiableAt.congr_of_eventuallyEq ((hF.holomorphic_criterion (n + 1) _ (C.p x) hk).2 ?_) ?_
      · funext j
        show wirtingerDbar _ (C.p x) (restrictToVar j) = 0
        rw [(hF.ring (n + 1) (fun z => (1 + affineGraphEquation a z * h (affineGraphEquation a z)) * g (C.sec x z))
            (fun z => affineGraphEquation a z * u (C.sec x z)) (C.p x) (restrictToVar j) (h1.mul hgDiff)
            ((hDiffR _).mul huDiff)).2.2.2.1, hlu,
          (hF.ring (n + 1) (fun z => 1 + affineGraphEquation a z * h (affineGraphEquation a z)) (fun z => g (C.sec x z)) (C.p x)
            (restrictToVar j) h1 hgDiff).2.2.2.2.2,
          (hF.ring (n + 1) (fun _ => 1) (fun z => affineGraphEquation a z * h (affineGraphEquation a z)) (C.p x) (restrictToVar j)
            (differentiableAt_const _) ((hDiffR _).mul (hCompDiff _))).2.1,
          (hF.ring (n + 1) (affineGraphEquation a) (fun z => h (affineGraphEquation a z)) (C.p x) (restrictToVar j) (hDiffR _)
            (hCompDiff _)).2.2.2.2.2,
          dbar_const, dbar_basis_eq_zero_of_differentiableAt hF hA.differentiableAt, dbar_basis_eq_zero_of_differentiableAt hF (hDiffC _), hchain, hSecEq]
        ring
      · filter_upwards [hsn] with ξ hξ
        rw [hξ.2.1]
    · have hk : DifferentiableAt ℝ (fun z => 0 - affineGraphEquation a z * u (C.sec x z)) (C.p x) :=
        (differentiableAt_const _).sub ((hDiffR _).mul huDiff)
      refine DifferentiableAt.congr_of_eventuallyEq ((hF.holomorphic_criterion (n + 1) _ (C.p x) hk).2 ?_) ?_
      · funext j
        show wirtingerDbar _ (C.p x) (restrictToVar j) = 0
        rw [(hF.ring (n + 1) (fun _ => 0) (fun z => affineGraphEquation a z * u (C.sec x z)) (C.p x) (restrictToVar j)
          (differentiableAt_const _) ((hDiffR _).mul huDiff)).2.2.2.1, hlu, dbar_const,
          hDbarZero _ (by linarith [not_lt.1 hlt])]
        ring
      · filter_upwards [hsn, hEventuallyGt _ (not_lt.1 hlt)] with ξ hξ hNormalizedChart
        rw [hξ.2.1, (hhBound _).2.2 hNormalizedChart.le]
        ring
  · intro x hx
    have hLogBound := (hLog (n + 1) (C.p x) (ε ^ 2) (by positivity)).2 (affineGraphEquation a) (hAnalytic _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ‖(1 + affineGraphEquation a (C.p x) * h (affineGraphEquation a (C.p x))) * g x‖ ≤ ‖g x‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hhBound _).1
    · intro h0
      show (1 + affineGraphEquation a (C.p x) * h (affineGraphEquation a (C.p x))) * g x = g x
      rw [h0]
      ring
    · intro hle
      have h1 := (hhBound _).2.2 (by linarith : ε / 2 ≤ ‖affineGraphEquation a (C.p x)‖)
      refine ⟨show (1 + affineGraphEquation a (C.p x) * h (affineGraphEquation a (C.p x))) * g x = 0 by rw [h1, zero_mul], ?_⟩
      funext j
      show g x * wirtingerDbar h (affineGraphEquation a (C.p x)) 1 * conj (fderiv ℂ (affineGraphEquation a) (C.p x) (restrictToVar j)) = 0
      rw [hDbarZero _ (by linarith)]
      simp
    · intro w
      show ‖pair2 (fun j => g x * wirtingerDbar h (affineGraphEquation a (C.p x)) 1 *
        conj (fderiv ℂ (affineGraphEquation a) (C.p x) (restrictToVar j))) w‖ ^ 2 ≤ _
      have hEstimate2 : pair2 (fun j => g x * wirtingerDbar h (affineGraphEquation a (C.p x)) 1 *
          conj (fderiv ℂ (affineGraphEquation a) (C.p x) (restrictToVar j))) w =
          g x * wirtingerDbar h (affineGraphEquation a (C.p x)) 1 * conj (fderiv ℂ (affineGraphEquation a) (C.p x) w) := by
        rw [clm_eq_sum_coord_mul (fderiv ℂ (affineGraphEquation a) (C.p x)) w]
        simp only [pair2, map_sum, map_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hEstimate2, hLogBound.2 w, norm_mul, norm_mul, Complex.norm_conj]
      have hε2 : 0 < ε ^ 2 := by positivity
      by_cases hlt : ‖affineGraphEquation a (C.p x)‖ < ε
      · have hd := (hhBound (affineGraphEquation a (C.p x))).2.1
        have hNormNonneg : 0 ≤ ‖affineGraphEquation a (C.p x)‖ := norm_nonneg _
        have hq : 0 < ε ^ 2 + ‖affineGraphEquation a (C.p x)‖ ^ 2 := by positivity
        have hL2 : ‖affineGraphEquation a (C.p x)‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hNormNonneg hlt.le 2
        have hSqLe : (ε ^ 2 + ‖affineGraphEquation a (C.p x)‖ ^ 2) ^ 2 ≤ 4 * (ε ^ 2) ^ 2 :=
          calc _ ≤ (2 * ε ^ 2) ^ 2 := pow_le_pow_left₀ hq.le (by linarith) 2
            _ = 4 * (ε ^ 2) ^ 2 := by ring
        have hDbarSqLe : ‖wirtingerDbar h (affineGraphEquation a (C.p x)) 1‖ ^ 2 ≤ (c0 / ε ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hd 2
        have hc : (c0 / ε ^ 2) ^ 2 ≤ 4 * c0 ^ 2 / (ε ^ 2 + ‖affineGraphEquation a (C.p x)‖ ^ 2) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left hSqLe (sq_nonneg c0)]
        have heq : 4 * c0 ^ 2 / ε ^ 2 * ‖g x‖ ^ 2 * (ε ^ 2 * ‖fderiv ℂ (affineGraphEquation a) (C.p x) w‖ ^ 2 /
            (ε ^ 2 + ‖affineGraphEquation a (C.p x)‖ ^ 2) ^ 2) = ‖g x‖ ^ 2 *
            (4 * c0 ^ 2 / (ε ^ 2 + ‖affineGraphEquation a (C.p x)‖ ^ 2) ^ 2) *
            ‖fderiv ℂ (affineGraphEquation a) (C.p x) w‖ ^ 2 := by
          field_simp
        rw [heq, mul_pow, mul_pow]
        gcongr
        exact hDbarSqLe.trans hc
      · rw [hDbarZero _ (by linarith [not_lt.1 hlt]), norm_zero, mul_zero, zero_mul,
          zero_pow two_ne_zero]
        positivity

end uniform_constant_of_log_input

theorem uniform_constant_of_log_input : DeriveTubeCutoffCorrection := by
  exact ArithmeticCore.MilnorWood2.TensorValuationExtension.uniform_constant_of_log_input.extension_bound_of_cutoff_and_log_estimates

end ArithmeticCore.MilnorWood2.TensorValuationExtension
