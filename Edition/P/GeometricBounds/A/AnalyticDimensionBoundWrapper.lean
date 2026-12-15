/- Reading edition
Restates an analytic dimension bound derived from several smallness and section inputs on
a cover under a single named theorem.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace analytic_dimension_bound

open MeasureTheory Filter Hyperbolic2

theorem weighted_extension_of_single_estimate : DeriveWeightedDbarSolvability := by
  intro hSlopeInput hThreeBall ap ws hMulEqZero n Y _ _ C φ F s v hC hpc hφ hs hs0 hv hF hSingle
  have hG : C.ChartProperties := hSlopeInput.germ n Y C hC
  have hM : C.CoverMeasureFacts := hSlopeInput.mass n Y C hC
  have hForm : C.Approximation3 := hSlopeInput.form n Y C hC
  have hsContDiff : ∀ y ∈ C.base, ContDiffAt ℝ 2 s y := fun y hy =>
    (hs.contDiffAt (hC.isOpen.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hContDiffOn : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => 3 - s z - Real.exp (s z)) C.base :=
    (contDiffOn_const.sub hs).sub hs.exp
  have hExpCont : ContinuousOn (fun z => 4 * Real.exp (-s z)) C.base :=
    continuousOn_const.mul hs.continuousOn.neg.rexp
  have hpos : ∀ y ∈ C.base, 0 < 3 - s y - Real.exp (s y) ∧ 0 < 4 * Real.exp (-s y) := by
    intro y hy
    have h1 := hs0 y hy
    have h2 : Real.exp (s y) ≤ 1 := Real.exp_le_one_iff.mpr h1
    exact ⟨by linarith, by positivity⟩
  have hNonneg : ∀ x ∈ C.domain4, 0 ≤ F x ∧ ∀ a,
      0 ≤ (3 - s (C.p x) - Real.exp (s (C.p x))) * C.level2 φ x a
        - leviForm2 (fun z => 3 - s z - Real.exp (s z)) (C.p x) a
        - ‖realWirtingerDeriv (fun z => 3 - s z - Real.exp (s z)) (C.p x) a‖ ^ 2 / (4 * Real.exp (-s (C.p x))) ∧
      ‖pair2 (v x) a‖ ^ 2 ≤ F x * ((3 - s (C.p x) - Real.exp (s (C.p x))) * C.level2 φ x a
        - leviForm2 (fun z => 3 - s z - Real.exp (s z)) (C.p x) a
        - ‖realWirtingerDeriv (fun z => 3 - s z - Real.exp (s z)) (C.p x) a‖ ^ 2
          / (4 * Real.exp (-s (C.p x)))) := by
    intro x hx
    obtain ⟨hF0, hFa⟩ := hSingle x hx
    refine ⟨hF0, fun a => ?_⟩
    obtain ⟨h0, hle⟩ := hFa a
    have key := (hThreeBall n s (C.p x) a (C.level2 φ x a) (hsContDiff _ hx) (hs0 _ hx)).2 (hφ.2 x hx a) h0
    exact ⟨h0.trans key, hle.trans (mul_le_mul_of_nonneg_left key hF0)⟩
  have hApplied5 := ap n Y C φ F (fun z => 3 - s z - Real.exp (s z)) (fun z => 4 * Real.exp (-s z)) v
    hC hpc hφ hContDiffOn hExpCont hpos hv hF hNonneg
  have hφc : ContinuousOn φ C.domain4 := (hG.smooth ℝ φ hφ.1).1
  have hsCont : ContinuousOn (fun x => s (C.p x)) C.domain4 :=
    hs.continuousOn.comp hC.cont.continuousOn (fun x hx => hx)
  have hwc : ContinuousOn (fun x => ((3 - s (C.p x) - Real.exp (s (C.p x)))
      + 4 * Real.exp (-s (C.p x)))
      * Real.exp (φ x)) C.domain4 :=
    (((continuousOn_const.sub hsCont).sub hsCont.rexp).add
      (continuousOn_const.mul hsCont.neg.rexp)).mul hφc.rexp
  have hPos : ∀ x ∈ C.domain4, 0 < ((3 - s (C.p x) - Real.exp (s (C.p x))) + 4 * Real.exp (-s (C.p x)))
      * Real.exp (φ x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hpos _ hx
    positivity
  have hIntNonneg : 0 ≤ ∫ x, F x * Real.exp (-φ x) ∂C.μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hM.aeMemDomain] with x hx
    exact mul_nonneg (hSingle x hx).1 (Real.exp_pos _).le
  obtain ⟨u, hu, hEst⟩ := ws n Y C _ v _ hC hwc hPos (hForm.exact v hv).1 hIntNonneg hApplied5
  obtain ⟨u', huProp, hae⟩ := hMulEqZero n Y C u v hC hv hEst
  refine ⟨u', huProp, ?_⟩
  calc ∫⁻ x, wt u' (fun x => φ x - s (C.p x)) x ∂C.μ
      ≤ ∫⁻ x, 8 * ENNReal.ofReal (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
          + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) ∂C.μ := by
        apply lintegral_mono_ae
        filter_upwards [hM.aeMemDomain, hae] with x hx hxu
        rw [wt, hxu, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨hFNonneg, hFormNonneg⟩ := hpos _ hx
        have hAuxBound := (hThreeBall n s (C.p x) 0 0 (hsContDiff _ hx) (hs0 _ hx)).1
        have hT : 0 < (3 - s (C.p x) - Real.exp (s (C.p x))) + 4 * Real.exp (-s (C.p x)) := by
          linarith
        have he : Real.exp (s (C.p x)) ≤ 8 / ((3 - s (C.p x) - Real.exp (s (C.p x)))
            + 4 * Real.exp (-s (C.p x))) := by
          rw [le_div_iff₀ hT]; linarith
        have hE := Real.exp_pos (φ x)
        rw [show -(φ x - s (C.p x)) = s (C.p x) - φ x by ring, Real.exp_sub]
        calc ‖u x‖ ^ 2 * (Real.exp (s (C.p x)) / Real.exp (φ x))
            ≤ ‖u x‖ ^ 2 * ((8 / ((3 - s (C.p x) - Real.exp (s (C.p x)))
                + 4 * Real.exp (-s (C.p x)))) / Real.exp (φ x)) := by gcongr
          _ = 8 * (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
                + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) := by
              rw [div_div, mul_div_assoc', mul_div_assoc', mul_comm (‖u x‖ ^ 2) 8]
    _ = 8 * ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
          + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) ∂C.μ :=
        lintegral_const_mul' _ _ (by simp)
    _ ≤ 8 * ENNReal.ofReal (∫ x, F x * Real.exp (-φ x) ∂C.μ) := by gcongr
    _ = ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ x) ∂C.μ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end analytic_dimension_bound

theorem analytic_dimension_bound : DeriveWeightedDbarSolvability := by
  exact analytic_dimension_bound.weighted_extension_of_single_estimate

end ArithmeticCore.MilnorWood2.TensorValuationExtension
