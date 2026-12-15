/- Reading edition
Combines an L² representation principle with the weighted divergence estimate and
coordinate test functions to construct a weak ∂̄ solution with controlled norm.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace weak_dbar_solution_of_duality

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate ContDiff
open Hyperbolic2 (ComplexVec exists_conjugating wirtingerDbar restrictToVar)

variable {n : ℕ}

theorem pair_add_right (v a a' : ComplexVec n) : pair2 v (a + a') = pair2 v a + pair2 v a' := by
  simp [pair2, mul_add, Finset.sum_add_distrib]

theorem pair_smul_right (v a : ComplexVec n) (c : ℂ) : pair2 v (c • a) = conj c * pair2 v a := by
  simp only [pair2, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem pair_zero_right (v : ComplexVec n) : pair2 v 0 = 0 := by simp [pair2]

theorem pair_smul_basis (v : ComplexVec n) (c : ℂ) (j : Fin n) : pair2 v (c • restrictToVar j) = v j * conj c := by
  rw [pair_smul_right]
  simp [pair2, restrictToVar, Pi.single_apply, mul_comm]

theorem directional_deriv_congr_of_eventually_eq {f g : ComplexVec n → ℂ} {y : ComplexVec n} (h : f =ᶠ[𝓝 y] g) (z : ComplexVec n) :
    exists_conjugating f y z = exists_conjugating g y z := by
  simp only [Hyperbolic2.exists_conjugating, h.fderiv_eq]

theorem divergence_eq_zero_of_eventually_zero (f : ComplexVec n → ComplexVec n) (y : ComplexVec n) (h : f =ᶠ[𝓝 y] 0) :
    complexDivergence2 f y = 0 := by
  unfold complexDivergence2
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk : (fun z => f z k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := h.mono fun z hz => by simp [hz]
  rw [directional_deriv_congr_of_eventually_eq hk]
  simp [Hyperbolic2.exists_conjugating]

theorem divergence_conj_test_basis (F : FirstOrderComplexCalculus) (f : ComplexVec n → ComplexVec n) (θ : ComplexVec n → ℂ) (j : Fin n)
    (y : ComplexVec n) (h : f =ᶠ[𝓝 y] fun z => conj (θ z) • restrictToVar j) :
    complexDivergence2 f y = conj (wirtingerDbar θ y (restrictToVar j)) := by
  unfold complexDivergence2
  rw [Finset.sum_eq_single j]
  · have hj : (fun z => f z j) =ᶠ[𝓝 y] fun z => conj (θ z) :=
      h.mono fun z hz => by simp [hz, restrictToVar]
    rw [directional_deriv_congr_of_eventually_eq hj]
    exact (F.star n θ y (restrictToVar j)).1
  · intro k _ hk
    have hk' : (fun z => f z k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
      h.mono fun z hz => by simp [hz, restrictToVar, hk]
    rw [directional_deriv_congr_of_eventually_eq hk']
    simp [Hyperbolic2.exists_conjugating]
  · simp

end weak_dbar_solution_of_duality

namespace weak_dbar_solution_of_duality

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate ContDiff
open Hyperbolic2 (ComplexVec exists_conjugating wirtingerDbar restrictToVar)

theorem exists_solution_of_weighted_estimate : DeriveWeakDbarSolution := by
  intro replaceActivityBit diagonalInput n Y _ _ C w v M hC hw hwPos hv hM hest
  have G : C.ChartProperties := replaceActivityBit.germ n Y C hC
  have hMass : C.CoverMeasureFacts := replaceActivityBit.mass n Y C hC
  have hForm : C.Approximation3 := replaceActivityBit.form n Y C hC
  have hFirstOrder : FirstOrderComplexCalculus := replaceActivityBit.first
  have := hC.borel
  have hvc : ContinuousOn v C.domain4 := (G.smooth (ComplexVec n) v hv).1
  have hsq : ContinuousOn (fun x => ((Real.sqrt (w x) : ℝ) : ℂ)) C.domain4 :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn hw)
  let S : Submodule ℂ (Y → ComplexVec n) :=
    { carrier := {a | C.IsSmooth2 a ∧ ∃ K, C.HasBaseSupportIn K a}
      add_mem' := by
        rintro a a' ⟨ha, K, hK⟩ ⟨ha', K', hK'⟩
        refine ⟨(hForm.linear a a' 1 ha ha').1, K ∪ K', hK.1.union hK'.1,
          union_subset hK.2.1 hK'.2.1, fun x hx hxK => ?_⟩
        simp only [mem_union, not_or] at hxK
        simp [hK.2.2 x hx hxK.1, hK'.2.2 x hx hxK.2]
      zero_mem' := by
        refine ⟨fun x _ => ?_, ∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩
        show ContDiffAt ℝ ∞ (fun _ => (0 : ComplexVec n)) _
        exact contDiffAt_const
      smul_mem' := by
        rintro c a ⟨ha, K, hK⟩
        refine ⟨(hForm.linear a a c ha ha).2.1, K, hK.1, hK.2.1, fun x hx hxK => ?_⟩
        simp [hK.2.2 x hx hxK] }
  have hSmoothSections : ∀ a : S, C.IsSmooth2 (a : Y → ComplexVec n) ∧ ∃ K, C.HasBaseSupportIn K (a : Y → ComplexVec n) :=
    fun a => a.2
  have hIntegrable : ∀ a : S, Integrable (fun x => pair2 (v x) ((a : Y → ComplexVec n) x)) C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := hSmoothSections a
    have hac : ContinuousOn (a : Y → ComplexVec n) C.domain4 := (G.smooth (ComplexVec n) _ ha).1
    have hc : ContinuousOn (fun x => pair2 (v x) ((a : Y → ComplexVec n) x)) C.domain4 := by
      unfold pair2
      refine continuousOn_finsetSum _ fun j _ => ?_
      exact ((continuous_apply j).comp_continuousOn hvc).mul
        (Complex.continuous_conj.comp_continuousOn ((continuous_apply j).comp_continuousOn hac))
    have hSupported16 : C.HasBaseSupportIn K (fun x => pair2 (v x) ((a : Y → ComplexVec n) x)) :=
      ⟨hK.1, hK.2.1, fun x hx hxK => by simp [hK.2.2 x hx hxK, pair_zero_right]⟩
    exact memLp_one_iff_integrable.1 ((hMass.cont ℂ _ hc).2.1 K 1 hSupported16)
  let D : S → Y → ℂ := fun a x => C.complexDivergence (a : Y → ComplexVec n) x * ((Real.sqrt (w x) : ℝ) : ℂ)
  have hD : ∀ a, MemLp (D a) 2 C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := hSmoothSections a
    obtain ⟨hs, -, hCoordBound⟩ := hForm.complexDivergence _ ha
    have hc : ContinuousOn (D a) C.domain4 := (G.smooth ℂ _ hs).1.mul hsq
    have hSupported16 : C.HasBaseSupportIn K (D a) :=
      ⟨hK.1, hK.2.1, fun x hx hxK => by simp [D, (hCoordBound K hK).2.2 x hx hxK]⟩
    exact (hMass.cont ℂ _ hc).2.1 K 2 hSupported16
  have hAdd : ∀ a a' : S, D (a + a') =ᵐ[C.μ] D a + D a' := by
    intro a a'
    filter_upwards [hMass.aeMemDomain] with x hx
    simp only [D, Submodule.coe_add, Pi.add_apply]
    rw [((hForm.linear _ _ 1 (hSmoothSections a).1 (hSmoothSections a').1).2.2 x hx).1]
    ring
  have hSmul : ∀ (c : ℂ) (a : S), D (c • a) =ᵐ[C.μ] c • D a := by
    intro c a
    filter_upwards [hMass.aeMemDomain] with x hx
    simp only [D, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [((hForm.linear _ _ c (hSmoothSections a).1 (hSmoothSections a).1).2.2 x hx).2]
    ring
  let Λ : S →ₗ[ℂ] ℂ :=
    { toFun := fun a => conj (∫ x, pair2 (v x) ((a : Y → ComplexVec n) x) ∂C.μ)
      map_add' := fun a a' => by
        simp only [Submodule.coe_add, Pi.add_apply, pair_add_right]
        rw [integral_add (hIntegrable a) (hIntegrable a'), map_add]
      map_smul' := fun c a => by
        simp only [Submodule.coe_smul, Pi.smul_apply, pair_smul_right, RingHom.id_apply, smul_eq_mul]
        rw [integral_const_mul, map_mul, Complex.conj_conj] }
  have hbound : ∀ a, ‖Λ a‖ ^ 2 ≤ M * ∫ x, ‖D a x‖ ^ 2 ∂C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := hSmoothSections a
    have h1 := hest _ K ha hK
    have h2 : ∫ x, ‖C.complexDivergence (a : Y → ComplexVec n) x‖ ^ 2 * w x ∂C.μ = ∫ x, ‖D a x‖ ^ 2 ∂C.μ := by
      refine integral_congr_ae ?_
      filter_upwards [hMass.aeMemDomain] with x hx
      simp only [D, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (hwPos x hx).le]
    rw [← h2]
    simpa [Λ] using h1
  obtain ⟨h, hHeightBound, hEval, hΛ⟩ := diagonalInput Y S C.μ D Λ M hM hD hAdd hSmul hbound
  have hum :
      AEStronglyMeasurable (fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))) C.μ :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable hHeightBound.aestronglyMeasurable).mul
      (hMass.cont ℂ _ hsq).1).neg
  refine ⟨fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ)), ?_, ?_⟩
  · have hint : Integrable (fun x => ‖h x‖ ^ 2) C.μ := hHeightBound.norm.integrable_sq
    calc ∫⁻ x, ENNReal.ofReal (‖-(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))‖ ^ 2 / w x) ∂C.μ
        = ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2) ∂C.μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hMass.aeMemDomain] with x hx
          have hx0 := hwPos x hx
          congr 1
          rw [norm_neg, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow,
            sq_abs, Real.sq_sqrt hx0.le]
          field_simp
      _ = ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂C.μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun x => sq_nonneg ‖h x‖)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hEval
  intro O σ hσ
  have hOMeasurable : MeasurableSet O := hσ.1.measurableSet
  have hImageOpen : IsOpen (σ '' O) := (G.hAddition3 O σ hσ).1
  refine ⟨?_, fun θ hθ j => ?_⟩
  · intro ξ hξ
    obtain ⟨r, hr, hBallSubset⟩ := Metric.isOpen_iff.1 hσ.1 ξ hξ
    have hHalfBallSubset : ball ξ (r / 2) ⊆ O := (ball_subset_ball (by linarith)).trans hBallSubset
    have hClosureSubset : closure (ball ξ (r / 2)) ⊆ C.base :=
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))).trans
        (hBallSubset.trans hσ.2.1)
    have hBc : IsCompact (closure (ball ξ (r / 2))) := isBounded_ball.isCompact_closure
    have hChartHalf : C.IsLocalSection (ball ξ (r / 2)) σ :=
      ⟨isOpen_ball, hHalfBallSubset.trans hσ.2.1, hσ.2.2.1.mono hHalfBallSubset, fun z hz => hσ.2.2.2 z (hHalfBallSubset hz)⟩
    obtain ⟨b, hb⟩ := ((hMass.cont ℂ _ hsq).2.2 _ isOpen_ball hBc hClosureSubset).1
    have hPreimageMeas : MeasurableSet (C.p ⁻¹' ball ξ (r / 2)) :=
      (isOpen_ball.preimage hC.cont).measurableSet
    have hu : MemLp (fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))) 2
        (C.μ.restrict (C.p ⁻¹' ball ξ (r / 2))) := by
      refine MemLp.of_le_mul (c := b) (hHeightBound.restrict _) hum.restrict ?_
      filter_upwards [ae_restrict_mem hPreimageMeas] with x hx
      rw [norm_neg, norm_mul, Complex.norm_conj, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
    have hsub : σ '' ball ξ (r / 2) ⊆ C.p ⁻¹' ball ξ (r / 2) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_preimage, hσ.2.2.2 z (hHalfBallSubset hz)]
      exact hz
    have hu' := ((hMass.hAddition3 ℂ _ σ _ hChartHalf).2 2).1 (hu.mono_measure (Measure.restrict_mono hsub le_rfl))
    have : IsFiniteMeasure (volume.restrict (ball ξ (r / 2))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact ⟨ball ξ (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ (by linarith)),
      hu'.integrable one_le_two⟩
  · obtain ⟨hθs, hThetaSupp, hThetaBound⟩ := hθ
    let θ' : ComplexVec n → ComplexVec n := fun z => conj (θ z) • restrictToVar j
    have hThetaPrimeSmooth : ContDiff ℝ ∞ θ' := (Complex.conjCLE.contDiff.comp hθs).smul contDiff_const
    have hsupp : Function.support θ' ⊆ Function.support θ := fun z hz h0 => hz (by simp [θ', h0])
    obtain ⟨hLogLe27, hLiftMem6, hLiftSpec8⟩ :=
      G.lift (ComplexVec n) O σ θ' hσ hThetaPrimeSmooth (hThetaSupp.mono hsupp) ((closure_mono hsupp).trans hThetaBound)
    have hmem : C.lift O σ θ' ∈ S := ⟨hLogLe27, tsupport θ', hLiftMem6⟩
    have hpa : ∀ x, pair2 (v x) (C.lift O σ θ' x) =
        (σ '' O).indicator (fun x => v x j * θ (C.p x)) x := by
      intro x
      by_cases hx : x ∈ σ '' O
      · simp [MeasuredChart.lift, hx, θ', pair_smul_basis]
      · simp [MeasuredChart.lift, hx, pair_zero_right]
    have hL : ∫ x, pair2 (v x) (C.lift O σ θ' x) ∂C.μ = ∫ ξ in O, v (σ ξ) j * θ ξ := by
      rw [integral_congr_ae (ae_of_all _ hpa), integral_indicator hImageOpen.measurableSet,
        (hMass.hAddition3 ℂ O σ _ hσ).1]
      exact setIntegral_congr_fun hOMeasurable fun ξ hξ => by simp [hσ.2.2.2 ξ hξ]
    have hR : ∫ x, h x * D ⟨C.lift O σ θ', hmem⟩ x ∂C.μ =
        ∫ ξ in O, h (σ ξ) * (conj (wirtingerDbar θ ξ (restrictToVar j)) * ((Real.sqrt (w (σ ξ)) : ℝ) : ℂ)) := by
      have hae : (fun x => h x * D ⟨C.lift O σ θ', hmem⟩ x) =ᵐ[C.μ] (σ '' O).indicator
          (fun x => h x * (conj (wirtingerDbar θ (C.p x) (restrictToVar j)) * ((Real.sqrt (w x) : ℝ) : ℂ))) := by
        filter_upwards [hMass.aeMemDomain] with x hx
        by_cases hxImage : x ∈ σ '' O
        · rw [indicator_of_mem hxImage]
          simp only [D, MeasuredChart.complexDivergence]
          rw [divergence_conj_test_basis hFirstOrder _ θ j _ ((hLiftSpec8 x hx).1 hxImage)]
        · rw [indicator_of_notMem hxImage]
          simp only [D, MeasuredChart.complexDivergence]
          rw [divergence_eq_zero_of_eventually_zero _ _ ((hLiftSpec8 x hx).2 hxImage)]
          ring
      rw [integral_congr_ae hae, integral_indicator hImageOpen.measurableSet, (hMass.hAddition3 ℂ O σ _ hσ).1]
      exact setIntegral_congr_fun hOMeasurable fun ξ hξ => by simp only [hσ.2.2.2 ξ hξ]
    have hLambda := hΛ ⟨C.lift O σ θ', hmem⟩
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk] at hLambda
    rw [hL, hR] at hLambda
    have hc := congrArg conj hLambda
    rw [Complex.conj_conj, ← integral_conj] at hc
    simp only [Function.comp_apply]
    rw [hc, ← integral_neg]
    congr 1
    funext ξ
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring

end weak_dbar_solution_of_duality

theorem weak_dbar_solution_of_duality : DeriveWeakDbarSolution := by
  exact weak_dbar_solution_of_duality.exists_solution_of_weighted_estimate

end ArithmeticCore.MilnorWood2.TensorValuationExtension
