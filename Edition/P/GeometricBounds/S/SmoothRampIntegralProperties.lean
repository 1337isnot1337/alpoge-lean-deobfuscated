/- Reading edition
Studies the integral of the smooth transition function, proving smoothness, derivative
formula, vanishing for nonpositive inputs, nonnegativity and the lower bound x−1, then
uses it to build a weight.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace weight_exhaustion_construction

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff
open Hyperbolic2 (ComplexVec normSq2 leviForm2)

def smoothTransitionPrimitive (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.smoothTransition s

lemma hasDerivAt_rampSum (x : ℝ) : HasDerivAt smoothTransitionPrimitive (Real.smoothTransition x) x :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma deriv_rampSum : deriv smoothTransitionPrimitive = Real.smoothTransition :=
  funext fun x => (hasDerivAt_rampSum x).deriv

lemma contDiff_rampSum : ContDiff ℝ ∞ smoothTransitionPrimitive := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_rampSum x).differentiableAt, ?_⟩
  rw [deriv_rampSum]
  exact Real.smoothTransition.contDiff

lemma rampSum_of_nonpos {x : ℝ} (hx : x ≤ 0) : smoothTransitionPrimitive x = 0 := by
  unfold smoothTransitionPrimitive
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro s hs
  rw [Set.uIcc_of_ge hx] at hs
  exact Real.smoothTransition.zero_of_nonpos hs.2

lemma rampSum_nonneg (x : ℝ) : 0 ≤ smoothTransitionPrimitive x := by
  rcases le_total x 0 with hx | hx
  · rw [rampSum_of_nonpos hx]
  · exact intervalIntegral.integral_nonneg hx fun s _ => Real.smoothTransition.nonneg s

lemma sub_one_le_rampSum {x : ℝ} (hx : 1 ≤ x) : x - 1 ≤ smoothTransitionPrimitive x := by
  unfold smoothTransitionPrimitive
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..1, Real.smoothTransition s :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => Real.smoothTransition.nonneg s
  have h2 := intervalIntegral.integral_mono_on hx
    (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
    (Real.smoothTransition.continuous.intervalIntegrable 1 x)
    (fun s hs => (Real.smoothTransition.one_of_one_le hs.1).ge)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  linarith

lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := by simp

lemma cont_diff_sum_norm_sq (n : ℕ) : ContDiff ℝ ∞ (fun y : ComplexVec n => normSq2 y) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

lemma sum_norm_sq_nonneg13 {n : ℕ} (v : ComplexVec n) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end weight_exhaustion_construction

theorem weight_exhaustion_construction : DerivePlurisubharmonicBarrier := by
  intro hSlopeInput n B Q hB hQ hQExtra
  obtain ⟨hOpen, ρ, hRhoSmooth, hRhoSubst, hRhoCoe⟩ := hB
  obtain ⟨-, -, hchain, hLeviNormSq⟩ := hSlopeInput.leviForm2
  have h2 := weight_exhaustion_construction.two_le_infty
  have hN := weight_exhaustion_construction.cont_diff_sum_norm_sq n
  have hrs := hRhoSmooth.add hN.contDiffOn
  have hrc : ContinuousOn (fun y => ρ y + Hyperbolic2.normSq2 y) B := hrs.continuousOn
  obtain ⟨c, hc⟩ := hQ.bddAbove_image (hrc.mono hQExtra)
  have hQSublevel : ∀ y ∈ Q, ρ y + Hyperbolic2.normSq2 y ≤ c := fun y hy => hc (Set.mem_image_of_mem _ hy)
  set G : Set (Hyperbolic2.ComplexVec n) := B ∩ (fun y => ρ y + Hyperbolic2.normSq2 y) ⁻¹' Set.Iio (c + 2)
    with hGEq2
  have hK := hRhoCoe (c + 2)
  have hSubsetB : {y ∈ B | ρ y ≤ c + 2} ⊆ B := fun y hy => hy.1
  have hClosedSublevel : IsClosed ({y ∈ B | ρ y ≤ c + 2} ∩
      (fun y => ρ y + Hyperbolic2.normSq2 y) ⁻¹' Set.Iic (c + 2)) :=
    (hrc.mono hSubsetB).preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
  have hK' := hK.of_isClosed_subset hClosedSublevel Set.inter_subset_left
  have hGK : G ⊆ {y ∈ B | ρ y ≤ c + 2} ∩ (fun y => ρ y + Hyperbolic2.normSq2 y) ⁻¹' Set.Iic (c + 2) := by
    intro y hy
    have h0 := weight_exhaustion_construction.sum_norm_sq_nonneg13 y
    have h1 : ρ y + Hyperbolic2.normSq2 y < c + 2 := hy.2
    exact ⟨⟨hy.1, by linarith⟩, Set.mem_Iic.2 h1.le⟩
  have hClosureSub := closure_minimal hGK hClosedSublevel
  have hLeviCutoff : ∀ y ∈ B, ∀ v,
      Hyperbolic2.leviForm2 (fun z => weight_exhaustion_construction.smoothTransitionPrimitive (ρ z + Hyperbolic2.normSq2 z - c)) y v =
      Real.smoothTransition (ρ y + Hyperbolic2.normSq2 y - c) *
        (Hyperbolic2.leviForm2 ρ y v + Hyperbolic2.normSq2 v) +
      deriv Real.smoothTransition (ρ y + Hyperbolic2.normSq2 y - c) *
        ‖Hyperbolic2.exists_conjugating (fun z => ((ρ z + Hyperbolic2.normSq2 z - c : ℝ) : ℂ)) y v‖ ^ 2 := by
    intro y hy v
    have hRhoC2 : ContDiffAt ℝ 2 ρ y := (hRhoSmooth.contDiffAt (hOpen.mem_nhds hy)).of_le h2
    have hNormSqC2 : ContDiffAt ℝ 2 (fun z : Hyperbolic2.ComplexVec n => Hyperbolic2.normSq2 z) y :=
      hN.contDiffAt.of_le h2
    have hSumC2 : ContDiffAt ℝ 2 (fun z => ρ z + Hyperbolic2.normSq2 z) y := hRhoC2.add hNormSqC2
    have e1 := hSlopeInput.second.secondDerivRules n (fun z => ρ z + Hyperbolic2.normSq2 z) (fun _ => c) c y v hSumC2
      contDiffAt_const
    have e2 := hSlopeInput.second.secondDerivRules n ρ Hyperbolic2.normSq2 c y v hRhoC2 hNormSqC2
    have hLeviShift : Hyperbolic2.leviForm2 (fun z => ρ z + Hyperbolic2.normSq2 z - c) y v =
        Hyperbolic2.leviForm2 ρ y v + Hyperbolic2.normSq2 v := by
      have := e1.2.1
      rw [e1.2.2.2.1, e2.1, (hLeviNormSq n y v).1] at this
      calc Hyperbolic2.leviForm2 (fun z => ρ z + Hyperbolic2.normSq2 z - c) y v = _ := this
        _ = _ := by ring
    have hfy : ContDiffAt ℝ 2 (fun z => ρ z + Hyperbolic2.normSq2 z - c) y := hSumC2.sub contDiffAt_const
    have hChainRule := hchain (Hyperbolic2.ComplexVec n) weight_exhaustion_construction.smoothTransitionPrimitive (fun z => ρ z + Hyperbolic2.normSq2 z - c) y v
      hfy (weight_exhaustion_construction.contDiff_rampSum.contDiffAt.of_le h2)
    rw [weight_exhaustion_construction.deriv_rampSum, hLeviShift] at hChainRule
    exact hChainRule
  refine ⟨G, fun y => weight_exhaustion_construction.smoothTransitionPrimitive (ρ y + Hyperbolic2.normSq2 y - c),
    hrc.isOpen_inter_preimage hOpen isOpen_Iio, ?_, hK'.of_isClosed_subset isClosed_closure hClosureSub,
    fun y hy => (hClosureSub hy).1.1, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨hQExtra hy, show ρ y + Hyperbolic2.normSq2 y < c + 2 by linarith [hQSublevel y hy]⟩
  · exact weight_exhaustion_construction.contDiff_rampSum.comp_contDiffOn (hrs.sub contDiffOn_const)
  · intro y hy
    exact weight_exhaustion_construction.rampSum_of_nonpos (by linarith [hQSublevel y hy])
  · intro y hy
    refine ⟨weight_exhaustion_construction.rampSum_nonneg _, fun v => ?_⟩
    rw [hLeviCutoff y hy v]
    have h1 := Real.smoothTransition.nonneg (ρ y + Hyperbolic2.normSq2 y - c)
    have hd := Real.smoothTransition.monotone.deriv_nonneg (x := ρ y + Hyperbolic2.normSq2 y - c)
    have h3 := hRhoSubst y hy v
    have h4 := weight_exhaustion_construction.sum_norm_sq_nonneg13 v
    exact add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg hd (sq_nonneg _))
  · intro y hy
    have hy2 : 2 ≤ ρ y + Hyperbolic2.normSq2 y - c := by
      have h : ¬ (ρ y + Hyperbolic2.normSq2 y < c + 2) := fun h => hy.2 ⟨hy.1, h⟩
      linarith [not_lt.1 h]
    have hr1 := weight_exhaustion_construction.sub_one_le_rampSum (by linarith : (1 : ℝ) ≤ ρ y + Hyperbolic2.normSq2 y - c)
    refine ⟨by linarith, fun v => ?_⟩
    rw [hLeviCutoff y hy.1 v, Real.smoothTransition.one_of_one_le (by linarith)]
    have hd := Real.smoothTransition.monotone.deriv_nonneg (x := ρ y + Hyperbolic2.normSq2 y - c)
    have h3 := hRhoSubst y hy.1 v
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _)))
    linarith

end ArithmeticCore.MilnorWood2.TensorValuationExtension
