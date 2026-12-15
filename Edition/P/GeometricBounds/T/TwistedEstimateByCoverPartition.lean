/- Reading edition
Combines twisted estimates on convex sets where the cover splits using a finite partition
of the nonnegative compactly supported weight.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace cover_twisted_estimate_of_partition

open MeasureTheory Set Filter Topology
open Hyperbolic2 (ComplexVec)
open scoped ContDiff

theorem integrable_and_integral_twisted_form_nonpos (hFoundations : CoverAnalysisFoundations) (hTwistedEst : OpenSetTwistedEstimate) {n : ℕ} {Y : Type} [MeasurableSpace Y]
    [TopologicalSpace Y] (C : MeasuredChart Y n) (φ : Y → ℝ) (t : ComplexVec n → ℝ) (α : Y → ComplexVec n)
    (b : Y → ℂ) (O : Set (ComplexVec n)) (hC : C.Good) (hφ : C.IsSmooth2 φ) (hO : IsOpen O)
    (hConvex10 : Convex ℝ O) (hOSub4 : O ⊆ C.base) (ht : IsNonnegativeTestFunction O t) (hα : MemLp α 2 C.μ)
    (hb : MemLp b 2 C.μ) (hAlphaClosed : C.Closed2 α)
    (hWeakDiv2 : C.HasWeakComplexDivergence (fun x => Real.exp (-φ x) • α x) b) :
    Integrable (fun x => twistedLeviForm t (φ ∘ C.sec x) (C.p x) (α x) (b x)) C.μ ∧
      ∫ x, twistedLeviForm t (φ ∘ C.sec x) (C.p x) (α x) (b x) ∂C.μ ≤ 0 := by
  have := hC.borel
  have hG := hFoundations.germ n Y C hC
  have hM := hFoundations.mass n Y C hC
  set G : Y → ℝ := fun x => twistedLeviForm t (φ ∘ C.sec x) (C.p x) (α x) (b x) with hGEq2
  obtain ⟨d, σ, hsplit⟩ := hC.split O hO hConvex10 hOSub4
  have hIntegrable : ∀ j, Integrable G (C.μ.restrict (σ j '' O)) ∧
      ∫ x in σ j '' O, G x ∂C.μ ≤ 0 := by
    intro j
    have hS : C.IsLocalSection O (σ j) := hsplit.1 j
    have heq : EqOn (fun ξ => twistedLeviForm t (φ ∘ σ j) ξ (α (σ j ξ)) (b (σ j ξ)))
        (fun ξ => G (σ j ξ)) O := by
      intro ξ hξ
      simp only [hGEq2]
      rw [hS.2.2.2 ξ hξ]
      exact ((hFoundations.second.slopeCompat n t t _ _ ξ _ _).1 EventuallyEq.rfl
        (((hG.hAddition3 O (σ j) hS).2 ξ hξ).fun_comp φ)).symm
    have hSmoothComp : ContDiffOn ℝ ∞ (φ ∘ σ j) O := (hG.smooth ℝ φ hφ).2 O (σ j) hS
    have hAlphaMemLp : MemLp (α ∘ σ j) 2 (volume.restrict O) :=
      ((hM.hAddition3 (ComplexVec n) O (σ j) α hS).2 2).1 (hα.restrict _)
    have hBMemLp : MemLp (b ∘ σ j) 2 (volume.restrict O) :=
      ((hM.hAddition3 ℂ O (σ j) b hS).2 2).1 (hb.restrict _)
    obtain ⟨hint, hle⟩ := hTwistedEst n O (φ ∘ σ j) t (α ∘ σ j) (b ∘ σ j) hO hSmoothComp ht hAlphaMemLp hBMemLp
      (hAlphaClosed O (σ j) hS) (hWeakDiv2 O (σ j) hS)
    have hint' : IntegrableOn (fun ξ => G (σ j ξ)) O := hint.congr_fun heq hO.measurableSet
    refine ⟨?_, ?_⟩
    · rw [← memLp_one_iff_integrable, (hM.hAddition3 ℝ O (σ j) G hS).2 1, memLp_one_iff_integrable]
      exact hint'
    · rw [(hM.hAddition3 ℝ O (σ j) G hS).1, ← setIntegral_congr_fun hO.measurableSet heq]
      exact hle
  have hGZeroOut : ∀ x, x ∉ C.p ⁻¹' O → G x = 0 := fun x hx =>
    (hFoundations.second.slopeCompat n t t _ (φ ∘ C.sec x) (C.p x) (α x) (b x)).2
      (fun h => hx (ht.2.2.1 h))
  have hSplitMeasure := hM.split O d σ hO hsplit
  have hGIntegrableOn : IntegrableOn G (C.p ⁻¹' O) C.μ := by
    rw [IntegrableOn, hSplitMeasure, integrable_finsetSum_measure]
    exact fun j _ => (hIntegrable j).1
  have hsupp : Function.support G ⊆ C.p ⁻¹' O := fun x hx => by
    by_contra h
    exact hx (hGZeroOut x h)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).1 hGIntegrableOn, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hGZeroOut, hSplitMeasure,
    integral_finsetSum_measure fun j _ => (hIntegrable j).1]
  exact Finset.sum_nonpos fun j _ => (hIntegrable j).2

end cover_twisted_estimate_of_partition

theorem cover_twisted_estimate_of_partition : LiftTwistedEstimateToCover := by
  intro hFoundations part hTwistedEst n Y _ _ C φ τ α b hC hφ hτ hα hb hAlphaClosed hWeakDiv2
  obtain ⟨k, O, t, hO, rfl⟩ := part n C.base τ hC.isOpen hτ
  have hp := fun i => ArithmeticCore.MilnorWood2.TensorValuationExtension.cover_twisted_estimate_of_partition.integrable_and_integral_twisted_form_nonpos hFoundations hTwistedEst C φ (t i) α b (O i) hC
    hφ (hO i).1 (hO i).2.1 (hO i).2.2.1 (hO i).2.2.2 hα hb hAlphaClosed hWeakDiv2
  have hsum : (fun x => twistedLeviForm (∑ i, t i) (φ ∘ C.sec x) (C.p x) (α x) (b x)) =
      fun x => ∑ i, twistedLeviForm (t i) (φ ∘ C.sec x) (C.p x) (α x) (b x) := by
    funext x
    exact hFoundations.second.second_estimate n k t _ _ _ _ fun i =>
      ((hO i).2.2.2.1.contDiffAt).of_le (by simp)
  rw [hsum]
  refine ⟨MeasureTheory.integrable_finsetSum _ fun i _ => (hp i).1, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ fun i _ => (hp i).1]
  exact Finset.sum_nonpos fun i _ => (hp i).2

end ArithmeticCore.MilnorWood2.TensorValuationExtension
