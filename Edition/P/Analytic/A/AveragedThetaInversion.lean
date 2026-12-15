/- Reading edition
Proves a Poisson-type inversion formula relating an averaged theta series at 1/t to a
normalized Fourier-transformed series over the trace dual at t, with explicit discriminant
and sign factors.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeThetaLogCoordinates
import P.Analytic.H.HeckeThetaTermDefinitions
import P.Analytic.T.TwistedLatticeThetaInversion
import P.Analytic.U.UnitInvariantThetaSeries
import P.Analytic.L.LogarithmicPlaceCoordinates
import P.Analytic.T.TraceDualFourierTransformProperties

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma exp_prod_rescaling_identity (A : Finset {v : InfinitePlace K // v.IsReal}) (y : logSpace K) (t : ℝ)
    (ht : 0 < t) :
    (∏ v ∈ A, Real.exp (logPlaceCoord y v.1 / 2)) *
        ((∏ v : InfinitePlace K, (1 / t * expLogPlaceCoord y v) ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (1 / t * expLogPlaceCoord y v.1)⁻¹) =
      t ^ criticalSignShift K A * ∏ v ∈ A, Real.exp (logPlaceCoord (-y) v.1 / 2) := by
  have hY : ∀ v, 1 / t * expLogPlaceCoord y v = Real.exp (logPlaceCoord y v - Real.log t) := by
    intro v
    rw [Real.exp_sub, Real.exp_log ht, expLogPlaceCoord]
    field_simp
  simp_rw [hY, ← Real.exp_mul, ← Real.exp_neg, logPlaceCoord_neg, ← Real.exp_sum, ← Real.exp_add,
    Real.rpow_def_of_pos ht]
  rw [← Real.exp_add]
  congr 1
  have h1 : ∑ v : InfinitePlace K, (logPlaceCoord y v - Real.log t) * (-(v.mult : ℝ) / 2) =
      Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
    calc ∑ v : InfinitePlace K, (logPlaceCoord y v - Real.log t) * (-(v.mult : ℝ) / 2)
        = ∑ v : InfinitePlace K, (-(1 / 2) * ((v.mult : ℝ) * logPlaceCoord y v) +
            (Real.log t / 2) * (v.mult : ℝ)) := Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = -(1 / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) * logPlaceCoord y v +
            (Real.log t / 2) * ∑ v : InfinitePlace K, (v.mult : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = Real.log t * (Module.finrank ℚ K : ℝ) / 2 := by
          rw [sum_mult_logPlaceCoord_eq_zero, ← Nat.cast_sum, sum_mult_eq]
          ring
  have h2 : ∑ v ∈ A, -(logPlaceCoord y v.1 - Real.log t) =
      (A.card : ℝ) * Real.log t - ∑ v ∈ A, logPlaceCoord y v.1 := by
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have h3 : ∑ v ∈ A, -logPlaceCoord y v.1 / 2 = -(∑ v ∈ A, logPlaceCoord y v.1) / 2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [h1, h2, h3, ← Finset.sum_div, criticalSignShift]
  ring

private lemma thetaSum_transformation_pointwise (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (hMLeLambda : M ≤ Λ) (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B) (t : ℝ) (ht : 0 < t)
    (y : logSpace K) :
    realPlaceExpFactor A y * thetaSeries2 (Λ : Set K) w A (fun v ↦ 1 / t * expLogPlaceCoord y v) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ criticalSignShift K A : ℝ) : ℂ)) *
        (realPlaceExpFactor A (-y) * thetaSeries2 (traceDual2 (M : Set K))
          (normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * expLogPlaceCoord (-y) v)) := by
  have hpos : ∀ v, 0 < 1 / t * expLogPlaceCoord y v := fun v ↦ by unfold expLogPlaceCoord; positivity
  have hinv : (fun v ↦ (1 / t * expLogPlaceCoord y v)⁻¹) = fun v ↦ t * expLogPlaceCoord (-y) v := by
    funext v
    simp only [expLogPlaceCoord, logPlaceCoord_neg, Real.exp_neg]
    field_simp
  rw [twisted_theta_inversion Λ M hΛ hM hMLeLambda A w B hper hw _ hpos, hinv]
  have hs := congrArg (fun r : ℝ ↦ (r : ℂ)) (exp_prod_rescaling_identity A y t ht)
  simp only [Complex.ofReal_mul] at hs
  unfold realPlaceExpFactor
  simp only [Complex.ofReal_mul]
  linear_combination ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * thetaSeries2 (traceDual2 (M : Set K))
          (normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ t * expLogPlaceCoord (-y) v)) * hs

theorem averagedThetaSeries_inversion (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (hMLeLambda : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a)
    (t : ℝ) (ht : 0 < t) :
    averagedThetaSeries (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ criticalSignShift K A : ℝ) : ℂ)) *
        averagedThetaSeries (traceDual2 (M : Set K)) (normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A t := by
  obtain ⟨M', -, hSubmoduleSpec⟩ := exists_fractional_ideal_traceDual M hM
  set ŵ := normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w
    with hRewrite11
  have hWeightUnitMul : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ M', ŵ ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = ŵ a :=
    fun ε a ha ↦ fourier_transform_unit_sign Λ M hM hMLeLambda A w hper hunit ε a (by rw [← hSubmoduleSpec]; exact ha)
  set h : logSpace K → ℂ := fun y ↦
    realPlaceExpFactor A y * thetaSeries2 (traceDual2 (M : Set K)) ŵ A (fun v ↦ t * expLogPlaceCoord y v) with hh
  have hLogUnitInvariant : ∀ (y : logSpace K) (ε : (𝓞 K)ˣ), h (y + logEmbedding K (Additive.ofMul ε)) = h y := by
    intro y ε
    simp only [hh]
    rw [← hSubmoduleSpec]
    exact thetaSeries_unit_invariant M' ŵ A hWeightUnitMul t y ε
  classical
  have hF : IsAddFundamentalDomain (unitLattice K).toAddSubgroup (unitLatticeFundamentalDomain K)
      (volume : Measure (logSpace K)) := by
    unfold unitLatticeFundamentalDomain
    have := ZSpan.isAddFundamentalDomain' ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))
      (volume : Measure (logSpace K))
    rwa [(basisUnitLattice K).ofZLatticeBasis_span ℝ] at this
  have : Countable (unitLattice K).toAddSubgroup := inferInstanceAs (Countable (unitLattice K))
  have hmem : ∀ g ∈ unitLattice K, ∃ ε : (𝓞 K)ˣ, logEmbedding K (Additive.ofMul ε) = g := by
    intro g hg
    obtain ⟨x, -, rfl⟩ := Submodule.mem_map.mp hg
    exact ⟨Additive.toMul x, rfl⟩
  have hF' : IsAddFundamentalDomain (unitLattice K).toAddSubgroup
      (Neg.neg ⁻¹' unitLatticeFundamentalDomain K) (volume : Measure (logSpace K)) :=
    hF.preimage_of_equiv (Measure.measurePreserving_neg _).quasiMeasurePreserving
      (e := Neg.neg) neg_bijective (fun g x ↦ by
        show -(((-g : (unitLattice K).toAddSubgroup) : logSpace K) + x) = (g : logSpace K) + -x
        simp only [AddSubgroup.coe_neg]
        abel)
  have key : averagedThetaSeries (Λ : Set K) w A (1 / t) =
      (((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) * ((t ^ criticalSignShift K A : ℝ) : ℂ)) *
        ∫ y in unitLatticeFundamentalDomain K, h (-y) := by
    unfold averagedThetaSeries
    rw [← integral_const_mul]
    congr 1
    funext y
    exact thetaSum_transformation_pointwise Λ M hΛ hM hMLeLambda A w B hper hw t ht y
  have hneg : ∫ y in unitLatticeFundamentalDomain K, h (-y) = ∫ y in Neg.neg ⁻¹' unitLatticeFundamentalDomain K, h y := by
    have := (Measure.measurePreserving_neg (volume : Measure (logSpace K))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (logSpace K)).measurableEmbedding (fun y ↦ h (-y)) (unitLatticeFundamentalDomain K)
    simp only [neg_neg] at this
    exact this.symm
  have hfd : ∫ y in Neg.neg ⁻¹' unitLatticeFundamentalDomain K, h y = ∫ y in unitLatticeFundamentalDomain K, h y := by
    refine hF'.setIntegral_eq hF (fun g x ↦ ?_)
    obtain ⟨ε, hε⟩ := hmem g g.2
    show h ((g : logSpace K) + x) = h x
    rw [← hε, add_comm]
    exact hLogUnitInvariant x ε
  rw [key, hneg, hfd]
  rfl

end HeckeAnalysis

end Deduction2
