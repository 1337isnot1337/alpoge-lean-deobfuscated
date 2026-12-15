/- Reading edition
Constructs a weak functional equation pair from an averaged theta series with periodic
unit-compatible weights and its Fourier transform on the trace-dual lattice.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeThetaLogCoordinates
import P.Analytic.H.HeckeThetaTermDefinitions
import P.Analytic.A.AveragedThetaInversion
import P.Analytic.A.AveragedThetaContinuityAndDecay
import P.Analytic.T.TraceDualFourierTransformProperties

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem exists_averaged_theta_weak_fe_pair (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (hMLeLambda : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (hunit : ∀ (ε : (𝓞 K)ˣ) (a : K), w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a) :
    ∃ P : WeakFEPair ℂ, P.f = averagedThetaSeries (Λ : Set K) w A ∧
      P.g = averagedThetaSeries (traceDual2 (M : Set K)) (normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A ∧
      P.k = criticalSignShift K A ∧ P.ε = ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) * ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ∧
      P.f₀ = thetaConstantTerm K w A ∧ P.g₀ = thetaConstantTerm K (normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A := by
  classical
  obtain ⟨M', hMSpec, hM'⟩ := exists_fractional_ideal_traceDual M hM
  have hLatticeNormBound : ∀ b, ‖normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup
      (M : Submodule (𝓞 K) K).toAddSubgroup w b‖ ≤ B := norm_fourier_transform_le Λ M w B hw
  have hLatticeEstimate := continuousOn_averaged_theta Λ hΛ w B hw A
  have hContinuousOn : ContinuousOn (averagedThetaSeries (traceDual2 (M : Set K))
      (normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w) A)
      (Set.Ioi 0) := by
    rw [← hM']; exact continuousOn_averaged_theta M' hMSpec _ B hLatticeNormBound A
  have hIdealBound : ∀ (S : FractionalIdeal (𝓞 K)⁰ K), S ≠ 0 → ∀ (u : K → ℂ), (∀ a, ‖u a‖ ≤ B) →
      ∀ r : ℝ, (fun t ↦ averagedThetaSeries (S : Set K) u A t - thetaConstantTerm K u A) =O[Filter.atTop]
        (fun t : ℝ ↦ t ^ r) := by
    intro S hS u hu r
    obtain ⟨C, c, hc, hb⟩ := averaged_theta_exp_decay S hS u B hu A
    have h1 : (fun t : ℝ ↦ averagedThetaSeries (S : Set K) u A t - thetaConstantTerm K u A) =O[Filter.atTop]
        (fun t : ℝ ↦ Real.exp (-c * t)) := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hb t ht
    exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO
  have hk : 0 < criticalSignShift K A := by
    have h1 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
    have h2 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    unfold criticalSignShift
    linarith
  have hε : ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
      ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) ≠ 0 := by
    refine div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr I_ne_zero)) (mul_ne_zero ?_ ?_)
    · have : FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
        fun h ↦ hΛ (FractionalIdeal.absNorm_eq_zero_iff.mp h)
      exact_mod_cast this
    · refine Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr ?_))
      exact_mod_cast discr_ne_zero K
  refine ⟨{ f := averagedThetaSeries (Λ : Set K) w A
            g := averagedThetaSeries (traceDual2 (M : Set K)) (normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w) A
            k := criticalSignShift K A
            ε := ((-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
              ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)))
            f₀ := thetaConstantTerm K w A
            g₀ := thetaConstantTerm K (normalizedFourierTransform (Λ : Submodule (𝓞 K) K).toAddSubgroup
              (M : Submodule (𝓞 K) K).toAddSubgroup w) A
            hf_int := hLatticeEstimate.locallyIntegrableOn measurableSet_Ioi
            hg_int := hContinuousOn.locallyIntegrableOn measurableSet_Ioi
            hk := hk
            hε := hε
            h_feq := fun x hx ↦ by
              rw [smul_eq_mul]
              exact averagedThetaSeries_inversion Λ M hΛ hM hMLeLambda A w B hper hw hunit x hx
            hf_top := hIdealBound Λ hΛ w hw
            hg_top := fun r ↦ by
              have := hIdealBound M' hMSpec _ hLatticeNormBound r
              rwa [hM'] at this }, rfl, rfl, rfl, rfl, rfl, rfl⟩

end HeckeAnalysis

end Deduction2
