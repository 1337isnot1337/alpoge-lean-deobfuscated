/- Reading edition
Shows that scaling an integral ideal by a nonzero field element multiplies its unweighted
norm series by the absolute field norm raised to −s.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.C.ConeSeriesIntegerScaling
import P.Analytic.W.WeightedConeSeriesScaling

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem norm_series_spanSingleton_mul (α : K) (hα : α ≠ 0) (J : (Ideal (𝓞 K))⁰) (s : ℂ) :
    weightedConeSeries ((FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
        (fun _ ↦ 1) s =
      ((|Algebra.norm ℚ α| : ℝ) : ℂ) ^ (-s) *
        weightedConeSeries (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K) (fun _ ↦ 1) s := by
  classical
  have hAlphaAlgebraic : IsAlgebraic ℤ α :=
    IsFractionRing.isAlgebraic_iff ℤ ℚ K |>.mpr (.of_finite ℚ α)
  obtain ⟨d, β, hd, hBetaNsmul⟩ := hAlphaAlgebraic.exists_nsmul_eq (𝓞 K)
  have hBetaMul : (β : K) = (d : K) * α := by
    rw [← nsmul_eq_mul, hBetaNsmul]
  have hβ : β ≠ 0 := by
    intro h
    have : (β : K) = 0 := by rw [h]; rfl
    rw [hBetaMul] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hd (by exact_mod_cast h1)
    · exact hα h1
  have hScaledIdealImage : (fun x ↦ (d : K) * x) ''
      ((FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
      (((Ideal.span {β} * (J : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K) : Set K) := by
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
    ext x
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨j, hj, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hz
      refine FractionalIdeal.mem_singleton_mul.mpr ⟨j, hj, ?_⟩
      show (d : K) * (α * j) = (β : K) * j
      rw [hBetaMul]; ring
    · intro hx
      obtain ⟨j, hj, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hx
      refine ⟨α * j, FractionalIdeal.mem_singleton_mul.mpr ⟨j, hj, rfl⟩, ?_⟩
      show (d : K) * (α * j) = (β : K) * j
      rw [hBetaMul]; ring
  have h1 := weightedConeSeries_scale_nat
    ((FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
    (fun _ ↦ (1 : ℂ)) hd s
  have h2 := weightedConeSeries_span_mul β hβ J (fun _ ↦ (1 : ℂ)) (fun _ _ ↦ rfl) s
  rw [hScaledIdealImage, h2] at h1
  have hnorm : Algebra.norm ℚ (β : K) = (d : ℚ) ^ Module.finrank ℚ K * Algebra.norm ℚ α := by
    rw [hBetaMul, map_mul]
    congr 1
    rw [show (d : K) = algebraMap ℚ K (d : ℚ) by simp, Algebra.norm_algebraMap]
  have hcp : ((|Algebra.norm ℚ (β : K)| : ℝ) : ℂ) ^ (-s) =
      ((d : ℂ) ^ Module.finrank ℚ K) ^ (-s) * ((|Algebra.norm ℚ α| : ℝ) : ℂ) ^ (-s) := by
    have e : ((|Algebra.norm ℚ (β : K)| : ℝ) : ℂ) =
        (((d : ℝ) ^ Module.finrank ℚ K : ℝ) : ℂ) * ((|Algebra.norm ℚ α| : ℝ) : ℂ) := by
      rw [hnorm]
      push_cast
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ Module.finrank ℚ K)]
      push_cast
      ring
    rw [e, mul_cpow_ofReal_nonneg (by positivity) (abs_nonneg _)]
    push_cast
    rfl
  rw [hcp, mul_assoc] at h1
  have hDenomPowNeZero : ((d : ℂ) ^ Module.finrank ℚ K) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro h
    exact hd (by exact_mod_cast pow_eq_zero_iff'.mp h.1 |>.1)
  exact (mul_left_cancel₀ hDenomPowNeZero h1).symm

end HeckeAnalysis

end Deduction2
