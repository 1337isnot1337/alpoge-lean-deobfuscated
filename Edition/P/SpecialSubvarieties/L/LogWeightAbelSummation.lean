/- Reading edition
Shows, for a sequence vanishing at 0 and 1 and x ≥ 2, that ∑ aₙ equals (∑ aₙ log n)/log x
plus an integral over [2,x] of the weighted partial sums, which are interval integrable.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.C.CompletedFunctionAnalyticConditions

namespace Deduction2
namespace Core
namespace CoreBounds

open Complex

theorem sum_eq_log_weighted_div_add_integral (a : ℕ → ℝ) (ha0 : a 0 = 0) (hAOne7 : a 1 = 0) (x : ℝ)
    (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => (∑ n ∈ Finset.Iic ⌊t⌋₊, a n * Real.log n) /
        (t * Real.log t ^ 2)) MeasureTheory.volume 2 x ∧
      ∑ n ∈ Finset.Iic ⌊x⌋₊, a n =
        (∑ n ∈ Finset.Iic ⌊x⌋₊, a n * Real.log n) / Real.log x +
          ∫ t in (2 : ℝ)..x, (∑ n ∈ Finset.Iic ⌊t⌋₊, a n * Real.log n) / (t * Real.log t ^ 2) := by
  have hI : ∀ n : ℕ, Finset.Iic n = Finset.Icc 0 n := fun n => by ext; simp
  simp only [hI]
  have hLogPosOnIcc : ∀ t ∈ Set.Icc (2 : ℝ) x, 0 < Real.log t := fun t ht =>
    Real.log_pos (by linarith [ht.1])
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) x,
      HasDerivAt (fun y => (Real.log y)⁻¹) (-(1 / (t * Real.log t ^ 2))) t := by
    intro t ht
    have hTNeZero : t ≠ 0 := (show (0 : ℝ) < t by linarith [ht.1]).ne'
    have h := (Real.hasDerivAt_log hTNeZero).inv (hLogPosOnIcc t ht).ne'
    convert h using 1
    field_simp
  have hg_cont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.Icc 2 x) := by
    apply ContinuousOn.div continuousOn_const
      (continuousOn_id.mul ((Real.continuousOn_log.mono (fun t ht => ?_)).pow 2)) (fun t ht => ?_)
    · show t ≠ 0
      linarith [ht.1]
    · exact (mul_pos (show (0 : ℝ) < id t by simp only [id]; linarith [ht.1]) (pow_pos (hLogPosOnIcc t ht) 2)).ne'
  have hg_int : MeasureTheory.IntegrableOn (fun t : ℝ => 1 / (t * Real.log t ^ 2))
      (Set.Icc 2 x) := hg_cont.integrableOn_Icc
  have hMulSumIntegrable := integrableOn_mul_sum_Icc (fun n => a n * Real.log n) (m := 0) zero_le_two hg_int
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    refine hMulSumIntegrable.congr_fun (fun t _ => ?_) measurableSet_Icc
    ring
  · have hab := sum_mul_eq_sub_integral_mul₁ (fun n => a n * Real.log n)
      (f := fun t => (Real.log t)⁻¹) (by simp [ha0]) (by simp [hAOne7]) x
      (fun t ht => (hderiv t ht).differentiableAt)
      (hg_int.neg.congr_fun (fun t ht => ((hderiv t ht).deriv).symm) measurableSet_Icc)
    have hL : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log (k : ℝ))⁻¹ * (a k * Real.log k) =
        ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, a k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases hk : Real.log (k : ℝ) = 0
      · rcases Real.log_eq_zero.mp hk with h | h | h
        · have hKEqZero : k = 0 := by exact_mod_cast h
          subst hKEqZero
          simp [ha0]
        · have hKEqOne : k = 1 := by exact_mod_cast h
          subst hKEqOne
          simp [hAOne7]
        · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith
      · field_simp
    have hR : ∫ t in Set.Ioc 2 x, deriv (fun t => (Real.log t)⁻¹) t *
          ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k * Real.log k =
        -∫ t in Set.Ioc 2 x, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k * Real.log k) /
          (t * Real.log t ^ 2) := by
      rw [← MeasureTheory.integral_neg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      rw [(hderiv t ⟨ht.1.le, ht.2⟩).deriv]
      ring
    rw [intervalIntegral.integral_of_le hx]
    linear_combination hab - hL - hR

end CoreBounds
end Core
end Deduction2
