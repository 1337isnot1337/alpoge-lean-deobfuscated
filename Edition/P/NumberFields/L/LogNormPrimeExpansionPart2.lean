/- Reading edition
Expands log n as Σ log ℓ · v_ℓ(n) over prime divisors and relates integer and natural
p-adic valuations. Expresses the log norm of a nonzero algebraic integer, also away from
q, as weighted prime sums.
-/

import P.NumberFields.R.RelativeHeightAndJoinDefectEstimatesPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields

namespace LogNormFormula

theorem log_eq_sum_padicVal (n : ℕ) :
    Real.log n = ∑ ℓ ∈ EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction n, Real.log ℓ * (padicValNat ℓ n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (padicValNat p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]

theorem padicValInt_eq_natAbs (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem integerLogHeight_of_ne_zero2 {z : ℤ} (hz : z ≠ 0) : integerLogHeight z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [integerLogHeight, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

end LogNormFormula

open LogNormFormula in
theorem algebra_norm_bound : LogNormFormula := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hNormSumEq : logNorm2 a = ∑ ℓ ∈ EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [logNorm2, integerLogHeight_of_ne_zero2 hz, log_eq_sum_padicVal, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [padicValInt_eq_natAbs, mul_div_assoc]
  refine ⟨hNormSumEq, ?_⟩
  rw [logNormAwayFrom, hNormSumEq]
  by_cases hq : q ∈ EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have hNormValuationZero : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [padicValInt_eq_natAbs]
      refine padicValNat.eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, hNormValuationZero]
    simp

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
