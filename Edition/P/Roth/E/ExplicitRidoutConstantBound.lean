/- Reading edition
Defines `explicitRidoutConstant` and proves the Ridout bound with that
constant. Enlarging the constant preserves the bound, by monotonicity.
Polynomial bounds for the base parameter and the certificate degree show
the earlier height bound is at most the explicit constant. A coefficient
norm logarithm is nonnegative along the way.

Name warning: `PolyBounds2` and `ImportedConstants` carry suffixes and a
shared name. Their contents are imported, not defined here.
-/

import P.Roth.D.DiophantineConstantChainAssembly
import P.Arithmetic.E.ExplicitExponentialConstantBounds

namespace ArithmeticCore.Roth2

def explicitRidoutConstant (d t : ℕ) : ℕ := 2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000

theorem log_coefficient_norm_nonneg (f : Polynomial ℤ) : 0 ≤ Real.log (integerPolynomialCoeffL1 f) := by
  rcases f.support.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [integerPolynomialCoeffL1, h]
  · refine Real.log_nonneg ((show (1 : ℝ) ≤ |(f.coeff i : ℝ)| by
      exact_mod_cast Int.one_le_abs (Polynomial.mem_support_iff.1 hi)).trans ?_)
    exact Finset.single_le_sum (f := fun j => |(f.coeff j : ℝ)|) (fun j _ => abs_nonneg _) hi

theorem ridout_with_mono {C C' : ℕ → ℕ → ℕ} (h : ∀ d t, 2 ≤ d → C d t ≤ C' d t) (hC : RidoutBoundWithConstant C) :
    RidoutBoundWithConstant C' := fun d t hd f hf hirr α hα S hS x y hx hy hxy hY =>
  hC d t hd f hf hirr α hα S hS x y hx hy hxy <| le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h d t hd)) (by
    have h₁ := log_coefficient_norm_nonneg f
    have h₂ : 0 ≤ sumOfPrimeLogs S := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg l
    linarith)) hY

theorem ridout_base_succ_poly_bound (d t : ℕ) : D.ImportedConstants.Poly (d + t) 30 (rothBaseParameter (chernoffDimensionParameter (d + 2) t) (d + 2) (chernoffStepParameter t) + 1) := by
  have hLogTwoLt : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hd : D.ImportedConstants.Poly (d + t) 1 d := by rw [D.ImportedConstants.Poly, pow_one]; omega
  have ht : D.ImportedConstants.Poly (d + t) 1 t := by rw [D.ImportedConstants.Poly, pow_one]; omega
  have hl : D.ImportedConstants.Poly (d + t) 1 (Nat.log 2 (d + 2)) := by rw [D.ImportedConstants.Poly, pow_one]; omega
  generalize d + t = y at hd ht hl ⊢
  delta rothBaseParameter chernoffDimensionParameter chernoffStepParameter
  apply D.ImportedConstants.Poly.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.ImportedConstants.Poly.add | apply D.ImportedConstants.Poly.mul | apply D.ImportedConstants.Poly.sub2
        | apply D.ImportedConstants.Poly.pow | apply D.ImportedConstants.ExpPoly.add | apply D.ImportedConstants.ExpPoly.mul | apply D.ImportedConstants.ExpPoly.sub2
        | apply D.ImportedConstants.ExpPoly.pow | apply D.ImportedConstants.Poly.to_exp_poly
        | exact D.ImportedConstants.Poly.const 1 (by decide) | exact D.ImportedConstants.Poly.const 3 (by decide)
        | exact D.ImportedConstants.Poly.const 5 (by decide)
  decide

theorem ridout_exponent_power_bound (d t : ℕ) : 2 ^ (2 * (chernoffDimensionParameter (d + 2) t - 1)) ≤ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) := by
  have hL : 2 ^ (Nat.log 2 (d + 2) + 1) ≤ 2 * d + 4 := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show d + 2 ≠ 0 by omega)
    omega
  have hn : 2 * (chernoffDimensionParameter (d + 2) t - 1) = (Nat.log 2 (d + 2) + 1) * (24 * (t + 1) ^ 2) + 2 := by
    have : chernoffDimensionParameter (d + 2) t - 1 = 12 * (Nat.log 2 (d + 2) + 1) * (t + 1) ^ 2 + 1 := by unfold chernoffDimensionParameter; omega
    rw [this]
    ring
  rw [hn, pow_add 2, pow_mul 2, pow_add (2 * d + 4)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hL _) (Nat.pow_le_pow_left (by omega) _)

theorem certificate_degree_poly_bound (d t : ℕ) : D.ImportedConstants.Poly ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 30
    (certificateDegreeBound (2 * (chernoffDimensionParameter (d + 2) t - 1)) (rothBaseParameter (chernoffDimensionParameter (d + 2) t) (d + 2) (chernoffStepParameter t))) := by
  rw [D.ImportedConstants.Poly, certificateDegreeBound]
  exact (((Nat.pow_le_pow_left (ridout_base_succ_poly_bound d t) _).trans
    (Nat.pow_le_pow_right (by positivity) (ridout_exponent_power_bound d t))).trans_eq (pow_right_comm _ _ _)).trans
    (Nat.pow_le_pow_left (by omega) _)

theorem default_ridout_const_le_explicit (d t : ℕ) : ridoutHeightBound (truncatedCountHeightBound PolyBounds2.exponentialBound) d t ≤ explicitRidoutConstant d t := by
  have hLogTwoLt : Nat.log 2 (d + 2) < d + 2 := Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hz : d + t + 2 ≤ (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) :=
    (pow_one (d + t + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))))
  have hBoundDT := certificate_degree_poly_bound d t
  show D.ImportedConstants.ExpPoly ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) 16000 _
  generalize (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) = z at hz hBoundDT ⊢
  have hd : D.ImportedConstants.Poly z 1 d := by rw [D.ImportedConstants.Poly, pow_one]; omega
  have ht : D.ImportedConstants.Poly z 1 t := by rw [D.ImportedConstants.Poly, pow_one]; omega
  have hl : D.ImportedConstants.Poly z 1 (Nat.log 2 (d + 2)) := by rw [D.ImportedConstants.Poly, pow_one]; omega
  delta ridoutHeightBound truncatedCountHeightBound fullRangeConstant logHeightThresholdConstant PolyBounds2.exponentialBound truncatedAuxDegreeBound rothIndexBound hTwoBound
  generalize certificateDegreeBound (2 * (chernoffDimensionParameter (d + 2) t - 1)) (rothBaseParameter (chernoffDimensionParameter (d + 2) t) (d + 2) (chernoffStepParameter t)) = m at hBoundDT ⊢
  delta rothDegreeCorrection rothBaseParameter factorGroupingRadius auxiliaryDegreeParameter chernoffDimensionParameter chernoffStepParameter
  apply D.ImportedConstants.ExpPoly.mono
  case h =>
    repeat' with_reducible first
        | assumption | apply D.ImportedConstants.Poly.add | apply D.ImportedConstants.Poly.mul | apply D.ImportedConstants.Poly.sub2
        | apply D.ImportedConstants.Poly.pow | apply D.ImportedConstants.ExpPoly.add | apply D.ImportedConstants.ExpPoly.mul | apply D.ImportedConstants.ExpPoly.sub2
        | apply D.ImportedConstants.ExpPoly.pow | apply D.ImportedConstants.Poly.to_exp_poly
        | exact D.ImportedConstants.Poly.const 1 (by decide) | exact D.ImportedConstants.Poly.const 3 (by decide)
        | exact D.ImportedConstants.Poly.const 5 (by decide)
  decide

theorem ridout_with_explicit_constant : RidoutBoundWithConstant explicitRidoutConstant :=
  ridout_with_mono (fun d t _ => default_ridout_const_le_explicit d t) (constant_chain_bounds PolyBounds2.uniform_integer_vanishing_default).2.2.2.1

end ArithmeticCore.Roth2
