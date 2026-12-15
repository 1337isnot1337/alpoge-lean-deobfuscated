/- Reading edition
Defines the defect of a rational x-map against a Weierstrass-type differential equation,
shows a predicate holds exactly when this defect vanishes, and computes the derivative of
the x-map termwise.
-/

module
public import P.Consequences.V.VeluIsogenyDifferentialIdentities
public import P.Consequences.R.RationalFunctionDerivativeRules

@[expose] public section

namespace ArithmeticResults

noncomputable def xMapDifferentialDefect {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : RatFunc L :=
  weierstrassCubic2 A B * ratFuncDerivative3 (veluXMap A B p x) ^ 2 -
    (veluXMap A B p x ^ 3 + RatFunc.C (veluCoeffA A p x) * veluXMap A B p x +
      RatFunc.C (veluCoeffB A B p x))

theorem condition_iff_defect_eq_zero {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) :
    VeluDifferentialIdentity A B p x ↔ xMapDifferentialDefect A B p x = 0 := by
  rw [xMapDifferentialDefect, sub_eq_zero]
  rfl

theorem derivative_xMap_eq_sum {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) :
    ratFuncDerivative3 (veluXMap A B p x) = 1 + ∑ k ∈ Finset.Ico 1 p,
      (-RatFunc.C (3 * x k ^ 2 + A) / (RatFunc.X - RatFunc.C (x k)) ^ 2 -
        4 * RatFunc.C (x k ^ 3 + A * x k + B) / (RatFunc.X - RatFunc.C (x k)) ^ 3) := by
  rw [veluXMap, rat_func_derivative_add2, rat_func_derivative_X, rat_func_derivative_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : (RatFunc.X - RatFunc.C (x k) : RatFunc L) ≠ 0 := by
    have h := RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (x k))
    simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h
  have h2 : (2 : RatFunc L) * RatFunc.C (x k ^ 3 + A * x k + B) =
      RatFunc.C (2 * (x k ^ 3 + A * x k + B)) := by
    rw [map_mul]
    congr 1
    exact (map_ofNat RatFunc.C 2).symm
  have hd : ratFuncDerivative3 (RatFunc.X - RatFunc.C (x k) : RatFunc L) = 1 := by
    rw [rat_func_derivative_sub, rat_func_derivative_X, rat_func_derivative_C, sub_zero]
  rw [rat_func_derivative_add2, rat_func_derivative_div2 _ _ hs, h2, rat_func_derivative_div2 _ _ (pow_ne_zero 2 hs),
    rat_func_derivative_C, rat_func_derivative_C, rat_func_derivative_pow, hd]
  field_simp
  simp only [map_mul, map_ofNat]
  ring

end ArithmeticResults
