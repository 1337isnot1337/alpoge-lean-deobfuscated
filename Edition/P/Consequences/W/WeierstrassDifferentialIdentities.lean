/- Reading edition
Establishes linearity of the Weierstrass differential operator, a polynomial reduction
formula, a Vélu summand identity, and a differential pullback formula for isogenies.
-/

module
public import P.Consequences.R.RationalFunctionDerivativeRules

@[expose] public section

namespace ArithmeticResults

open scoped Polynomial

theorem weierstrass_linear_reduction : WeierstrassLinearReduction := by
  intro L _ _ A B α β hΔ
  refine ⟨(2 * A ^ 2 * α + 9 * B * β) / (4 * A ^ 3 + 27 * B ^ 2) / 2,
    -(3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) / 2,
    Polynomial.C (2 * A * (3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) / 3) +
      Polynomial.C ((2 * A ^ 2 * α + 9 * B * β) / (4 * A ^ 3 + 27 * B ^ 2)) * Polynomial.X +
      Polynomial.C (3 * (3 * B * α - 2 * A * β) / (4 * A ^ 3 + 27 * B ^ 2)) *
        Polynomial.X ^ 2, ?_, ?_⟩
  · have hDeltaAux : A ^ 3 * 4 + B ^ 2 * 27 ≠ 0 := by
      rwa [mul_comm (A ^ 3), mul_comm (B ^ 2)]
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_X_pow, zero_mul, zero_add, mul_one]
    field_simp
    ring_nf
  · field_simp
    ring

private lemma rat_func_X_sub_C_ne_zero {L : Type} [Field L] (e : L) : RatFunc.X - RatFunc.C e ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  intro h
  have h' : Polynomial.X - Polynomial.C e = 0 :=
    RatFunc.algebraMap_injective L (by rw [h, map_zero])
  exact Polynomial.X_sub_C_ne_zero e h'

private lemma rat_func_derivative_of_nat {L : Type} [Field L] (n : ℕ) [n.AtLeastTwo] :
    ratFuncDerivative3 (OfNat.ofNat n : RatFunc L) = 0 := by
  have h := rat_func_derivative_map_poly (OfNat.ofNat n : L[X])
  rw [map_ofNat, Polynomial.derivative_ofNat, map_zero] at h
  exact h

theorem derivative_weierstrass_cubic {L : Type} [Field L] (A B : L) :
    ratFuncDerivative3 (weierstrassCubic2 A B) = 3 * RatFunc.X ^ 2 + RatFunc.C A := by
  unfold weierstrassCubic2
  rw [rat_func_derivative_add2, rat_func_derivative_add2, rat_func_derivative_pow, rat_func_derivative_mul2, rat_func_derivative_X,
    rat_func_derivative_C, rat_func_derivative_C]
  push_cast
  ring

theorem weierstrass_operator_add {L : Type} [Field L] (A B : L) (h k : RatFunc L) :
    weierstrassDifferentialOperator A B (h + k) = weierstrassDifferentialOperator A B h + weierstrassDifferentialOperator A B k := by
  unfold weierstrassDifferentialOperator
  rw [rat_func_derivative_add2]
  ring

theorem weierstrass_operator_const_mul {L : Type} [Field L] (A B c : L) (h : RatFunc L) :
    weierstrassDifferentialOperator A B (RatFunc.C c * h) = RatFunc.C c * weierstrassDifferentialOperator A B h := by
  unfold weierstrassDifferentialOperator
  rw [rat_func_derivative_C_mul]
  ring

theorem weierstrass_operator_sub {L : Type} [Field L] (A B : L) (h k : RatFunc L) :
    weierstrassDifferentialOperator A B (h - k) = weierstrassDifferentialOperator A B h - weierstrassDifferentialOperator A B k := by
  unfold weierstrassDifferentialOperator
  rw [rat_func_derivative_sub]
  ring

theorem weierstrass_operator_sum {L : Type} [Field L] {ι : Type} (A B : L) (s : Finset ι)
    (h : ι → RatFunc L) :
    weierstrassDifferentialOperator A B (∑ i ∈ s, h i) = ∑ i ∈ s, weierstrassDifferentialOperator A B (h i) := by
  unfold weierstrassDifferentialOperator
  rw [rat_func_derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem velu_summand_differential_identity : VeluSummandDifferentialIdentity := by
  intro L _ _ A B e
  have hNonzero := rat_func_X_sub_C_ne_zero e
  unfold weierstrassDifferentialOperator
  rw [rat_func_derivative_div2 _ _ hNonzero, rat_func_derivative_neg, rat_func_derivative_of_nat, rat_func_derivative_sub,
    rat_func_derivative_X, rat_func_derivative_C]
  unfold weierstrassCubic2
  simp only [map_add, map_mul, map_pow, map_ofNat]
  field_simp
  ring

theorem weierstrass_cubic_ne_zero {L : Type} [Field L] (A B : L) : weierstrassCubic2 A B ≠ 0 := by
  have h : weierstrassCubic2 A B = algebraMap L[X] (RatFunc L)
      (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) := by
    simp [weierstrassCubic2, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h]
  intro h0
  have h1 : (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B : L[X]) = 0 :=
    RatFunc.algebraMap_injective L (by rw [h0, map_zero])
  have h2 := congrArg (fun q : L[X] => q.coeff 3) h1
  simp at h2

theorem isogeny_differential_pullback : IsogenyDifferentialPullback := by
  intro L _ _ A B A' B' I U hDiffAux5 hIndexJ
  have hf := weierstrass_cubic_ne_zero A B
  set J := ratFuncDerivative3 I with hJDef2
  set G := I ^ 3 + RatFunc.C A' * I + RatFunc.C B' with hGEq2
  have hG : G ≠ 0 := by
    rw [← hDiffAux5]
    exact mul_ne_zero hf (pow_ne_zero 2 hIndexJ)
  have hGEq3 : ratFuncDerivative3 G = (3 * I ^ 2 + RatFunc.C A') * J := by
    rw [hGEq2, rat_func_derivative_add2, rat_func_derivative_add2, rat_func_derivative_pow, rat_func_derivative_C_mul,
      rat_func_derivative_C]
    push_cast
    ring
  have hD := congrArg ratFuncDerivative3 hDiffAux5
  rw [rat_func_derivative_mul2, rat_func_derivative_pow, derivative_weierstrass_cubic, hGEq3] at hD
  have hJ2 : ratFuncDerivative3 J =
      (3 * I ^ 2 + RatFunc.C A' - (3 * RatFunc.X ^ 2 + RatFunc.C A) * J) /
        (2 * weierstrassCubic2 A B) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hf)]
    apply mul_left_cancel₀ hIndexJ
    push_cast at hD
    linear_combination hD
  unfold weierstrassDifferentialOperator
  rw [rat_func_derivative_mul2, rat_func_derivative_div2 _ _ hG, rat_func_derivative_aeval, hGEq3, hJ2]
  rw [← hDiffAux5]
  field_simp
  ring

end ArithmeticResults
