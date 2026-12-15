/- Reading edition
Develops directional derivative rules for integer multivariate polynomials, proves
compatibility with substitution and denominator clearing, and establishes coefficient norm
and degree estimates.
-/

import P.ExplicitBounds.I.IntegerPolynomialCoefficientNorm
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelBounds.PolynomialDirectionalCalculus
open MvPolynomial

section FiniteIndex2
variable {τ : Type} [Fintype τ]

def directionalDeriv (x v : τ → ℚ) (P : MvPolynomial τ ℤ) : ℚ := ∑ l, aeval x (pderiv l P) * v l

variable (x v : τ → ℚ)

theorem directional_deriv_add (P Q : MvPolynomial τ ℤ) :
    directionalDeriv x v (P + Q) = directionalDeriv x v P + directionalDeriv x v Q := by
  simp [directionalDeriv, add_mul, Finset.sum_add_distrib]

theorem directional_deriv_sub (P Q : MvPolynomial τ ℤ) :
    directionalDeriv x v (P - Q) = directionalDeriv x v P - directionalDeriv x v Q := by
  simp [directionalDeriv, sub_mul, Finset.sum_sub_distrib]

theorem directional_deriv_const (z : ℤ) : directionalDeriv x v (C z) = 0 := by simp [directionalDeriv]

theorem directional_deriv_var [DecidableEq τ] (u : τ) : directionalDeriv x v (X u) = v u := by
  simp [directionalDeriv, pderiv_X, Pi.single_apply]

theorem directional_deriv_mul (P Q : MvPolynomial τ ℤ) :
    directionalDeriv x v (P * Q) = aeval x P * directionalDeriv x v Q + aeval x Q * directionalDeriv x v P := by
  simp only [directionalDeriv, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem directional_deriv_const_mul (z : ℤ) (P : MvPolynomial τ ℤ) : directionalDeriv x v (C z * P) =
    z * directionalDeriv x v P := by
  rw [directional_deriv_mul, directional_deriv_const]
  simp

theorem directional_deriv_pow (P : MvPolynomial τ ℤ) (n : ℕ) :
    directionalDeriv x v (P ^ n) = n * aeval x P ^ (n - 1) * directionalDeriv x v P := by
  simp only [directionalDeriv, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_natCast,
    map_pow, Finset.mul_sum, mul_assoc]

theorem directional_deriv_sum {ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    directionalDeriv x v (∑ i ∈ t, f i) = ∑ i ∈ t, directionalDeriv x v (f i) := by
  simp only [directionalDeriv, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem directional_deriv_unit_vector [DecidableEq τ] (j : τ) (P : MvPolynomial τ ℤ) :
    directionalDeriv x (fun l => if l = j then 1 else 0) P = aeval x (pderiv j P) := by
  simp [directionalDeriv]

omit [Fintype τ] in
theorem pderiv_aeval_chain_rule2 {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval φ p) = ∑ l,
        aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul,
        Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm]

omit [Fintype τ] in
theorem aeval_aeval_comp2 {σ : Type} (φ : σ → MvPolynomial τ ℤ) (p : MvPolynomial σ ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem directional_deriv_aeval_chain_rule {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) :
    directionalDeriv x v (aeval φ p) = ∑ l, aeval (fun m => aeval x (φ m)) (pderiv l p) * directionalDeriv x v
        (φ l) := by
  simp only [directionalDeriv, pderiv_aeval_chain_rule2, map_sum, map_mul, aeval_aeval_comp2, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end FiniteIndex2

def homogenizeWithScale {σ : Type} (q : ℤ) (c : ℕ) (P : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ P.support, monomial m (P.coeff m * q ^ (c - m.sum fun _ e => e))

theorem aeval_smul_homogenize {σ R : Type} [CommRing R] [Algebra ℤ R] (q : ℤ) {c : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.totalDegree ≤ c) (z : σ → R) :
    aeval (fun l => algebraMap ℤ R q * z l) (homogenizeWithScale q c P) = algebraMap ℤ R q ^ c * aeval z P := by
  conv_rhs => rw [P.as_sum]
  simp only [homogenizeWithScale, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (le_totalDegree hm).trans hP
  have hScaledMonomialProd : (m.prod fun l e => (algebraMap ℤ R q * z l) ^ e) =
      algebraMap ℤ R q ^ (m.sum fun _ e => e) * m.prod fun l e => z l ^ e := by
    simp only [mul_pow, Finsupp.prod_mul]
    congr 1
    simp [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  have hc : algebraMap ℤ R q ^ c =
      algebraMap ℤ R q ^ (c - m.sum fun _ e => e) * algebraMap ℤ R q ^ (m.sum fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hm']
  rw [hScaledMonomialProd, hc, map_mul, map_pow]
  ring

theorem directional_deriv_clear_denominators {d : ℕ} (q : ℤ) {c : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : P.totalDegree ≤ c)
    (a t : Fin d → ℚ) :
    ∑ l, aeval (fun m => (q : ℚ) * a m) (pderiv l (homogenizeWithScale q c P)) * ((q : ℚ) * t l) =
      (q : ℚ) ^ c * ∑ l, aeval a (pderiv l P) * t l := by
  have h := congrArg (directionalDeriv a t) (aeval_smul_homogenize q hP (X : Fin d → MvPolynomial (Fin d) ℤ))
  have e : ∀ m, directionalDeriv a t (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * t m := by
    intro m
    rw [MvPolynomial.algebraMap_eq, directional_deriv_const_mul, directional_deriv_var]
  have hEvalScaledVar : ∀ m, aeval a (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * a m := by
    intro m
    simp [MvPolynomial.algebraMap_eq]
  rw [directional_deriv_aeval_chain_rule] at h
  simp only [e, hEvalScaledVar] at h
  rw [MvPolynomial.algebraMap_eq, ← map_pow, directional_deriv_const_mul, aeval_X_left_apply] at h
  simpa [directionalDeriv] using h

theorem coeff_l1_norm_const2 {σ : Type} (z : ℤ) : ArithBounds.coeffL1Norm (C z : MvPolynomial σ ℤ) = z.natAbs := by
  rw [C_apply, ArithBounds.coeff_l1_norm_monomial]

theorem coeff_l1_norm_var2 {σ : Type} (u : σ) : ArithBounds.coeffL1Norm (X u : MvPolynomial σ ℤ) = 1 :=
  (ArithBounds.coeff_l1_norm_monomial (Finsupp.single u 1) 1).trans Int.natAbs_one

theorem coeff_l1_norm_const_mul_var {σ : Type} (z : ℤ) (u : σ) : ArithBounds.coeffL1Norm (C z * X u : MvPolynomial σ ℤ) =
    z.natAbs := by
  rw [C_mul_X_eq_monomial, ArithBounds.coeff_l1_norm_monomial]

theorem total_degree_const_mul_var_le_one {σ : Type} (z : ℤ) (u : σ) :
    (C z * X u : MvPolynomial σ ℤ).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem coeff_l1_norm_sub_le {σ : Type} (P Q : MvPolynomial σ ℤ) : ArithBounds.coeffL1Norm (P - Q) ≤
    ArithBounds.coeffL1Norm P + ArithBounds.coeffL1Norm Q := by
  rw [sub_eq_add_neg]
  exact (ArithBounds.coeff_l1_norm_add_le _ _).trans (by rw [ArithBounds.coeff_l1_norm_neg])

theorem coeff_l1_norm_sum_le_card_mul {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, ArithBounds.coeffL1Norm (f i) ≤ B) : ArithBounds.coeffL1Norm (∑ i ∈ t, f i) ≤ t.card * B :=
  (ArithBounds.coeff_l1_norm_sum_le _ _).trans (by simpa using Finset.sum_le_card_nsmul t _ B h)

theorem totalDegree_sum_le {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, (f i).totalDegree ≤ B) : (∑ i ∈ t, f i).totalDegree ≤ B :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem coeff_l1_norm_rename_injective {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ArithBounds.coeffL1Norm (rename f P) = ArithBounds.coeffL1Norm P := by
  classical
  unfold ArithBounds.coeffL1Norm
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

end ArithBounds.ProjectiveEstimates.LevelBounds.PolynomialDirectionalCalculus
