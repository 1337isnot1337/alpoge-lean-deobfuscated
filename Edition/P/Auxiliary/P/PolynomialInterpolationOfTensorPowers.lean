/- Reading edition
Defines a polynomial-valued local contraction, bounds its degree, relates its evaluations
to scalar contractions, and expresses tensor power values as Lagrange-coefficient
combinations of evaluated contractions at integer nodes.
-/

module

public import P.Auxiliary.D.DominationOfRationalTensorsPart2
public import P.Auxiliary.L.LagrangeBasisAtIntegerNodes

@[expose] public section

open Finset Polynomial

namespace AuxiliaryTheory.Interpolation2

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

noncomputable def polynomialLocalApply2 (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ[X] :=
  ∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * C (T z)

noncomputable def indexWeight (A : ∀ v, X v → Y v → ℚ[X]) : ℕ :=
  ∑ v, univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree

theorem natDegree_polynomial_local_apply_le (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    (polynomialLocalApply2 A T x).natDegree ≤ indexWeight A := by
  refine natDegree_sum_le_of_forall_le _ _ fun z _ => (natDegree_mul_C_le _ _).trans <|
    (natDegree_prod_le _ _).trans <| sum_le_sum fun v _ => ?_
  exact le_sup (f := fun p : X v × Y v => (A v p.1 p.2).natDegree) (mem_univ (x v, z v))

omit [∀ v, Fintype (X v)] in
theorem eval_polynomial_local_apply (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (t : ℚ) :
    (polynomialLocalApply2 A T x).eval t = localApply (fun v a b => (A v a b).eval t) T x := by
  simp [polynomialLocalApply2, localApply, eval_finsetSum, eval_prod]

theorem coeff_prod_of_lower_coeffs_zero {n e : ℕ} (p : Fin n → ℚ[X]) (hp : ∀ i, ∀ d < e, (p i).coeff d = 0) :
    (∏ i, p i).coeff (e * n) = ∏ i, (p i).coeff e := by
  choose q hq using fun i => X_pow_dvd_iff.mpr (hp i)
  rw [prod_congr rfl fun i _ => hq i, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← pow_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_prod]
  exact prod_congr rfl fun i _ => by rw [hq i, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]

omit [∀ v, Fintype (X v)] in
theorem local_apply_scale_one_factor (o : V) (c : ℚ) (B : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    localApply (fun v a b => (if v = o then c else 1) * B v a b) T x = c * localApply B T x := by
  simp only [localApply, prod_mul_distrib, prod_ite_eq', mem_univ, if_true, mul_sum, mul_assoc]

theorem tensor_pow_eq_interpolation_sum {A : ∀ v, X v → Y v → ℚ[X]} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : DegeneratesWith A e S T) (n : ℕ) (x : ∀ v, Fin n → X v) :
    scale2 n S x = ∑ j : Fin (indexWeight A * n + 1), (lagrangeBasis j).coeff (e * n) *
      localApply (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, (A v (a i) (b i)).eval (branchSpace j))
        (scale2 n T) x := by
  set P : ℚ[X] := ∏ i, polynomialLocalApply2 A T fun v => x v i with hP
  have hNatDegreeLt : P.natDegree < indexWeight A * n + 1 := Nat.lt_succ_of_le <| (natDegree_prod_le _ _).trans <|
    (sum_le_sum fun i _ => natDegree_polynomial_local_apply_le A T _).trans (by simp [mul_comm])
  have hc : P.coeff (e * n) = scale2 n S x := by
    rw [hP, coeff_prod_of_lower_coeffs_zero]
    · exact prod_congr rfl fun i _ => by simpa [polynomialLocalApply2] using h (fun v => x v i) e le_rfl
    · intro i d hd
      simpa [polynomialLocalApply2, hd.ne] using h (fun v => x v i) d hd.le
  rw [← hc, coeff_eq_sum_lagrange_evals P hNatDegreeLt]
  refine sum_congr rfl fun j _ => congrArg _ ?_
  rw [hP, eval_prod]
  simp only [eval_polynomial_local_apply]
  exact congrFun (bigTensor_localApply (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y)
    (fun _ v a b => (A v a b).eval (branchSpace j)) fun _ => T) x

end AuxiliaryTheory.Interpolation2
