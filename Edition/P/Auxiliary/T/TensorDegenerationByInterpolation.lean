/- Reading edition
Bounds degrees of polynomial tensor transformations and uses Lagrange interpolation to
express tensor powers of a degeneration as weighted sums of evaluated local
transformations.
-/

module

public import P.Auxiliary.D.DominationOfRationalTensors
public import P.Auxiliary.L.LagrangeCoefficientExtraction

@[expose] public section

open Finset Polynomial

namespace AuxiliaryTheory.TensorDegeneration

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

noncomputable def polynomialLocalApply2 (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ[X] :=
  ∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * C (T z)

noncomputable def degreeBound (A : ∀ v, X v → Y v → ℚ[X]) : ℕ :=
  ∑ v, univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree

theorem natDegree_polynomial_local_apply_le (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    (polynomialLocalApply2 A T x).natDegree ≤ degreeBound A := by
  refine natDegree_sum_le_of_forall_le _ _ fun z _ => (natDegree_mul_C_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans (sum_le_sum fun v _ => ?_)
  exact le_sup (f := fun p : X v × Y v => (A v p.1 p.2).natDegree) (mem_univ (x v, z v))

omit [∀ v, Fintype (X v)] in
theorem eval_polynomial_local_apply (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (t : ℚ) :
    (polynomialLocalApply2 A T x).eval t = localApply (fun v a b => (A v a b).eval t) T x := by
  simp only [polynomialLocalApply2, localApply, eval_finsetSum, eval_mul, eval_prod, eval_C]

theorem coeff_prod_of_lower_coeffs_zero {n e : ℕ} (p : Fin n → ℚ[X]) (hp : ∀ i, ∀ d < e, (p i).coeff d = 0) :
    (∏ i, p i).coeff (e * n) = ∏ i, (p i).coeff e := by
  choose r hr using fun i => X_pow_dvd_iff.2 (hp i)
  have h0 : ∀ i, (p i).coeff e = (r i).coeff 0 := fun i => by
    rw [hr i, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  simp only [h0]
  simp only [hr, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_prod]

omit [∀ v, Fintype (X v)] in
theorem local_apply_scale_one_factor (o : V) (c : ℚ) (B : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    localApply (fun v a b => (if v = o then c else 1) * B v a b) T x = c * localApply B T x := by
  simp only [localApply, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, mul_sum, mul_assoc]

theorem tensor_pow_eq_interpolation_sum {A : ∀ v, X v → Y v → ℚ[X]} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : DegeneratesWith A e S T) (n : ℕ) (x : ∀ v, Fin n → X v) :
    tensorPow n S x = ∑ j : Fin (degreeBound A * n + 1), (lagrangeBasis j).coeff (e * n) *
      localApply (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, (A v (a i) (b i)).eval (rationalNode j)) (tensorPow n T) x := by
  have hLowCoeffZero : ∀ i : Fin n, ∀ d < e, (polynomialLocalApply2 A T fun v => x v i).coeff d = 0 := fun i d hd =>
    (h _ d hd.le).trans (ite_eq_right hd.ne)
  have htop : ∀ i : Fin n, (polynomialLocalApply2 A T fun v => x v i).coeff e = S fun v => x v i := fun i =>
    (h _ e le_rfl).trans (ite_eq_left rfl)
  have hProdDegreeLt : (∏ i : Fin n, polynomialLocalApply2 A T fun v => x v i).natDegree < degreeBound A * n + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ?_)
    refine (sum_le_sum fun i _ => natDegree_polynomial_local_apply_le A T _).trans ?_
    simp [mul_comm]
  have hcoeff := coeff_eq_sum_lagrange_evals _ hProdDegreeLt (e * n)
  rw [coeff_prod_of_lower_coeffs_zero _ hLowCoeffZero] at hcoeff
  simp only [htop, eval_prod, eval_polynomial_local_apply] at hcoeff
  refine hcoeff.trans (sum_congr rfl fun j _ => ?_)
  rw [tensorPow_eq_bigTensor, ← bigTensor_localApply (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y)
    (fun _ v a b => (A v a b).eval (rationalNode j))]
  rfl

end AuxiliaryTheory.TensorDegeneration
