/- Reading edition
Proves composition and truncation identities for polynomial multiplication matrices, shows
saturated graded families are shift stable, and builds exact polynomial pullbacks closed
under products and powers starting from linear factors.
-/

module
public import P.Auxiliary.B.BlockProductsAndDimension

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace Truncation
open SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι : Type}

def sigmaMatrices (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem mulMatrix_mul_coeffMatrix (p : K[X]) {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (n' : ℕ) :
    multMatrix p n n' * sigmaMatrices f n = sigmaMatrices (fun j => p * f j) n' := by
  ext r j
  simp only [Matrix.mul_apply, multMatrix, sigmaMatrices]
  conv_rhs => rw [(f j).as_sum_range' n (hf j), Finset.mul_sum, finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
  congr! 1 with i
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, mul_comm]

theorem natDegree_mul_X_pow_le (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem mulMatrix_mul_mulMatrix (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    multMatrix p' e' e'' * multMatrix p e e' = multMatrix (p' * p) e e'' := by
  refine (mulMatrix_mul_coeffMatrix p' (f := fun i : Fin e => p * X ^ (i : ℕ)) (n := e')
    (fun i => (natDegree_mul_X_pow_le p i).trans_lt (by omega)) e'').trans (by ext r i; simp [sigmaMatrices, multMatrix, mul_assoc])

theorem trunc_eq_mulMatrix_one (q e : ℕ) : trunc K q e = multMatrix 1 e q := by
  ext i j; simp [trunc, multMatrix, coeff_X_pow]

theorem mulMatrix_one (e : ℕ) : multMatrix (1 : K[X]) e e = 1 := by
  ext i j; simp [multMatrix, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem trunc_mul_coeffMatrix {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * sigmaMatrices f n = sigmaMatrices f q := by
  simpa [trunc_eq_mulMatrix_one] using mulMatrix_mul_coeffMatrix 1 hf q

theorem trunc_mul_mulMatrix {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * multMatrix p e e' = multMatrix p e q := by
  rw [trunc_eq_mulMatrix_one, mulMatrix_mul_mulMatrix _ hp, one_mul]

theorem mulMatrix_mul_X_pow_mul_trunc (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    multMatrix (r * X ^ i) q n * trunc K q e = multMatrix (r * X ^ i) e n := by
  ext a j
  simp only [Matrix.mul_apply, multMatrix, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩] <;> simp_all [Fin.ext_iff]
  · rw [Finset.sum_eq_zero fun k _ => if_neg (by omega)]
    simp [mul_assoc, ← pow_add, coeff_mul_X_pow']
    omega

theorem trunc_mul_trunc {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← trunc_eq_mulMatrix_one] using mulMatrix_mul_X_pow_mul_trunc (1 : K[X]) (i := 0) (show q ≤ q' + 0 by omega) e

private theorem trunc_action_apply (q e : ℕ) (x : Fin e → M.W) (k : Fin q) :
    act2 M.W (trunc K q e) x k = if h : (k : ℕ) < e then x ⟨k, h⟩ else 0 := by
  simp only [arithmeticAction_apply, trunc, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩] <;> simp_all [Fin.ext_iff, eq_comm]
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

private theorem multMatrix_X_pow_action_apply (i q n : ℕ) (y : Fin q → M.W) (r : Fin n) :
    act2 M.W (multMatrix (X ^ i : K[X]) q n) y r = if h : i ≤ r ∧ (r : ℕ) - i < q then y ⟨r - i, h.2⟩ else 0 := by
  simp only [arithmeticAction_apply, multMatrix, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r - i, h.2⟩] <;> simp_all [Fin.ext_iff]
    omega
  · exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

theorem ker_trunc_eq_range_X_pow (i q : ℕ) :
    comap2 (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (multMatrix (X ^ i) q (q + i)) := by
  ext x
  rw [mem_comap2, mem_bot2, mem_map2]
  refine ⟨fun hx => ⟨fun j => x ⟨j + i, by omega⟩, mem_top2 _, funext fun r => ?_⟩, ?_⟩
  · rw [multMatrix_X_pow_action_apply]
    split_ifs with h
    · congr 1; ext; simp; omega
    · simpa [trunc_action_apply] using (congrFun hx ⟨r, by omega⟩).symm
  · rintro ⟨y, -, rfl⟩
    funext k
    simp [trunc_action_apply, multMatrix_X_pow_action_apply]

theorem comap_X_pow_bot (i q : ℕ) : comap2 (multMatrix (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ := by
  refine bot_unique fun y hy => mem_bot2.2 (funext fun j => ?_)
  simpa [multMatrix_X_pow_action_apply] using congrFun ((mem_comap2.trans mem_bot2).1 hy) ⟨j + i, by omega⟩

theorem natDegree_linear_le_one (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem natDegree_coordChange_column_lt (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (e - 1 - j)).natDegree < e := by
  have := j.2
  grw [natDegree_mul_le, linearForm, linearForm, natDegree_pow_le_of_le _ natDegree_linear_le,
    natDegree_pow_le_of_le _ natDegree_linear_le]
  omega

theorem trunc_mul_coordChange (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * symPowMatrix g e =
    sigmaMatrices (fun j : Fin e => linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (e - 1 - j)) n :=
  trunc_mul_coeffMatrix (natDegree_coordChange_column_lt g) n

variable {a : StructuralData M}

private theorem linear_matrix_eq_truncated_mul (α β : K) (e : ℕ) : shiftMatrix α β e = multMatrix (C α * X + C β) e (e + 1) := by
  ext i j
  simp only [shiftMatrix, multMatrix, add_mul, coeff_add, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp_all

theorem stable_of_isSaturated (h : a.IsSaturated2) : a.IsShiftStable := by
  intro α β e
  by_cases hab : (α, β) = 0
  · simp_all [show shiftMatrix (0 : K) 0 e = 0 by ext; simp [shiftMatrix]]
  · exact map_le_iff_le_comap2.2 (h α β e hab).ge

theorem map_X_pow_le_of_stable (h : a.IsShiftStable) (e d : ℕ) : ∀ k ≤ d, (a e).map (multMatrix (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    simp [Nat.le_zero.1 hk, mulMatrix_one]
  | succ d ih =>
    intro k hk
    obtain ⟨α, β, k', hk', hX⟩ : ∃ α β : K, ∃ k' ≤ d, (C α * X + C β) * X ^ k' = X ^ k := by
      rcases Nat.lt_or_ge d k with h' | h'
      · exact ⟨1, 0, d, le_rfl, by simp [show k = d + 1 by omega, pow_succ']⟩
      · exact ⟨0, 1, k, h', by simp⟩
    have hm := SubmoduleModel.Sub.map_map2 (multMatrix (C α * X + C β) (e + d) (e + d + 1)) (multMatrix (X ^ k') e (e + d)) (a e)
    rw [mulMatrix_mul_mulMatrix _ (by simp; omega), hX, ← linear_matrix_eq_truncated_mul] at hm
    rw [← add_assoc, ← hm]
    exact (map_mono2 _ (ih k' hk')).trans (h α β _)

private theorem multMatrix_eq_sum_coeff_X_pow (p : K[X]) (e e' : ℕ) :
    multMatrix p e e' = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • multMatrix (X ^ k) e e' := by
  ext r i
  conv_lhs => rw [multMatrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
  simp [Matrix.sum_apply, multMatrix, mul_assoc]

theorem map_mult_matrix_le (h : a.IsShiftStable) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (multMatrix p e e') ≤ a e' := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [show a 0 = ⊥ from bot_unique fun x _ => mem_bot2.2 (funext fun i => i.elim0)]
  have := hp (e - 1) (by omega)
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by omega⟩
  rw [multMatrix_eq_sum_coeff_X_pow]
  exact map_sum_le2 _ _ fun k hk =>
    (map_smul_matrix_le _ _ _).trans (map_X_pow_le_of_stable h e d k (by simp at hk; omega))

structure ExactPolynomialComap (a : StructuralData M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').comap2 (multMatrix p e e') = a e

theorem ExactPolynomialComap.one2 : ExactPolynomialComap a 1 0 :=
  ⟨by simp, fun e _ he => by rw [he, add_zero, mulMatrix_one, comap_one]⟩

theorem ExactPolynomialComap.ratio_scalar_descends (h : a.IsSaturated2) {α β : K} (h₀ : (α, β) ≠ 0) : ExactPolynomialComap a (C α * X + C β) 1 :=
  ⟨natDegree_linear_le_one α β, fun e _ he => he ▸ linear_matrix_eq_truncated_mul α β e ▸ h α β e h₀⟩

theorem ExactPolynomialComap.mul {p p' : K[X]} {d d' : ℕ} (h : ExactPolynomialComap a p d) (h' : ExactPolynomialComap a p' d') : ExactPolynomialComap a (p * p') (d + d') := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.deg h'.deg), fun e e' he => ?_⟩
  rw [← mulMatrix_mul_mulMatrix p (e' := e + d') (by have := h'.deg; omega), ← comap_comap2,
    h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem ExactPolynomialComap.abelianProd {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j, ExactPolynomialComap a (p j) (d j)) :
    ExactPolynomialComap a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ExactPolynomialComap.one2
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj]; exact (h j).mul ih

theorem ExactPolynomialComap.pow {p : K[X]} (h : ExactPolynomialComap a p 1) (n : ℕ) : ExactPolynomialComap a (p ^ n) n := by
  simpa using ExactPolynomialComap.abelianProd (Finset.range n) fun _ => h

theorem ExactPolynomialComap.X_pow2 (h : a.IsSaturated2) (n : ℕ) : ExactPolynomialComap a (X ^ n) n := by
  simpa using (ExactPolynomialComap.ratio_scalar_descends h (α := 1) (β := 0) (by simp)).pow n

end Truncation
end LocalModels
end AuxiliaryTheory
