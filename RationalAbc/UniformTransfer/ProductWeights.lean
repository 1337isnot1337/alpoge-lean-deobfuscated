import RationalAbc.Auxiliary.Divisibility
import RationalAbc.Membership.Weights
import RationalAbc.UniformTransfer.Descent

/-!
# Weights of products of Witt vectors

Let p be prime and count the level-i variable of a Witt vector with
weight p^i. Every monomial of the j-th Witt multiplication polynomial
then has weight exactly p^j in each of the two inputs, and it involves no
variable of level above j (`wittMul_support_weight_and_vanishing`).
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint
open RationalAbcReading.Membership

noncomputable section

namespace RationalAbcReading.UniformTransfer

open MvPolynomial

section

variable (p : ℕ)

-- Project 11 · P.M93719 · line 11
private def wittInputWeight (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0

-- Project 11 · P.M93719 · lines 13–19
private theorem weightedHomogeneous_witt_sum {σ : Type*} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ)
    (e n : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, i ≤ n)
    (hf : ∀ i ∈ s, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ s, C ((p : ℤ) ^ i) * f i ^ p ^ (n - i)) (e * p ^ n) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  convert (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul ((hf i hi).pow (p ^ (n - i))) using 1
  rw [smul_eq_mul, zero_add, mul_left_comm, ← pow_add, Nat.sub_add_cancel (hs i hi)]

-- Project 11 · P.M93719 · lines 21–30
private theorem weightedHomogeneous_rename_wittPoly (b c : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (wittInputWeight p b) (rename (Prod.mk c) (wittPolynomial p ℤ n))
      ((if c = b then 1 else 0) * p ^ n) := by
  have h := weightedHomogeneous_witt_sum p (wittInputWeight p b) (fun i => X (c, i))
    (if c = b then 1 else 0) n (Finset.range (n + 1))
    (fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) fun i _ => by
      convert isWeightedHomogeneous_X ℤ (wittInputWeight p b) (c, i) using 1
      split_ifs <;> simp [wittInputWeight, *]
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow]

-- Project 11 · P.M93719 · lines 32–64
private theorem weightedHomogeneous_wittMul [Fact p.Prime] (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (wittInputWeight p b) (WittVector.wittMul p n) (p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hWittMulBind : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n)) (X 0 * X 1 : MvPolynomial _ ℤ) :=
    wittStructureInt_prop p _ n
  have hsum : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ _), bind₁_X_right]
  rw [hsum, map_mul, bind₁_X_right, bind₁_X_right, Finset.sum_range_succ, Nat.sub_self, pow_zero,
    pow_one] at hWittMulBind
  have hProdWeightedHomogeneous : IsWeightedHomogeneous (wittInputWeight p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
      (p ^ n) := by
    convert (weightedHomogeneous_rename_wittPoly p b 0 n).mul
      (weightedHomogeneous_rename_wittPoly p b 1 n) using 1
    fin_cases b <;> simp
  have hWittMulWeight := weightedHomogeneous_witt_sum p (wittInputWeight p b) (WittVector.wittMul p) 1 n
    (Finset.range n) (fun i hi => (Finset.mem_range.mp hi).le)
    fun i hi => by simpa using ih i (Finset.mem_range.mp hi)
  rw [one_mul] at hWittMulWeight
  have htop : IsWeightedHomogeneous (wittInputWeight p b)
      (C ((p : ℤ) ^ n) * WittVector.wittMul p n) (p ^ n) := by
    rw [← mem_weightedHomogeneousSubmodule] at hProdWeightedHomogeneous hWittMulWeight ⊢
    rw [eq_sub_of_add_eq' hWittMulBind]
    exact Submodule.sub_mem _ hProdWeightedHomogeneous hWittMulWeight
  intro m hm
  apply htop
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

end

-- Project 11 · P.M93719 · lines 68–84
theorem wittMul_support_weight_and_vanishing (p : ℕ) [Fact p.Prime] (j : ℕ) {a : Fin 2 × ℕ →₀ ℕ}
    (ha : a ∈ (WittVector.wittMul p j).support) (b : Fin 2) :
    (∑ i ∈ Finset.range (j + 1), a (b, i) * p ^ i = p ^ j) ∧ ∀ i, j < i → a (b, i) = 0 := by
  have hsupp : ∀ x, a x ≠ 0 → x.2 < j + 1 := fun x hx => by
    have hMemWittMulVars : x ∈ (WittVector.wittMul p j).vars :=
      (mem_vars_iff_mem_support x).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hx⟩
    exact Finset.mem_range.mp
      (Finset.mem_product.mp (wittStructureInt_vars p (X 0 * X 1) j hMemWittMulVars)).2
  refine ⟨?_, fun i hi => by_contra fun h => by have := hsupp (b, i) h; omega⟩
  have hsub : a.support ⊆ Finset.univ ×ˢ Finset.range (j + 1) := fun x hx =>
    Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_range.mpr (hsupp x (Finsupp.mem_support_iff.mp hx))⟩
  rw [← weightedHomogeneous_wittMul p b j (mem_support_iff.mp ha), Finsupp.weight_apply,
    Finsupp.sum_of_support_subset a hsub (fun x c => c • wittInputWeight p b x) fun _ _ => zero_smul _ _,
    Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases b <;> simp [wittInputWeight]

end RationalAbcReading.UniformTransfer
