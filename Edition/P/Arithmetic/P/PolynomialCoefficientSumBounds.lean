/- Reading edition
Develops absolute coefficient sum estimates for integer multivariate polynomials and
controls polynomial size under variable substitution and formation of quotient relations.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements

noncomputable section

namespace ArithmeticCore.TangentBounds.ProjectiveTangentHeight

open MvPolynomial ArithmeticCore.V.Vojta

variable {σ τ : Type}

section Size

def coeffSumNorm3 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_sum_norm_eq_sum_of_support_subset3 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    coeffSumNorm3 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem coeff_sum_norm_add_le4 (P Q : MvPolynomial σ ℤ) : coeffSumNorm3 (P + Q) ≤ coeffSumNorm3 P + coeffSumNorm3 Q := by
  classical
  rw [coeff_sum_norm_eq_sum_of_support_subset3 (support_add (p := P) (q := Q)),
    coeff_sum_norm_eq_sum_of_support_subset3 (Finset.subset_union_left (s₂ := Q.support)),
    coeff_sum_norm_eq_sum_of_support_subset3 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem coeff_sum_norm_neg (P : MvPolynomial σ ℤ) : coeffSumNorm3 (-P) = coeffSumNorm3 P := by
  simp [coeffSumNorm3, support_neg, Int.natAbs_neg]

theorem coeff_sum_norm_monomial2 (m : σ →₀ ℕ) (c : ℤ) : coeffSumNorm3 (monomial m c) = c.natAbs := by
  classical
  unfold coeffSumNorm3
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [coeff_monomial]

theorem coeff_sum_norm_one3 : coeffSumNorm3 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, coeff_sum_norm_monomial2]; rfl

theorem coeff_sum_norm_sum_le2 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffSumNorm3 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, coeffSumNorm3 (f j) := by
  classical
  refine Finset.induction_on s (by simp [coeffSumNorm3]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coeff_sum_norm_add_le4 _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_sum_norm_mul_le2 (P Q : MvPolynomial σ ℤ) : coeffSumNorm3 (P * Q) ≤ coeffSumNorm3 P * coeffSumNorm3 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, monomial_mul_monomial]
  calc coeffSumNorm3 (P * Q)
      = coeffSumNorm3 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        rw [h]
    _ ≤ ∑ a ∈ P.support, coeffSumNorm3 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        coeff_sum_norm_sum_le2 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (coeff_sum_norm_sum_le2 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => coeff_sum_norm_monomial2 _ _))
    _ = coeffSumNorm3 P * coeffSumNorm3 Q := by
        unfold coeffSumNorm3
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem coeff_sum_norm_pow_le2 (P : MvPolynomial σ ℤ) (k : ℕ) : coeffSumNorm3 (P ^ k) ≤ coeffSumNorm3 P ^ k := by
  induction k with
  | zero => simp [coeff_sum_norm_one3]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coeff_sum_norm_mul_le2 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coeff_sum_norm_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffSumNorm3 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, coeffSumNorm3 (f j) := by
  classical
  refine Finset.induction_on s (by simp [coeff_sum_norm_one3]) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (coeff_sum_norm_mul_le2 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem bounded_mono152 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem bounded_X_pow {g e : ℕ} (b : σ) (he : e ≤ g) : Bounded2 g (X b ^ e : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow]; exact he, ?_⟩
  have h := coeff_sum_norm_monomial2 (Finsupp.single b e) (1 : ℤ)
  rw [← X_pow_eq_monomial] at h
  change coeffSumNorm3 _ ≤ _
  rw [h]
  exact Nat.one_le_two_pow

theorem bounded_X {g : ℕ} (a : σ) (hg : 1 ≤ g) : Bounded2 g (X a : MvPolynomial σ ℤ) := by
  simpa using bounded_X_pow (g := g) a hg

theorem bounded_bind_zero_or_X {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (φ : σ → MvPolynomial τ ℤ)
    (hφ : ∀ a, φ a = 0 ∨ ∃ l, φ a = X l) : Bounded2 g (bind₁ φ P) := by
  have h1 : ∀ a, (φ a).totalDegree ≤ 1 ∧ coeffSumNorm3 (φ a) ≤ 1 := fun a => by
    rcases hφ a with h | ⟨l, h⟩ <;> rw [h]
    · simp [coeffSumNorm3]
    · refine ⟨(totalDegree_X l).le, ?_⟩
      show coeffSumNorm3 (monomial (Finsupp.single l 1) (1 : ℤ)) ≤ 1
      rw [coeff_sum_norm_monomial2]
      simp
  have hm : ∀ m ∈ P.support, (bind₁ φ (monomial m (P.coeff m))).totalDegree ≤ g ∧
      coeffSumNorm3 (bind₁ φ (monomial m (P.coeff m))) ≤ (P.coeff m).natAbs := by
    intro m hm
    rw [bind₁_monomial]
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans (le_trans ?_ ((le_totalDegree hm).trans hP.1))
      rw [Finsupp.sum]
      exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left _ (h1 i).1).trans_eq (mul_one _))
    · refine (coeff_sum_norm_mul_le2 _ _).trans ?_
      rw [C_apply, coeff_sum_norm_monomial2]
      refine le_trans (Nat.mul_le_mul_left _ ((coeff_sum_norm_prod_le _ _).trans
        (Finset.prod_le_one fun i _ =>
          (coeff_sum_norm_pow_le2 _ _).trans (pow_le_one₀ (Nat.zero_le _) (h1 i).2)))) (by rw [mul_one])
  have hsum : bind₁ φ P = ∑ m ∈ P.support, bind₁ φ (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm' => (hm m hm').1), ?_⟩
  change coeffSumNorm3 _ ≤ _
  exact ((coeff_sum_norm_sum_le2 _ _).trans (Finset.sum_le_sum fun m hm' => (hm m hm').2)).trans hP.2

theorem bounded_X_mul_sub {g : ℕ} {A B : MvPolynomial σ ℤ} (hA : Bounded2 g A) (hB : Bounded2 g B) (l : σ) :
    Bounded2 (g + 1) (X l * B - A) := by
  have hneg : -A = C (-1) * A := by simp
  rw [sub_eq_add_neg, hneg]
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_mul _ _).trans ?_)), ?_⟩
  · rw [totalDegree_X]; have := hB.1; omega
  · rw [totalDegree_C]; have := hA.1; omega
  · change coeffSumNorm3 _ ≤ _
    rw [← hneg]
    refine (coeff_sum_norm_add_le4 _ _).trans ?_
    rw [coeff_sum_norm_neg]
    have hX : coeffSumNorm3 (X l * B) ≤ coeffSumNorm3 B := by
      refine (coeff_sum_norm_mul_le2 _ _).trans ?_
      show coeffSumNorm3 (monomial (Finsupp.single l 1) (1 : ℤ)) * _ ≤ _
      rw [coeff_sum_norm_monomial2]
      simp
    have hA2 : coeffSumNorm3 A ≤ 2 ^ g := hA.2
    have hBLeTwoPow : coeffSumNorm3 B ≤ 2 ^ g := hB.2
    rw [pow_succ]
    omega

end Size

end ArithmeticCore.TangentBounds.ProjectiveTangentHeight
