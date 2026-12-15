/- Reading edition
Shows that monic reduction preserves weighted homogeneity and derives homogeneity of
degree Nw for the companion expression associated with a polynomial of weight w.
-/

import P.ExplicitBounds.A.AdjoinRootNormBaseChange
import P.Arithmetic.N.NumberFieldCurveHeightStatementsPart2

noncomputable section
namespace ArithBounds.Curves2
open Polynomial ArithmeticCore.D

section Weight
variable {K : Type} [Field K]

private theorem weighted_homogeneous_one_iff_homogeneous {σ : Type} (p : MvPolynomial σ K) (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) n ↔ p.IsHomogeneous n := by
  have hw (d : σ →₀ ℕ) :
      Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · exact_mod_cast (hw d).symm.trans (h hd)
  · rw [hw, h hd]

def IsWeightedHomogeneous2 (a : ℕ) (n : ℤ) (u : (BinaryPolynomial K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace IsWeightedHomogeneous2
variable {a : ℕ}

theorem topPath (n : ℤ) : IsWeightedHomogeneous2 a n (0 : (BinaryPolynomial K)[X]) := fun i => by
  rw [coeff_zero]
  exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem mul {n m : ℤ} {u v : (BinaryPolynomial K)[X]} (hu : IsWeightedHomogeneous2 a n u) (hWitness : IsWeightedHomogeneous2 a m v) :
    IsWeightedHomogeneous2 a (n + m) (u * v) := fun k => by
  rw [coeff_mul]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
  convert (hu x.1).mul (hWitness x.2) using 1
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  push_cast
  ring

theorem sub2 {n : ℤ} {u v : (BinaryPolynomial K)[X]} (hu : IsWeightedHomogeneous2 a n u) (hWitness : IsWeightedHomogeneous2 a n v) :
    IsWeightedHomogeneous2 a n (u - v) := fun i => by
  rw [coeff_sub]
  exact (hu i).sub (hWitness i)

theorem add {n : ℤ} {u v : (BinaryPolynomial K)[X]} (hu : IsWeightedHomogeneous2 a n u) (hWitness : IsWeightedHomogeneous2 a n v) :
    IsWeightedHomogeneous2 a n (u + v) := fun i => by
  rw [coeff_add]
  exact (hu i).add (hWitness i)

theorem X_pow2 (j : ℕ) : IsWeightedHomogeneous2 a (a * (j : ℤ)) (X ^ j : (BinaryPolynomial K)[X]) := fun i => by
  rw [coeff_X_pow]
  split_ifs with h
  · rw [h, sub_self]
    exact MvPolynomial.isWeightedHomogeneous_one K _
  · exact MvPolynomial.isWeightedHomogeneous_zero K _ _

private theorem exists_homogeneous_division {N : ℕ} {n : ℤ} {G u : (BinaryPolynomial K)[X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : IsWeightedHomogeneous2 a (a * (N : ℤ)) G) (hu : IsWeightedHomogeneous2 a n u) :
    ∃ f r : (BinaryPolynomial K)[X], IsWeightedHomogeneous2 a (n - a * (N : ℤ)) f ∧ IsWeightedHomogeneous2 a n r ∧
      r.degree < G.degree ∧ r + G * f = u := by
  obtain ⟨k, hk⟩ : ∃ k, u.natDegree = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing u with
  | _ k ih =>
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, topPath _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have hNLeK : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have hGNeZero : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact hGNeZero hb
  have hlc : u.coeff k ≠ 0 := hk ▸ leadingCoeff_ne_zero.mpr hu0
  set c : (BinaryPolynomial K)[X] := C (u.coeff k) * X ^ (k - N) with hc
  have hWeightC : IsWeightedHomogeneous2 a (n - a * (N : ℤ)) c := fun i => by
    rw [hc, coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h, show n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * k by
        rw [Nat.cast_sub hNLeK]; ring]
      exact hu k
    · exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have hWeightSubMul : IsWeightedHomogeneous2 a n (u - c * G) := hu.sub2 (by simpa using hWeightC.mul hw)
  by_cases hu' : u - c * G = 0
  · exact ⟨c, 0, hWeightC, topPath _, by simpa [bot_lt_iff_ne_bot] using hGNeZero,
      by linear_combination -hu'⟩
  have hDegreeMulEq : (c * G).degree = u.degree := by
    rw [hG.degree_mul, hc, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hGNeZero,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel hNLeK]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, hc, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).natDegree < k :=
    hk ▸ natDegree_lt_natDegree hu' (degree_sub_lt_left hDegreeMulEq.symm hu0 hlead)
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ hlt hWeightSubMul rfl
  exact ⟨f + c, r, hf.add hWeightC, hr, hrd, by linear_combination he⟩

theorem mod_by_monic {N : ℕ} {n : ℤ} {G u : (BinaryPolynomial K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : IsWeightedHomogeneous2 a (a * (N : ℤ)) G) (hu : IsWeightedHomogeneous2 a n u) : IsWeightedHomogeneous2 a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := exists_homogeneous_division hG hN hw hu
  rwa [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]

end IsWeightedHomogeneous2

theorem Admissible2.weighted_homogeneous_of_curve_conditions {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) :
    IsWeightedHomogeneous2 a (a * (N : ℤ)) G := fun i => by
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi]
      ring
    rw [he, weighted_homogeneous_one_iff_homogeneous]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem upper_companion_is_homogeneous {a N w : ℕ} {G H : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G)
    (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i)) (hCoeffZero15 : ∀ i, w < a * i → H.coeff i = 0) :
    (normInAdjoinRoot G H).IsHomogeneous (N * w) := by
  have hWeightH : IsWeightedHomogeneous2 a (w : ℤ) H := fun i => by
    by_cases hi : a * i ≤ w
    · rw [← Nat.cast_mul, ← Nat.cast_sub hi, weighted_homogeneous_one_iff_homogeneous]
      exact hH i
    · rw [hCoeffZero15 i (by omega)]
      exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  rw [← weighted_homogeneous_one_iff_homogeneous, normInAdjoinRoot,
    Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG.monic).basis, Matrix.det_apply']
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← map_intCast (MvPolynomial.C : K →+* BinaryPolynomial K)]
  refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
  have hsum : ∑ i, ((w : ℤ) + a * ((i : Fin (AdjoinRoot.powerBasis' hG.monic).dim) : ℕ) -
      a * ((σ i : Fin _) : ℕ)) = ((N * w : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin (AdjoinRoot.powerBasis' hG.monic).dim => (a : ℤ) * (i : ℕ)),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
    push_cast
    ring
  rw [← hsum]
  refine MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => ?_
  rw [left_mul_matrix_adjoin_root_entry]
  exact IsWeightedHomogeneous2.mod_by_monic hG.monic hG.deg (Admissible2.weighted_homogeneous_of_curve_conditions hG)
    (hWeightH.mul (IsWeightedHomogeneous2.X_pow2 i)) (σ i)

end Weight

end ArithBounds.Curves2
