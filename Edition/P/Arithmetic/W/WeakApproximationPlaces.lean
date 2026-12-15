/- Reading edition
Shows adding a higher-order term preserves order and builds elements close to one at a
chosen place and small elsewhere, yielding prescribed orders at finitely many places.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem order_add_of_higher2 (hM : OrderMul) (hA : upperTailAdd) (P : Place5 k F) {a b : F}
    (ha : a ≠ 0) (hb : P.OrderAtLeast3 (P.order3 a + 1) b) : a + b ≠ 0 ∧ P.order3 (a + b) = P.order3 a := by
  have hTailSum : P.OrderAtLeast3 (P.order3 a) (a + b) := hA k F P _ a b (Or.inr le_rfl) (P.bounded_mono232 (by omega) hb)
  have hSumNeZero : a + b ≠ 0 := by
    intro h0
    have hb' : b = -a := eq_neg_of_add_eq_zero_right h0
    rw [hb'] at hb
    rcases hb with h | h
    · exact ha (neg_eq_zero.mp h)
    · rw [P.order_neg10 hM] at h
      omega
  refine ⟨hSumNeZero, le_antisymm ?_ ((P.upperTail_iff_of_ne_zero hSumNeZero).mp hTailSum)⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 : P.OrderAtLeast3 (P.order3 a + 1) (a + b) := Or.inr (by omega)
  have h2 := P.bounded_sub8 hM hA h1 hb
  rw [add_sub_cancel_right] at h2
  rcases h2 with h | h
  · exact ha h
  · omega

private theorem exists_approx_one_at_place (hU : IsolatingFunctionExists) (hM : OrderMul) (hA : upperTailAdd)
    (S : Finset (Place5 k F)) (P : Place5 k F) (hP : P ∈ S) (m : ℕ) :
    ∃ z : F, P.OrderAtLeast3 m (z - 1) ∧ ∀ Q ∈ S, Q ≠ P → Q.OrderAtLeast3 m z := by
  obtain ⟨u, hu0, huP, huQ⟩ := hU k F S P hP
  have hw0 : u ^ (m + 1) ≠ 0 := pow_ne_zero _ hu0
  have hMulValGe : ((m + 1 : ℕ) : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * P.order3 u := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ P.order3 u by omega)
      (show (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by positivity)
    simpa using this
  have h1P := order_add_of_higher2 hM hA P (one_ne_zero : (1 : F) ≠ 0)
    (b := u ^ (m + 1)) (Or.inr (by rw [P.order_one13 hM, P.order_pow18 hM hu0]; omega))
  rw [P.order_one13 hM] at h1P
  refine ⟨1 / (1 + u ^ (m + 1)), ?_, ?_⟩
  · have he : 1 / (1 + u ^ (m + 1)) - 1 = -u ^ (m + 1) / (1 + u ^ (m + 1)) := by
      rw [div_sub_one h1P.1]
      ring
    rw [he]
    refine Or.inr ?_
    rw [P.order_div9 hM (neg_ne_zero.mpr hw0) h1P.1, P.order_neg10 hM, h1P.2, P.order_pow18 hM hu0]
    push_cast at hMulValGe ⊢
    omega
  · intro Q hQ hQP
    have hMulValLe : ((m + 1 : ℕ) : ℤ) * Q.order3 u ≤ -((m + 1 : ℕ) : ℤ) := by
      have := mul_le_mul_of_nonneg_left (show Q.order3 u ≤ -1 by have := huQ Q hQ hQP; omega)
        (show (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by positivity)
      simpa using this
    have hTailPow := order_add_of_higher2 hM hA Q hw0 (b := 1)
      (Or.inr (by rw [Q.order_one13 hM, Q.order_pow18 hM hu0]; omega))
    rw [add_comm] at hTailPow
    refine Or.inr ?_
    rw [Q.order_div9 hM one_ne_zero hTailPow.1, Q.order_one13 hM, hTailPow.2, Q.order_pow18 hM hu0]
    push_cast at hMulValLe ⊢
    omega

theorem weak_approximation : WeakApproximationStep := by
  intro hU hM hA _ _ _ k F _ _ _ _ S h n
  let m : ℕ := ∑ P ∈ S, ∑ Q ∈ S, (n P - P.order3 (h Q)).natAbs
  have hm : ∀ P ∈ S, ∀ Q ∈ S, n P ≤ (m : ℤ) + P.order3 (h Q) := by
    intro P hP Q hQ
    have h1 : (n P - P.order3 (h Q)).natAbs ≤ ∑ Q' ∈ S, (n P - P.order3 (h Q')).natAbs :=
      Finset.single_le_sum (f := fun Q' => (n P - P.order3 (h Q')).natAbs)
        (fun _ _ => Nat.zero_le _) hQ
    have h2 : ∑ Q' ∈ S, (n P - P.order3 (h Q')).natAbs ≤ m :=
      Finset.single_le_sum (f := fun P' => ∑ Q' ∈ S, (n P' - P'.order3 (h Q')).natAbs)
        (fun _ _ => Nat.zero_le _) hP
    have h3 : ((n P - P.order3 (h Q)).natAbs : ℤ) ≤ m := by exact_mod_cast h1.trans h2
    have h4 : n P - P.order3 (h Q) ≤ ((n P - P.order3 (h Q)).natAbs : ℤ) := Int.le_natAbs
    linarith
  choose! z hLt hz2 using fun P (hP : P ∈ S) => exists_approx_one_at_place hU hM hA S P hP m
  refine ⟨∑ Q ∈ S, z Q * h Q, fun P hP => ?_⟩
  have hsum : ∑ Q ∈ S, z Q * h Q - h P =
      ∑ Q ∈ S, (z Q - if Q = P then 1 else 0) * h Q := by
    simp [sub_mul, Finset.sum_sub_distrib, ite_mul, hP]
  rw [hsum]
  refine P.bounded_sum27 hA S _ _ (fun Q hQ => ?_)
  have hTailShift : P.OrderAtLeast3 m (z Q - if Q = P then 1 else 0) := by
    split_ifs with hQP
    · subst hQP
      exact hLt Q hQ
    · simpa using hz2 Q hQ P hP (Ne.symm hQP)
  exact P.bounded_mono232 (hm P hP Q hQ) (P.bounded_mul67 hM hTailShift (Or.inr le_rfl))

end ArithmeticCore.ValuedFunctionFields
