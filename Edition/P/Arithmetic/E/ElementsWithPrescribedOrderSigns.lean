/- Reading edition
Establishes basic order identities for inverses, negatives, powers and sums, then
constructs elements with positive order at one place and negative order at each place of a
finite set.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private lemma order_one16 (hC : orderConstZero) (P : Place5 k F) : P.order3 (1 : F) = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma order_inv13 (hM : OrderMul) (hC : orderConstZero) (P : Place5 k F) {a : F} (ha : a ≠ 0) :
    P.order3 a⁻¹ = -P.order3 a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, order_one16 hC P] at h
  omega

private lemma order_neg8 (hM : OrderMul) (hC : orderConstZero) (P : Place5 k F) {a : F} (ha : a ≠ 0) :
    P.order3 (-a) = P.order3 a := by
  have h1 : P.order3 (algebraMap k F (-1)) = 0 := hC k F P (-1) (neg_ne_zero.2 one_ne_zero)
  have h := hM k F P (algebraMap k F (-1)) a (by simp) ha
  rw [h1, zero_add] at h
  simpa using h

private lemma order_pow17 (hM : OrderMul) (hC : orderConstZero) (P : Place5 k F) {z : F} (hz : z ≠ 0)
    (n : ℕ) : P.order3 (z ^ n) = n * P.order3 z := by
  induction n with
  | zero => simp [order_one16 hC P]
  | succ n ih =>
    rw [pow_succ, hM k F P _ _ (pow_ne_zero _ hz) hz, ih]
    push_cast
    ring

private lemma add_ne_zero_and_order_eq_left_of_lt (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (P : Place5 k F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (h : P.order3 a < P.order3 b) :
    a + b ≠ 0 ∧ P.order3 (a + b) = P.order3 a := by
  have hnb := order_neg8 hM hC P hb
  have hs : P.OrderAtLeast3 (P.order3 a) (a + b) := hA k F P _ a b (Or.inr le_rfl) (Or.inr h.le)
  have hab : a + b ≠ 0 := by
    intro h0
    have : a = -b := eq_neg_of_add_eq_zero_left h0
    rw [this, hnb] at h
    exact lt_irrefl _ h
  refine ⟨hab, ?_⟩
  rcases hs with h0 | hle
  · exact absurd h0 hab
  by_contra hNonzero
  have hlt : P.order3 a + 1 ≤ P.order3 (a + b) := by omega
  have hsum : P.OrderAtLeast3 (P.order3 a + 1) (a + b + -b) :=
    hA k F P _ _ _ (Or.inr hlt) (Or.inr (by rw [hnb]; omega))
  rcases hsum with h0 | h1
  · exact ha (by simpa using h0)
  · simp at h1

private lemma exists_pos_order_neg_order (hS : PlacesSeparated) (hM : OrderMul) (hC : orderConstZero) {P Q : Place5 k F}
    (hPQ : P ≠ Q) : ∃ z : F, z ≠ 0 ∧ 0 < P.order3 z ∧ Q.order3 z < 0 := by
  obtain ⟨a, ha, hPa, hQa⟩ := hS k F P Q hPQ
  obtain ⟨b, hb, hQb, hPb⟩ := hS k F Q P hPQ.symm
  refine ⟨a * b⁻¹, mul_ne_zero ha (inv_ne_zero hb), ?_, ?_⟩
  · rw [hM k F P _ _ ha (inv_ne_zero hb), order_inv13 hM hC P hb]
    omega
  · rw [hM k F Q _ _ ha (inv_ne_zero hb), order_inv13 hM hC Q hb]
    omega

private lemma exists_pos_at_place_neg_on_finset (hS : PlacesSeparated) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hR : memRingIffUpperTail)
    (P : Place5 k F) (T : Finset (Place5 k F)) (hP : P ∉ T) :
    ∃ u : F, u ≠ 0 ∧ 0 < P.order3 u ∧ ∀ Q ∈ T, Q.order3 u < 0 := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ : ∃ x : F, x ∉ P.R := by
      by_contra h
      push Not at h
      exact P.ne_top (eq_top_iff.2 fun x _ => h x)
    have hx' : ¬ P.OrderAtLeast3 0 x := fun h => hx ((hR k F P x).2 h)
    simp only [Place5.OrderAtLeast3, not_or, not_le] at hx'
    refine ⟨x⁻¹, inv_ne_zero hx'.1, ?_, by simp⟩
    rw [order_inv13 hM hC P hx'.1]
    omega
  | @insert Q T hLogQ ih =>
    have hPNotMem : P ∉ T := fun h => hP (Finset.mem_insert_of_mem h)
    have hPQ : P ≠ Q := fun h => hP (h ▸ Finset.mem_insert_self P T)
    obtain ⟨y, hy, hPy, hQy⟩ := ih hPNotMem
    obtain ⟨z, hz, hPz, hQz⟩ := exists_pos_order_neg_order hS hM hC hPQ
    by_cases hNeg9 : Q.order3 y < 0
    · refine ⟨y, hy, hPy, fun Q' hQ' => ?_⟩
      rcases Finset.mem_insert.1 hQ' with rfl | hQ'
      · exact hNeg9
      · exact hQy Q' hQ'
    push Not at hNeg9
    set N := T.sup fun Q' => (-(Q'.order3 y)).toNat
    set r := N + 1 with hr
    have hzr : z ^ r ≠ 0 := pow_ne_zero _ hz
    have hValPow : ∀ Q' : Place5 k F, Q'.order3 (z ^ r) = (r : ℤ) * Q'.order3 z :=
      fun Q' => order_pow17 hM hC Q' hz r
    have hr1 : (1 : ℤ) ≤ r := by simp [hr]
    have hValLt : Q.order3 (z ^ r) < Q.order3 y := by
      rw [hValPow]; nlinarith
    obtain ⟨hu, hUv⟩ := add_ne_zero_and_order_eq_left_of_lt hM hA hC Q hzr hy hValLt
    rw [add_comm] at hu hUv
    refine ⟨y + z ^ r, hu, ?_, fun Q' hQ' => ?_⟩
    · have hsum : P.OrderAtLeast3 1 (y + z ^ r) :=
        hA k F P 1 y (z ^ r) (Or.inr (by omega)) (Or.inr (by rw [hValPow]; nlinarith))
      rcases hsum with h0 | h1
      · exact absurd h0 hu
      · omega
    rcases Finset.mem_insert.1 hQ' with rfl | hQ'
    · rw [hUv, hValPow]; nlinarith
    have hQSpec := hQy Q' hQ'
    by_cases hNonneg66 : 0 ≤ Q'.order3 z
    · have hlt : Q'.order3 y < Q'.order3 (z ^ r) := by rw [hValPow]; nlinarith
      rw [(add_ne_zero_and_order_eq_left_of_lt hM hA hC Q' hy hzr hlt).2]
      exact hQSpec
    · push Not at hNonneg66
      have hle : (((-(Q'.order3 y)).toNat : ℕ) : ℤ) ≤ N :=
        Nat.cast_le.2 (Finset.le_sup (f := fun Q' => (-(Q'.order3 y)).toNat) hQ')
      have hNegLeToNat : -(Q'.order3 y) ≤ (((-(Q'.order3 y)).toNat : ℕ) : ℤ) := Int.self_le_toNat _
      have hrN : (r : ℤ) = N + 1 := by simp [hr]
      have hlt : Q'.order3 (z ^ r) < Q'.order3 y := by rw [hValPow]; nlinarith
      have h := (add_ne_zero_and_order_eq_left_of_lt hM hA hC Q' hzr hy hlt).2
      rw [add_comm] at h
      rw [h, hValPow]
      nlinarith

theorem exists_function_with_prescribed_signs : IsolatingFunctionStep := by
  intro hS hM hA hC hR k F _ _ _ _ S P _
  obtain ⟨u, hu, hUProp, hT⟩ := exists_pos_at_place_neg_on_finset hS hM hA hC hR P (S.erase P) (by simp)
  exact ⟨u, hu, hUProp, fun Q hQ hQP => hT Q (Finset.mem_erase.2 ⟨hQP, hQ⟩)⟩

end ArithmeticCore.ValuedFunctionFields
