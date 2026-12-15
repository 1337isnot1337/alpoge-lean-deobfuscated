/- Reading edition
Derives integer quadratic scaling, invariance under torsion translations and a quadratic
bound for finite sums from nonnegativity and the parallelogram identity.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
set_option autoImplicit false

namespace CanonicalHeights2.P.QuadraticGroupFunctions

variable {T : Type} [AddCommGroup T] {q : T → ℝ}

theorem quadratic_zsmul_recurrence (h : CanonicalHeights2.IsNonnegativeQuadratic q) (x y : T) (k : ℤ) :
    q (x + (k + 1) • y) + q (x + (k - 1) • y) = 2 * q (x + k • y) + 2 * q y := by
  have e := h.2 (x + k • y) y
  rwa [show x + k • y + y = x + (k + 1) • y by rw [add_smul, one_smul, add_assoc],
    show x + k • y - y = x + (k - 1) • y by rw [sub_smul, one_smul, add_sub_assoc]] at e

theorem quadratic_add_zsmul (h : CanonicalHeights2.IsNonnegativeQuadratic q) (x y : T) (k : ℤ) :
    q (x + k • y) = q x + k * (q (x + y) - q x - q y) + (k : ℝ) ^ 2 * q y := by
  suffices H : q (x + k • y) = q x + k * (q (x + y) - q x - q y) + (k : ℝ) ^ 2 * q y ∧
      q (x + (k + 1) • y) = q x + (k + 1) * (q (x + y) - q x - q y) + ((k : ℝ) + 1) ^ 2 * q y from H.1
  induction k using Int.induction_on with
  | zero =>
    constructor
    · simp
    · simp only [zero_add, one_smul, Int.cast_zero]
      ring
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e := quadratic_zsmul_recurrence h x y ((k : ℤ) + 1)
    rw [add_sub_cancel_right, h1, h2] at e
    constructor
    · rw [h2]
      push_cast
      ring
    · push_cast at e ⊢
      linarith
  | pred k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e := quadratic_zsmul_recurrence h x y (-(k : ℤ))
    rw [h1, h2] at e
    constructor
    · push_cast at e ⊢
      linarith
    · rw [sub_add_cancel, h1]
      push_cast
      ring

theorem quadratic_zero2 (h : CanonicalHeights2.IsNonnegativeQuadratic q) : q 0 = 0 := by
  have e := h.2 0 0
  rw [add_zero, sub_zero] at e
  linarith

theorem smul (h : CanonicalHeights2.IsNonnegativeQuadratic q) (n : ℤ) (a : T) : q (n • a) = (n : ℝ) ^ 2 * q a := by
  have e := quadratic_add_zsmul h 0 a n
  rw [zero_add, zero_add, quadratic_zero2 h] at e
  rw [e]
  ring

theorem quadratic_add_torsion (h : CanonicalHeights2.IsNonnegativeQuadratic q) (a b : T) (hb : IsOfFinAddOrder b) : q (a + b) = q a := by
  obtain ⟨n, hn, e⟩ := hb.exists_nsmul_eq_zero
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have e1 := smul h n b
  have e2 := quadratic_add_zsmul h a b n
  rw [natCast_zsmul, e] at e1 e2
  rw [quadratic_zero2 h] at e1
  rw [add_zero, ← e1] at e2
  push_cast at e1 e2
  have h1 : q b = 0 := (mul_eq_zero.1 e1.symm).resolve_left (pow_ne_zero 2 hn')
  have h2 : (n : ℝ) * (q (a + b) - q a - q b) = 0 := by linarith
  have h3 := (mul_eq_zero.1 h2).resolve_left hn'
  linarith

theorem quadratic_list_sum_le_length_sq_mul (h : CanonicalHeights2.IsNonnegativeQuadratic q) (t : ℝ) (l : List T) (hl : ∀ b ∈ l, q b ≤ t) : q l.sum ≤ (l.length : ℝ) ^ 2 * t := by
  induction l with
  | nil => simp [quadratic_zero2 h]
  | cons y l ih =>
    have h1 := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have h2 := hl y List.mem_cons_self
    rw [List.sum_cons, List.length_cons, add_comm y]
    rcases Nat.eq_zero_or_pos l.length with h0 | h0
    · obtain rfl := List.length_eq_zero_iff.1 h0
      simpa using h2
    · have hm : (0 : ℝ) < l.length := by exact_mod_cast h0
      have e := quadratic_add_zsmul h l.sum y (-(l.length : ℤ))
      have h3 := h.1 (l.sum + (-(l.length : ℤ)) • y)
      rw [e] at h3
      push_cast at h3 ⊢
      have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (l.length : ℝ))
      have h5 : (l.length : ℝ) * (q (l.sum + y) - q l.sum - q y) ≤ l.length * (2 * l.length * t) := by
        linarith
      have hLe := le_of_mul_le_mul_left h5 hm
      linarith

end CanonicalHeights2.P.QuadraticGroupFunctions

theorem CanonicalHeights2.P.quadratic_height_laws : CanonicalHeights2.QuadraticHeightLaws := by
  intro T _ q h
  refine ⟨CanonicalHeights2.P.QuadraticGroupFunctions.smul h, CanonicalHeights2.P.QuadraticGroupFunctions.quadratic_add_torsion h, ?_⟩
  rintro S n t ht hS a ⟨l, hn, hl, rfl⟩
  have h1 := CanonicalHeights2.P.QuadraticGroupFunctions.quadratic_list_sum_le_length_sq_mul h t l fun b hb => by
    rcases hl b hb with h2 | h2
    · exact hS b h2
    · have e := CanonicalHeights2.P.QuadraticGroupFunctions.smul h (-1) b
      have h3 := hS _ h2
      rw [neg_one_zsmul] at e
      push_cast at e
      linarith
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ ht)
  have h4 : (l.length : ℝ) ≤ n := by exact_mod_cast hn
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h4 2
