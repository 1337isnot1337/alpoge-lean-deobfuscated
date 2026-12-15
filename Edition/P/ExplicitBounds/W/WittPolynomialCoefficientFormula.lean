/- Reading edition
Splits Witt vectors into initial and remaining coordinates and derives a derivative
formula for each positive coordinate of a polynomial evaluation in characteristic p.
-/

import Mathlib

section

noncomputable section

namespace ArithBounds.WittRootLifting

open Polynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem coeff_iterate_verschiebung_eq_zero (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem iterate_verschiebung_coeff_self (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem mul_iterate_verschiebung (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply _ j d, ih, Function.iterate_succ_apply' (⇑WittVector.frobenius),
      Function.iterate_succ_apply (⇑WittVector.verschiebung), mul_comm _ d,
      WittVector.verschiebung_mul_frobenius, mul_comm]

theorem iterate_frobenius_coeff_zero [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

def initialPart (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def remainingPart (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem initialPart_add_remainingPart (a : WittVector p S) (j : ℕ) : initialPart a j + remainingPart a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [initialPart, remainingPart, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [initialPart, remainingPart, WittVector.coeff_mk]; split_ifs <;> simp

theorem remainingPart_eq_verschiebung_shift (a : WittVector p S) (j : ℕ) :
    remainingPart a j = (⇑WittVector.verschiebung)^[j] ((remainingPart a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [remainingPart, WittVector.coeff_mk, hi]

theorem add_iterate_verschiebung_coeff (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      initialPart y j + (⇑WittVector.verschiebung)^[j] ((remainingPart y j).shift j + e) := by
    rw [iterate_map_add, ← remainingPart_eq_verschiebung_shift, ← add_assoc, initialPart_add_remainingPart]
  rw [hsum, WittVector.coeff_add_of_disjoint, iterate_verschiebung_coeff_self,
    WittVector.add_coeff_zero, WittVector.shift_coeff]
  · simp [initialPart, remainingPart, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (coeff_iterate_verschiebung_eq_zero _ hi)
    · exact Or.inl (by simp [initialPart, WittVector.coeff_mk, hi])

theorem eval_coeff_zero (g : (WittVector p S)[X]) (x : WittVector p S) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [eval_map]
  exact (eval₂_hom WittVector.constantCoeff x).symm

theorem eval_coeff_zero_congr (f : (WittVector p S)[X]) {a b : WittVector p S}
    (h : a.coeff 0 = b.coeff 0) : (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  rw [eval_coeff_zero, eval_coeff_zero, h]

theorem eval_coeff_eq_initial_add_derivative [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ}
    (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (initialPart θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  obtain ⟨k, hk⟩ := binomExpansion g (initialPart θ j) (remainingPart θ j)
  have key : g.eval θ = g.eval (initialPart θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (initialPart θ j) + k * remainingPart θ j) *
        (remainingPart θ j).shift j) := by
    rw [← mul_iterate_verschiebung, ← remainingPart_eq_verschiebung_shift]
    conv_lhs => rw [← initialPart_add_remainingPart θ j]
    rw [hk]
    ring
  have hw : ((derivative g).eval (initialPart θ j) + k * remainingPart θ j).coeff 0 =
      ((derivative g).eval θ).coeff 0 := by
    have h0 : (remainingPart θ j).coeff 0 = 0 := by simp [remainingPart, WittVector.coeff_mk, hj]
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, h0, mul_zero, add_zero]
    exact eval_coeff_zero_congr _ (by simp [initialPart, WittVector.coeff_mk, hj])
  rw [key, add_iterate_verschiebung_coeff, WittVector.mul_coeff_zero, iterate_frobenius_coeff_zero,
    hw, WittVector.shift_coeff]
  simp [remainingPart, WittVector.coeff_mk]

end ArithBounds.WittRootLifting
