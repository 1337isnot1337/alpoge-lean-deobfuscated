import RationalAbc.RecursiveGrid.ShiftData
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.WittVector.Identities

/-!
# The linear coefficient of a Witt shift

Project 11, Q.M90070. Reading of Alpöge–Anonymous–Claude.
Differentiate the ghost equation at zero in characteristic zero.
Only there can the common power of p be cancelled. Apply the result
to a vector of independent variables over the integers and specialize
the variables to recover the recurrence over any commutative ring.
-/

open RationalAbcReading.WeightedCount.Support

noncomputable section
namespace RationalAbcReading.Preliminary.GridShift
open MvPolynomial
open scoped Polynomial ENNReal

namespace Ghost

theorem coeff_one_eq_derivative {R : Type*} [CommRing R] (f : R[X]) :
    f.coeff 1 = (Polynomial.derivative f).eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp

variable {p : ℕ} [Fact p.Prime]

theorem shifted_ghost {S : Type*} [CommRing S] (a : WittVector p S) (j : ℕ) :
    ∑ l ∈ Finset.range (j + 1), (p : S[X]) ^ l *
      ((WittVector.map Polynomial.C a + WittVector.teichmuller p (Polynomial.X : S[X])).coeff l) ^ p ^ (j - l)
      = Polynomial.C (WittVector.ghostComponent j a) + Polynomial.X ^ p ^ j := by
  have h1 := WittVector.ghostComponent_apply j
    (WittVector.map Polynomial.C a + WittVector.teichmuller p (Polynomial.X : S[X]))
  have h2 := WittVector.ghostComponent_apply j a
  rw [aeval_wittPolynomial] at h1 h2
  rw [map_add, WittVector.ghostComponent_teichmuller] at h1
  rw [← h1, h2]
  congr 1
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum]
  simp [WittVector.map_coeff]

theorem eval_zero {S : Type*} [CommRing S] (a : WittVector p S) (l : ℕ) :
    ((WittVector.map Polynomial.C a + WittVector.teichmuller p (Polynomial.X : S[X])).coeff l).eval 0
      = a.coeff l := by
  have h : WittVector.map (Polynomial.evalRingHom (0 : S))
      (WittVector.map Polynomial.C a + WittVector.teichmuller p (Polynomial.X : S[X])) = a := by
    have e1 : (Polynomial.evalRingHom (0:S)) Polynomial.X = 0 := by simp
    have e2 : WittVector.map (Polynomial.evalRingHom (0:S)) (WittVector.map Polynomial.C a) = a := by
      ext n; simp [WittVector.map_coeff]
    rw [map_add, WittVector.map_teichmuller, e1, WittVector.teichmuller_zero, add_zero, e2]
  conv_rhs => rw [← h]
  rw [WittVector.map_coeff]; rfl

theorem recurrence_charZero {S : Type*} [CommRing S] [IsDomain S] [CharZero S] (a : WittVector p S)
    (j : ℕ) (hj : 1 ≤ j) :
    ∑ l ∈ Finset.range (j + 1), a.coeff l ^ (p ^ (j - l) - 1) *
      ((WittVector.map Polynomial.C a + WittVector.teichmuller p (Polynomial.X : S[X])).coeff l).coeff 1
      = 0 := by
  set y := WittVector.map Polynomial.C a + WittVector.teichmuller p (Polynomial.X : S[X])
  have h := congrArg (fun q => (Polynomial.derivative q).eval 0) (shifted_ghost a j)
  have hp : 2 ≤ p ^ j := by
    have := Nat.one_lt_pow (n := j) (by omega) (Fact.out : p.Prime).one_lt
    omega
  have hr : (Polynomial.derivative (Polynomial.C (WittVector.ghostComponent j a) +
      Polynomial.X ^ p ^ j)).eval 0 = 0 := by
    rw [Polynomial.derivative_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_X_pow]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [zero_pow (by omega), mul_zero]
  rw [hr] at h
  have hl : (Polynomial.derivative (∑ l ∈ Finset.range (j + 1), (p : S[X]) ^ l *
      (y.coeff l) ^ p ^ (j - l))).eval 0 = (p : S) ^ j * ∑ l ∈ Finset.range (j + 1),
        a.coeff l ^ (p ^ (j - l) - 1) * (y.coeff l).coeff 1 := by
    rw [Finset.mul_sum, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro l hl
    have hlj : l ≤ j := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hl
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_pow]
    simp only [Polynomial.derivative_natCast, mul_zero, zero_mul, zero_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_C]
    rw [eval_zero, ← coeff_one_eq_derivative]
    have : (p : S) ^ j = (p : S) ^ l * ((p ^ (j - l) : ℕ) : S) := by
      rw [Nat.cast_pow, ← pow_add, Nat.add_sub_cancel' hlj]
    rw [this]; ring
  rw [hl] at h
  rcases mul_eq_zero.mp h with h0 | h0
  · exact absurd h0 (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  · exact h0

end Ghost

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

theorem linear_shift_recurrence (a : WittVector p S) (j : ℕ) (hj : 1 ≤ j) :
    ∑ l ∈ Finset.range (j + 1), a.coeff l ^ (p ^ (j - l) - 1) *
      ((WittVector.map Polynomial.C a + WittVector.teichmuller p (Polynomial.X : S[X])).coeff l).coeff 1
      = 0 := by
  set φ : MvPolynomial ℕ ℤ →+* S := MvPolynomial.eval₂Hom (Int.castRingHom S) a.coeff
  set A : WittVector p (MvPolynomial ℕ ℤ) := WittVector.mk p X
  have hA : WittVector.map φ A = a := by
    ext n; simp [A, φ, WittVector.map_coeff]
  have hy : WittVector.map (Polynomial.mapRingHom φ)
      (WittVector.map Polynomial.C A + WittVector.teichmuller p (Polynomial.X : (MvPolynomial ℕ ℤ)[X]))
      = WittVector.map Polynomial.C a + WittVector.teichmuller p (Polynomial.X : S[X]) := by
    rw [map_add, WittVector.map_teichmuller, Polynomial.coe_mapRingHom, Polynomial.map_X, ← hA]
    congr 1
    ext n; simp [WittVector.map_coeff]
  have h0 := Ghost.recurrence_charZero A j hj
  rw [← hy, ← hA]
  have := congrArg φ h0
  rw [map_zero] at this
  rw [← this, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul, map_pow, WittVector.map_coeff, WittVector.map_coeff, Polynomial.coe_mapRingHom,
    Polynomial.coeff_map]

end RationalAbcReading.Preliminary.GridShift
