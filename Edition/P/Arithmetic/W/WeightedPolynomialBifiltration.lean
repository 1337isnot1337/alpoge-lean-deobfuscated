/- Reading edition
Extends a multiplicative bifiltration to polynomials by assigning a weight to the variable
and derives membership bounds for coefficients, derivatives, and monic polynomials.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open Polynomial

structure RingBifiltration (T : Type*) [CommRing T] where
  F : ℤ → ℕ → AddSubgroup T
  mono : ∀ {a a' : ℤ} {b b' : ℕ}, a ≤ a' → b ≤ b' → F a b ≤ F a' b'
  eq_zero_of_neg : ∀ {a : ℤ} {b : ℕ} {t : T}, a < 0 → t ∈ F a b → t = 0
  one_mem : (1 : T) ∈ F 0 0
  mul_mem : ∀ {a a' : ℤ} {b b' : ℕ} {s t : T}, s ∈ F a b → t ∈ F a' b' → s * t ∈ F (a + a') (b + b')

namespace RingBifiltration
variable {T : Type*} [CommRing T] (Φ : RingBifiltration T)

theorem mem_of_le3 {a a' : ℤ} {b b' : ℕ} {t : T} (ht : t ∈ Φ.F a b) (ha : a ≤ a') (hb : b ≤ b') : t ∈ Φ.F a' b' :=
  Φ.mono ha hb ht

theorem natCast_mem2 (n : ℕ) : (n : T) ∈ Φ.F 0 0 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact add_mem ih Φ.one_mem

theorem intCast_mem3 (n : ℤ) : (n : T) ∈ Φ.F 0 0 := by
  cases n with
  | ofNat n => simpa using Φ.natCast_mem2 n
  | negSucc n => simpa using neg_mem (Φ.natCast_mem2 (n + 1))

theorem pow_mem_scaled_span {a : ℤ} {b : ℕ} {t : T} (ht : t ∈ Φ.F a b) (n : ℕ) : t ^ n ∈ Φ.F (n * a) (n * b) := by
  induction n with
  | zero => simpa using Φ.one_mem
  | succ n ih =>
    rw [pow_succ]
    have h := Φ.mul_mem ih ht
    convert h using 2 <;> push_cast <;> ring

theorem prod_mem2 {ι : Type*} (s : Finset ι) {a : ι → ℤ} {b : ι → ℕ} {t : ι → T}
    (ht : ∀ i ∈ s, t i ∈ Φ.F (a i) (b i)) : ∏ i ∈ s, t i ∈ Φ.F (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one_mem
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    exact Φ.mul_mem (ht j (Finset.mem_insert_self j s))
      (ih fun i hi => ht i (Finset.mem_insert_of_mem hi))

def Estimates6 (w : ℕ) : RingBifiltration T[X] where
  F a b :=
    { carrier := {f | ∀ i : ℕ, f.coeff i ∈ Φ.F (a - w * i) b}
      add_mem' := fun hf hg i => by simpa using add_mem (hf i) (hg i)
      zero_mem' := fun i => by simp
      neg_mem' := fun hf i => by simpa using neg_mem (hf i) }
  mono := fun ha hb f hf i => Φ.mono (by omega) hb (hf i)
  eq_zero_of_neg := fun {a} {b} {f} ha hf => by
    ext i
    have : (0 : ℤ) ≤ w * i := by positivity
    simpa using Φ.eq_zero_of_neg (by omega) (hf i)
  one_mem := fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using Φ.one_mem
    · simp [coeff_one, hi.ne']
  mul_mem := fun {a} {a'} {b} {b'} {f} {g} hf hg k => by
    rw [coeff_mul]
    refine AddSubgroup.sum_mem _ fun x hx => ?_
    have hx' : x.1 + x.2 = k := by simpa using hx
    refine Φ.mono ?_ le_rfl (Φ.mul_mem (hf x.1) (hg x.2))
    rw [← hx']
    push_cast
    linarith

theorem mem_weightedPolynomial_iff {w : ℕ} {a : ℤ} {b : ℕ} {f : T[X]} :
    f ∈ (Φ.Estimates6 w).F a b ↔ ∀ i : ℕ, f.coeff i ∈ Φ.F (a - w * i) b := Iff.rfl

theorem X_mem_weightedPolynomial (w : ℕ) : (X : T[X]) ∈ (Φ.Estimates6 w).F w 0 := by
  intro i
  rw [coeff_X]
  split_ifs with h
  · subst h
    simpa using Φ.one_mem
  · exact zero_mem _

theorem C_mem_weightedPolynomial (w : ℕ) {a : ℤ} {b : ℕ} {c : T} (hc : c ∈ Φ.F a b) : C c ∈ (Φ.Estimates6 w).F a b := by
  intro i
  rw [coeff_C]
  split_ifs with h
  · subst h
    simpa using hc
  · exact zero_mem _

theorem coeff_mem_of_mem_weightedPolynomial {w : ℕ} {a : ℤ} {b : ℕ} {f : T[X]} (hf : f ∈ (Φ.Estimates6 w).F a b) (i : ℕ) :
    f.coeff i ∈ Φ.F a b := by
  have : (0 : ℤ) ≤ w * i := by positivity
  exact Φ.mono (by omega) le_rfl (hf i)

theorem derivative_mem_weightedPolynomial {w : ℕ} {a : ℤ} {b : ℕ} {f : T[X]} (hf : f ∈ (Φ.Estimates6 w).F a b) :
    derivative f ∈ (Φ.Estimates6 w).F (a - w) b := by
  intro i
  rw [coeff_derivative]
  have h := Φ.mul_mem (hf (i + 1)) (Φ.natCast_mem2 (i + 1))
  convert h using 2
  · push_cast; ring
  · push_cast; ring

theorem mem_of_degree_and_coeff_bounds (w : ℕ) {a : ℤ} {b n : ℕ} {f : T[X]} (hn : f.natDegree ≤ n)
    (hf : ∀ i, f.coeff i ∈ Φ.F a b) : f ∈ (Φ.Estimates6 w).F (a + w * n) b := by
  intro i
  rcases le_or_gt i n with hi | hi
  · refine Φ.mono ?_ le_rfl (hf i)
    have : (w : ℤ) * i ≤ w * n := by gcongr
    omega
  · rw [coeff_eq_zero_of_natDegree_lt (hn.trans_lt hi)]
    exact zero_mem _

theorem monic_mem_of_lower_coeff_bounds (w : ℕ) {f : T[X]} (hm : f.Monic) (hf : ∀ i < f.natDegree, f.coeff i ∈ Φ.F w 0) :
    f ∈ (Φ.Estimates6 w).F (w * f.natDegree) 0 := by
  intro i
  rcases lt_trichotomy i f.natDegree with hi | hi | hi
  · refine Φ.mono ?_ le_rfl (hf i hi)
    have : (w : ℤ) * (i + 1) ≤ w * f.natDegree := by
      gcongr
      exact_mod_cast hi
    linarith
  · subst hi
    rw [hm.coeff_natDegree]
    simpa using Φ.one_mem
  · rw [coeff_eq_zero_of_natDegree_lt hi]
    exact zero_mem _

end RingBifiltration
end ArithmeticCore.FrobeniusProjectiveFiltration
