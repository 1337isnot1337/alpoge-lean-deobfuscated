/- Reading edition
Uses distinct pole orders modulo k to recover polynomial coefficients from Laurent
expansions and establish independence for families including powers of a pole of order k +
1.
-/

import P.GeometricBounds.L.LaurentPoleOrderToolkit

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {R : Type} [CommRing R] {k : ℕ}

structure IsDistinctPoleFamily (n : Fin k → ℕ) (b : Fin k → R⸨X⸩) : Prop where
  monic : ∀ a, IsMonicPole (n a) (b a)
  inj : ∀ a a', n a ≡ n a' [MOD k] → a = a'

variable {φ f : R⸨X⸩} {n : Fin k → ℕ} {b : Fin k → R⸨X⸩} {q : Fin k → R[X]} {m : ℤ}

private theorem exists_truncated_polynomial_expansion (φ : R⸨X⸩) (b : Fin k → R⸨X⸩) (q : Fin k → R[X]) (e : ℕ) :
    ∃ N, e < N ∧ ∑ a, aeval φ (q a) * b a =
      ∑ p ∈ Finset.univ ×ˢ Finset.range N, (q p.1).coeff p.2 • (φ ^ p.2 * b p.1) := by
  refine ⟨(Finset.univ.sup fun a => (q a).natDegree) + e + 1, by omega, ?_⟩
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  have := Finset.le_sup (f := fun a => (q a).natDegree) ha
  rw [aeval_eq_sum_range2 φ (n := (Finset.univ.sup fun a => (q a).natDegree) + e + 1) (by omega), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => smul_mul_assoc2 _ _ _

private theorem IsDistinctPoleFamily.index_injective (hb : IsDistinctPoleFamily n b) :
    Function.Injective fun p : Fin k × ℕ => p.2 * k + n p.1 := by
  rintro ⟨a, e⟩ ⟨a', e'⟩ h
  simp only at h
  obtain rfl : a = a' := hb.inj a a' (by
    have := congrArg (· % k) h
    simpa only [Nat.ModEq, Nat.mul_add_mod_of_lt, Nat.mul_add_mod'] using this)
  rw [Nat.eq_of_mul_eq_mul_right a.pos (Nat.add_right_cancel h)]

theorem IsDistinctPoleFamily.coeff_eq_zero_of_lt_poleOrder (hb : IsDistinctPoleFamily n b) (hφ : IsMonicPole k φ) (h : PoleOrderLe m (∑ a, aeval φ (q a) * b a))
    {a : Fin k} {e : ℕ} (hm : m < (e * k + n a : ℕ)) : (q a).coeff e = 0 := by
  obtain ⟨N, hN, h'⟩ := exists_truncated_polynomial_expansion φ b q e
  rw [h'] at h
  exact coeff_zero_of_sum_poleOrderLe hb.index_injective.injOn (fun p _ => (hφ.pow p.2).mul (hb.monic p.1)) h (a, e)
    (by simpa using hN) hm

theorem IsDistinctPoleFamily.coeff_neg_eq_coeff_of_poleOrderLe (hb : IsDistinctPoleFamily n b) (hφ : IsMonicPole k φ) {a : Fin k} {e : ℕ}
    (h : PoleOrderLe (e * k + n a : ℕ) (∑ a, aeval φ (q a) * b a)) :
    (∑ a, aeval φ (q a) * b a).coeff (-(e * k + n a : ℕ)) = (q a).coeff e := by
  obtain ⟨N, hN, h'⟩ := exists_truncated_polynomial_expansion φ b q e
  rw [h']
  exact coeff_sum_smul_of_max_weight hb.index_injective.injOn (fun p _ => (hφ.pow p.2).mul (hb.monic p.1)) (i := (a, e))
    (by simpa using hN) fun p _ hp => hb.coeff_eq_zero_of_lt_poleOrder hφ h (Int.ofNat_lt.2 hp)

theorem IsDistinctPoleFamily.projector_eq_zero_of_radius_lt (hb : IsDistinctPoleFamily n b) (hφ : IsMonicPole k φ) (h : ∑ a, aeval φ (q a) * b a = 0) : q = 0 := by
  ext a e
  exact hb.coeff_eq_zero_of_lt_poleOrder (m := -1) hφ (h ▸ PoleOrderLe.zero22) (by omega)

private theorem eq_of_mul_succ_modEq {a a' : Fin k} (h : a * (k + 1) ≡ a' * (k + 1) [MOD k]) : a = a' :=
  Fin.ext (by simpa only [Nat.ModEq, Nat.mul_succ, Nat.mul_add_mod', Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt a'.2]
    using h)

theorem distinct_poles_of_powers (hf : IsMonicPole (k + 1) f) : IsDistinctPoleFamily (fun j : Fin k => j * (k + 1)) fun j => f ^ (j : ℕ) :=
  ⟨fun j => hf.pow j, fun _ _ => eq_of_mul_succ_modEq⟩

theorem distinct_poles_of_consecutive_orders {l : ℕ} (hb : ∀ a : Fin k, IsMonicPole (l + a) (b a)) : IsDistinctPoleFamily (fun a : Fin k => l + a) b :=
  ⟨hb, fun a a' h => Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' l h) a.2 a'.2)⟩

def monomialWeight3 (p : BelowDiagonalPairs k) : ℕ := p.1.1 * k + p.1.2 * (k + 1)

theorem lossWeight_injective : Function.Injective (monomialWeight3 : BelowDiagonalPairs k → ℕ) := by
  rintro ⟨⟨i, j⟩, _⟩ ⟨⟨i', j'⟩, _⟩ h
  simp only [monomialWeight3] at h
  obtain rfl : j = j' := eq_of_mul_succ_modEq (by
    have := congrArg (· % k) h
    simpa only [Nat.ModEq, Nat.mul_add_mod'] using this)
  obtain rfl : i = i' := Fin.ext (Nat.eq_of_mul_eq_mul_right j.pos (Nat.add_right_cancel h))
  rfl

theorem isMonicPole_monomial (hφ : IsMonicPole k φ) (hf : IsMonicPole (k + 1) f) (p : BelowDiagonalPairs k) :
    IsMonicPole (monomialWeight3 p) (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ)) :=
  (hφ.pow _).mul (hf.pow _)

end ArithmeticCore.MilnorWood2.LaurentBasics
