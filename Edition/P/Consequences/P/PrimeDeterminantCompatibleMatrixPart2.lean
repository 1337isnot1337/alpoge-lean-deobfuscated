/- Reading edition
Represents primes l ≡ 1 mod 3 by x² − xy + y² and uses this, or the l ≡ 1 mod 4 case, to
build an integer matrix of determinant l compatible with an elliptic point.
-/

module
public import P.Consequences.E.EllipticReferencePointsAndFrickeCongruencesPart3
public import P.Consequences.E.EllipticReferencePointStabilizersPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma exists_root_eisenstein_mod_prime (l : ℕ) [Fact l.Prime] (h3 : l % 3 = 1) :
    ∃ a : ZMod l, a ^ 2 - a + 1 = 0 := by
  have hThree2 : 3 ∣ Fintype.card (ZMod l)ˣ := by
    rw [ZMod.card_units]
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hThree2
  have hu3 : (u : ZMod l) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have hu1 : (u : ZMod l) ≠ 1 := by
    intro h
    rw [Units.ext (h.trans Units.val_one.symm), orderOf_one] at hu
    norm_num at hu
  refine ⟨-(u : ZMod l), ?_⟩
  have h : ((u : ZMod l) - 1) * ((u : ZMod l) ^ 2 + u + 1) = 0 := by linear_combination hu3
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (sub_eq_zero.1 h) hu1
  · linear_combination h

private lemma eisenstein_form_zmod_two_anisotropic : ∀ a b : ZMod 2, a ^ 2 - a * b + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide

private lemma exists_eisenstein_norm_eq_prime (l : ℕ) (hl : l.Prime) (h3 : l % 3 = 1) :
    ∃ x y : ℤ, x ^ 2 - x * y + y ^ 2 = l := by
  have := Fact.mk hl
  obtain ⟨a, ha⟩ := exists_root_eisenstein_mod_prime l h3
  set m := Nat.sqrt l with hm
  have hlt : l < (m + 1) * (m + 1) := Nat.lt_succ_sqrt l
  have hle : m * m < l := by
    rcases (Nat.sqrt_le l).lt_or_eq with h | h
    · exact h
    · exact absurd (show (m ^ 2).Prime by rw [sq, h]; exact hl) (Nat.Prime.not_prime_pow le_rfl)
  let f : Fin (m + 1) × Fin (m + 1) → ZMod l := fun z =>
    ((z.1 : ℕ) : ZMod l) - a * ((z.2 : ℕ) : ZMod l)
  obtain ⟨z, z', hNonzero, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]; exact hlt)
  have h1 := z.1.isLt
  have h2 := z.2.isLt
  have hFirst := z'.1.isLt
  have h2' := z'.2.isLt
  set x : ℤ := ((z.1 : ℕ) : ℤ) - ((z'.1 : ℕ) : ℤ) with hx
  set y : ℤ := ((z.2 : ℕ) : ℤ) - ((z'.2 : ℕ) : ℤ) with hy
  have hxy : (x : ZMod l) = a * y := by
    simp only [f] at hf
    rw [hx, hy]
    push_cast
    linear_combination hf
  have hdvd : (l : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hxy]
    linear_combination (y : ZMod l) ^ 2 * ha
  have hx0 : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    exact hNonzero (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hxm : x ≤ m := by omega
  have hxLower5 : -(m : ℤ) ≤ x := by omega
  have hMean : y ≤ m := by omega
  have hyLower3 : -(m : ℤ) ≤ y := by omega
  have hmm : (m : ℤ) * m < l := by exact_mod_cast hle
  have hNBound : 0 < x ^ 2 - x * y + y ^ 2 := by
    rcases hx0 with h | h
    · nlinarith [sq_nonneg (2 * y - x), pow_pos (abs_pos.2 h) 2, sq_abs x]
    · nlinarith [sq_nonneg (2 * x - y), pow_pos (abs_pos.2 h) 2, sq_abs y]
  have hNCubeLe : x ^ 2 - x * y + y ^ 2 < 3 * l := by
    nlinarith [mul_nonneg (sub_nonneg.2 hxm) (sub_nonneg.2 hMean),
      mul_nonneg (neg_le_iff_add_nonneg.1 hxLower5) (neg_le_iff_add_nonneg.1 hyLower3),
      mul_nonneg (sub_nonneg.2 hxm) (neg_le_iff_add_nonneg.1 hxLower5),
      mul_nonneg (sub_nonneg.2 hMean) (neg_le_iff_add_nonneg.1 hyLower3)]
  obtain ⟨k, hk⟩ := hdvd
  have hLowerBound : (0 : ℤ) < l := by exact_mod_cast hl.pos
  have hkReal : 0 < k := by nlinarith
  have hKCube : k < 3 := by nlinarith
  interval_cases k
  · exact ⟨x, y, by rw [hk, mul_one]⟩
  · exfalso
    have h2 := congrArg (fun n : ℤ => (n : ZMod 2)) hk
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_ofNat] at h2
    rw [show (2 : ZMod 2) = 0 from rfl, mul_zero] at h2
    obtain ⟨hx2, hy2⟩ := eisenstein_form_zmod_two_anisotropic _ _ h2
    obtain ⟨x', hx'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx2
    obtain ⟨y', hy'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).1 hy2
    rw [hx', hy'] at hk
    have h4 : (2 : ℤ) * l = 2 * (2 * (x' ^ 2 - x' * y' + y' ^ 2)) := by linear_combination (-1 : ℤ) * hk
    have hlAux3 : (2 : ℤ) ∣ l := ⟨_, mul_left_cancel₀ two_ne_zero h4⟩
    have hdl : 2 ∣ l := by exact_mod_cast hlAux3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).1 hdl
    omega

theorem exists_compatible_matrix_prime_det (c l : ℕ) (hl : l.Prime)
    (hClosed4 : (c = 0 ∧ l % 3 = 1) ∨ (c ≠ 0 ∧ l % 4 = 1)) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.det = l ∧ IsMobiusTransform A (ellipticReferencePoint c) (ellipticReferencePoint c) := by
  rcases hClosed4 with ⟨rfl, h3⟩ | ⟨hc, h4⟩
  · obtain ⟨x, y, hxy⟩ := exists_eisenstein_norm_eq_prime l hl h3
    refine ⟨!![x - y, -y; y, x], ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of, ← hxy]
      ring
    · rw [Matrix.det_fin_two_of]
      have := hl.pos
      nlinarith
    · rw [elliptic_reference_zero_eq_rho]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_sub, Int.cast_neg]
      linear_combination (-(y : ℂ)) * UpperHalfPlane.ρ_sq
  · have := Fact.mk hl
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := l) (by omega)
    have hI : ellipticReferencePoint c = UpperHalfPlane.I := by simp [ellipticReferencePoint, hc]
    refine ⟨!![(a : ℤ), -b; b, a], ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of, ← hab]
      push_cast
      ring
    · rw [Matrix.det_fin_two_of]
      have := hl.pos
      nlinarith
    · rw [hI]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_natCast, Int.cast_neg,
        UpperHalfPlane.coe_I]
      linear_combination (-(b : ℂ)) * Complex.I_sq

end ArithmeticResults
