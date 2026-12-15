/- Reading edition
Proves that for a prime j ≥ 8 and n < j, the cyclotomic value Φ_{nj}(N) has a prime
divisor not dividing nj, via size estimates and control of non-primitive prime factors.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section


open Polynomial in
private lemma linear_lt_pow (N j : ℕ) (hN : 2 ≤ N) (hj : 5 ≤ j) : j * (N + 1) + 1 < N ^ j := by
  induction j, hj using Nat.le_induction with
  | base =>
    have h4 : 2 ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
    have h5 : N ^ 5 = N ^ 4 * N := pow_succ N 4
    rw [h5]
    norm_num at h4
    nlinarith
  | succ i hi ih =>
    rw [pow_succ]
    have h1 : N ^ i * 2 ≤ N ^ i * N := Nat.mul_le_mul_left _ hN
    have h2 : N + 1 ≤ i * (N + 1) := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith

open Polynomial in
private lemma cyclotomic_eval_lower_bound (N : ℝ) (n j : ℕ) (hN : 1 < N) (hj : j.Prime) (hjn : ¬ j ∣ n) :
    (N ^ j - 1) ^ n.totient ≤ eval N (cyclotomic (n * j) ℝ) * (N + 1) ^ n.totient := by
  have e := congrArg (eval N) (cyclotomic_expand_eq_cyclotomic_mul hj hjn ℝ)
  rw [expand_eval, eval_mul] at e
  have hOneLtNPowJ : 1 < N ^ j := one_lt_pow₀ hN hj.ne_zero
  have h1 := sub_one_pow_totient_le_cyclotomic_eval hOneLtNPowJ n
  have h2 := cyclotomic_eval_le_add_one_pow_totient hN n
  have h3 := cyclotomic_pos' (n * j) hN
  rw [e] at h1
  calc (N ^ j - 1) ^ n.totient ≤ eval N (cyclotomic (n * j) ℝ) * eval N (cyclotomic n ℝ) := h1
    _ ≤ eval N (cyclotomic (n * j) ℝ) * (N + 1) ^ n.totient :=
        mul_le_mul_of_nonneg_left h2 h3.le

open Polynomial in
private lemma prime_dvd_cyclotomic_largest (N k Q : ℕ) (hN : 0 < N) (hk : k ≠ 0) (hQ : Q.Prime) (hQDvdK : Q ∣ k)
    (hdvd : (Q : ℤ) ∣ eval (N : ℤ) (cyclotomic k ℤ)) :
    (∀ R : ℕ, R.Prime → R ∣ k → R ≤ Q) ∧ Q ∣ N ^ (k / Q) - 1 := by
  have := Fact.mk hQ
  obtain ⟨e, m, hKEqQPowMulM, hQNotDvdM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk Q hQ.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hQNotDvdM
    exact hk hQNotDvdM
  have : NeZero (m : ZMod Q) := ⟨by rwa [Ne, ZMod.natCast_eq_zero_iff]⟩
  have hNCyclotomicRoot : (cyclotomic (Q ^ e * m) (ZMod Q)).IsRoot (N : ZMod Q) := by
    rw [← hQNotDvdM, ← map_cyclotomic k (Int.castRingHom (ZMod Q)), IsRoot.def]
    have : (N : ZMod Q) = ((N : ℤ) : ZMod Q) := by push_cast; rfl
    rw [this, eval_intCast_map]
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hdvd
  have hprim : IsPrimitiveRoot (N : ZMod Q) m :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).mp hNCyclotomicRoot
  have hNonzero : (N : ZMod Q) ≠ 0 := hprim.ne_zero hm0
  have hMDvdQSubOne : m ∣ Q - 1 := hprim.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one hNonzero
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hQNotDvdM
    exact hKEqQPowMulM (hQNotDvdM ▸ hQDvdK)
  have hKDivQEq : k / Q = Q ^ (e - 1) * m := by
    have : k = Q * (Q ^ (e - 1) * m) := by
      rw [hQNotDvdM, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he)]
    rw [this, Nat.mul_div_cancel_left _ hQ.pos]
  refine ⟨fun R hR hRDvd => ?_, ?_⟩
  · by_cases hREqQ : R = Q
    · exact hREqQ.le
    · rw [hQNotDvdM] at hRDvd
      rcases (Nat.Prime.dvd_mul hR).mp hRDvd with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hR hQ).mp (hR.dvd_of_dvd_pow h)) hREqQ
      · have h1 := Nat.le_of_dvd hm0.bot_lt h |>.trans
          (Nat.le_of_dvd (Nat.sub_pos_of_lt hQ.one_lt) hMDvdQSubOne)
        omega
  · have hPowEqOne2 : (N : ZMod Q) ^ (k / Q) = 1 := by
      rw [hKDivQEq, pow_mul', hprim.pow_eq_one, one_pow]
    have h1 : 1 ≤ N ^ (k / Q) := Nat.one_le_pow _ _ hN
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1]
    push_cast
    rw [hPowEqOne2, sub_self]

open Polynomial in
private lemma not_sq_dvd_cyclotomic_eval (N k Q : ℕ) (hN : 2 ≤ N) (hQ : Q.Prime) (hQOdd : Odd Q) (hQDvdK : Q ∣ k)
    (hk : k ≠ 0) (hsub : Q ∣ N ^ (k / Q) - 1) (phiNat : ℕ)
    (hΦ : (phiNat : ℤ) = eval (N : ℤ) (cyclotomic k ℤ)) : ¬ Q ^ 2 ∣ phiNat := by
  have := Fact.mk hQ
  set d := k / Q with hd
  have hdk : d * Q = k := Nat.div_mul_cancel hQDvdK
  have hDPos : 0 < d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hQDvdK) hQ.pos
  have hmem : d ∈ k.properDivisors := by
    rw [Nat.mem_properDivisors]
    exact ⟨Dvd.intro Q hdk, Nat.div_lt_self (Nat.pos_of_ne_zero hk) hQ.one_lt⟩
  have hEvalCyclotomicDvd := eval_dvd (x := (N : ℤ)) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at hEvalCyclotomicDvd
  set x := N ^ d with hx
  have hx1 : 1 < x := Nat.one_lt_pow hDPos.ne' (by omega)
  have hSubOneMulPhiDvd : (x - 1) * phiNat ∣ x ^ Q - 1 := by
    have hk' : (N : ℤ) ^ k = ((x : ℕ) : ℤ) ^ Q := by rw [hx, ← hdk]; push_cast; rw [pow_mul]
    have hxQ : 1 ≤ x ^ Q := Nat.one_le_pow _ _ (by omega)
    rw [← Int.natCast_dvd_natCast]
    rw [Nat.cast_mul, Nat.cast_sub hx1.le, Nat.cast_sub hxQ, hΦ]
    push_cast
    rw [hk'] at hEvalCyclotomicDvd
    have : ((N : ℤ) ^ d) = (x : ℤ) := by rw [hx]; push_cast; rfl
    rw [this] at hEvalCyclotomicDvd
    exact hEvalCyclotomicDvd
  have hnx : ¬ Q ∣ x := by
    intro h
    have := Nat.dvd_sub h hsub
    rw [show x - (x - 1) = 1 by omega] at this
    exact hQ.one_lt.ne' (Nat.dvd_one.mp this)
  have hPadicValPowSubOne := padicValNat.pow_sub_pow (p := Q) (x := x) (y := 1) hQOdd hx1 hsub hnx hQ.ne_zero
  rw [one_pow, padicValNat_self] at hPadicValPowSubOne
  intro hsq
  have hPadicPowDvdSubOne := pow_padicValNat_dvd (p := Q) (n := x - 1)
  have h3 : Q ^ (padicValNat Q (x - 1) + 2) ∣ x ^ Q - 1 := by
    rw [pow_add]
    exact (mul_dvd_mul hPadicPowDvdSubOne hsq).trans hSubOneMulPhiDvd
  have hNonzero : x ^ Q - 1 ≠ 0 := by
    have : x ≤ x ^ Q := Nat.le_self_pow hQ.ne_zero x
    omega
  rw [padicValNat_dvd_iff_le hNonzero, hPadicValPowSubOne] at h3
  omega

theorem exists_primitive_prime_divisor_cyclotomic {N n j : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (hj : j.Prime)
    (hjLarge : 8 ≤ j) (hjn : n < j) :
    ∃ Q : ℕ, Q.Prime ∧ (Q : ℤ) ∣ (Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) ∧ ¬ Q ∣ n * j := by
  classical
  have hk : n * j ≠ 0 := Nat.mul_ne_zero hn.ne' hj.ne_zero
  have hJNotDvdN : ¬ j ∣ n := Nat.not_dvd_of_pos_of_lt hn hjn
  set Φ : ℤ := (Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) with hPhiDef
  have hCyclotomicEvalEqPhi : (Polynomial.cyclotomic (n * j) ℝ).eval (N : ℝ) = (Φ : ℝ) := by
    rw [← Polynomial.map_cyclotomic (n * j) (Int.castRingHom ℝ)]
    have : (N : ℝ) = ((N : ℤ) : ℝ) := by push_cast; rfl
    rw [this, Polynomial.eval_intCast_map]
    rfl
  have hOneLtNReal : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hCyclotomicEvalBound := cyclotomic_eval_lower_bound (N : ℝ) n j hOneLtNReal hj hJNotDvdN
  rw [hCyclotomicEvalEqPhi] at hCyclotomicEvalBound
  have hb := linear_lt_pow N j hN (by omega)
  have hJMulNAddOneLtPowSubOne : (j : ℝ) * ((N : ℝ) + 1) < (N : ℝ) ^ j - 1 := by
    have : ((j * (N + 1) + 1 : ℕ) : ℝ) < ((N ^ j : ℕ) : ℝ) := by exact_mod_cast hb
    push_cast at this
    linarith
  have ht : 0 < n.totient := Nat.totient_pos.mpr hn
  obtain ⟨s, hs⟩ : ∃ s, n.totient = s + 1 := ⟨n.totient - 1, by omega⟩
  have hc : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hca : (N : ℝ) + 1 ≤ (N : ℝ) ^ j - 1 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj.one_lt.le
    nlinarith
  have hJMulTotientPowLt : (j : ℝ) * ((N : ℝ) + 1) ^ n.totient < ((N : ℝ) ^ j - 1) ^ n.totient := by
    rw [hs, pow_succ, pow_succ]
    have h1 : ((N : ℝ) + 1) ^ s ≤ ((N : ℝ) ^ j - 1) ^ s := pow_le_pow_left₀ hc.le hca s
    have h2 : (0 : ℝ) < ((N : ℝ) + 1) ^ s := pow_pos hc s
    calc (j : ℝ) * (((N : ℝ) + 1) ^ s * ((N : ℝ) + 1))
        = ((N : ℝ) + 1) ^ s * ((j : ℝ) * ((N : ℝ) + 1)) := by ring
      _ < ((N : ℝ) + 1) ^ s * ((N : ℝ) ^ j - 1) := mul_lt_mul_of_pos_left hJMulNAddOneLtPowSubOne h2
      _ ≤ ((N : ℝ) ^ j - 1) ^ s * ((N : ℝ) ^ j - 1) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
  have hjLtPhiReal : (j : ℝ) < Φ := by
    have h3 : (j : ℝ) * ((N : ℝ) + 1) ^ n.totient < (Φ : ℝ) * ((N : ℝ) + 1) ^ n.totient :=
      lt_of_lt_of_le hJMulTotientPowLt hCyclotomicEvalBound
    exact lt_of_mul_lt_mul_right h3 (pow_pos hc _).le
  have hJLtPhi : (j : ℤ) < Φ := by exact_mod_cast hjLtPhiReal
  have hPhiNonneg3 : 0 ≤ Φ := by have : (0 : ℤ) ≤ j := Nat.cast_nonneg j; linarith
  set phiNat : ℕ := Φ.toNat with hPhiNatDef
  have hPhiNatCastEq : (phiNat : ℤ) = Φ := Int.toNat_of_nonneg hPhiNonneg3
  have hjLtPhiNat : j < phiNat := by have := hJLtPhi; rw [← hPhiNatCastEq] at this; exact_mod_cast this
  by_contra hcon
  push Not at hcon
  have hPrimeDvdPhiNatEqJ : ∀ Q : ℕ, Q.Prime → Q ∣ phiNat → Q = j := by
    intro Q hQ hQDvdPhiNat
    have hQDvdPhi : (Q : ℤ) ∣ Φ := by rw [← hPhiNatCastEq]; exact_mod_cast hQDvdPhiNat
    have hQDvdK := hcon Q hQ hQDvdPhi
    have hmax := (prime_dvd_cyclotomic_largest N (n * j) Q (by omega) hk hQ hQDvdK hQDvdPhi).1 j hj (dvd_mul_left j n)
    rcases (Nat.Prime.dvd_mul hQ).mp hQDvdK with h | h
    · have := Nat.le_of_dvd hn h
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hQ hj).mp h
  have hPhiNatNeOne : phiNat ≠ 1 := by omega
  have hJDvdPhiNat : j ∣ phiNat := by
    have := hPrimeDvdPhiNatEqJ _ (Nat.minFac_prime hPhiNatNeOne) (Nat.minFac_dvd phiNat)
    rw [← this]
    exact Nat.minFac_dvd phiNat
  have hjDvdPhi : (j : ℤ) ∣ Φ := by rw [← hPhiNatCastEq]; exact_mod_cast hJDvdPhiNat
  have hsub := (prime_dvd_cyclotomic_largest N (n * j) j (by omega) hk hj (dvd_mul_left j n) hjDvdPhi).2
  have hodd : Odd j := hj.odd_of_ne_two (by omega)
  have hPhiNatDivisibility := not_sq_dvd_cyclotomic_eval N (n * j) j hN hj hodd (dvd_mul_left j n) hk hsub phiNat hPhiNatCastEq
  have hPowEqOne2 := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : phiNat ≠ 0)
    (fun {d} hd h => hPrimeDvdPhiNatEqJ d hd h)
  set L := phiNat.primeFactorsList.length
  by_cases hL : 2 ≤ L
  · exact hPhiNatDivisibility (hPowEqOne2 ▸ pow_dvd_pow j hL)
  · have : phiNat ≤ j ^ 1 := by
      rw [hPowEqOne2]
      exact Nat.pow_le_pow_right hj.pos (by omega)
    rw [pow_one] at this
    omega

end

end RayNormReciprocity

end Deduction2
