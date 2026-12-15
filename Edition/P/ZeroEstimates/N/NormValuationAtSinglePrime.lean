/- Reading edition
Shows that an element lying exactly once in a prime ideal and avoiding every other prime
above p has norm of p-adic valuation equal to the residue degree.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.NormValuation

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem padicValInt_norm_eq_residue_degree [IsDedekindDomain O] (ω : Module.Basis D ℤ O) (P : Nat.Primes)
    (𝔓 : Ideal O) [𝔓.IsPrime] (f : ℕ) (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f) (a : O) (hOneLeA3 : a ∈ 𝔓)
    (hNotMemSq2 : a ∉ 𝔓 ^ 2) (ha : ∀ ideal2 : Ideal O, ideal2.IsPrime → ((P : ℕ) : O) ∈ ideal2 → ideal2 ≠ 𝔓 → a ∉ ideal2) :
    padicValInt P (Algebra.norm ℤ a) = f := by
  classical
  haveI : Module.Free ℤ O := Module.Free.of_basis ω
  haveI : Module.Finite ℤ O := Module.Finite.of_basis ω
  haveI : Infinite O := Module.Free.infinite ℤ O
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hNotMemSq2 (Ideal.zero_mem _)
  have hAbsNormEq : Ideal.absNorm 𝔓 = (P : ℕ) ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact hcard
  have hCastPMemIdeal : ((P : ℕ) : O) ∈ 𝔓 := by
    have h := Ideal.absNorm_mem 𝔓
    rw [hAbsNormEq, Nat.cast_pow] at h
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance f h
  have hle : Ideal.span {a} ≤ 𝔓 := (Ideal.span_singleton_le_iff_mem _).2 hOneLeA3
  obtain ⟨J, hIdealFactor⟩ := Ideal.dvd_iff_le.2 hle
  have haJ : a ∈ 𝔓 * J := by
    rw [← hIdealFactor]
    exact Ideal.mem_span_singleton_self a
  have hJNeBot : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.mem_bot] at haJ
    exact ha0 haJ
  have hcop : J ⊔ Ideal.span {((P : ℕ) : O)} = ⊤ := by
    by_contra hNonzero
    obtain ⟨Q, hQ, hSupLeQ⟩ := Ideal.exists_le_maximal _ hNonzero
    have hJLeQ : J ≤ Q := le_trans le_sup_left hSupLeQ
    have hPQ : ((P : ℕ) : O) ∈ Q :=
      hSupLeQ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    by_cases hPrimeIdealEq : Q = 𝔓
    · apply hNotMemSq2
      have h1 : 𝔓 * J ≤ 𝔓 * 𝔓 := Ideal.mul_mono_right (hPrimeIdealEq ▸ hJLeQ)
      rw [pow_two]
      exact h1 haJ
    · have haMem5 : a ∈ J := by
        rw [mul_comm] at haJ
        exact Ideal.mul_le_left haJ
      exact ha Q hQ.isPrime hPQ hPrimeIdealEq (hJLeQ haMem5)
  have hPNotDvdNormJ : ¬ (P : ℕ) ∣ Ideal.absNorm J := by
    intro hdvd
    have hfin : Finite (O ⧸ J) :=
      (Ideal.absNorm_ne_zero_iff J).1 (fun h => hJNeBot (Ideal.absNorm_eq_zero_iff.1 h))
    letI : Fintype (O ⧸ J) := Fintype.ofFinite _
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hdvd
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card (P : ℕ) hdvd
    have hpx : (P : ℕ) • x = 0 := by
      rw [← hx]
      exact addOrderOf_nsmul_eq_zero x
    obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul] at hpx
    have h1 : (1 : O) ∈ J ⊔ Ideal.span {((P : ℕ) : O)} := by
      rw [hcop]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    have hx0 : x0 ∈ J := by
      have e : x0 = y * x0 + c * (((P : ℕ) : O) * x0) := by
        calc x0 = (y + c * ((P : ℕ) : O)) * x0 := by rw [hyz, one_mul]
          _ = y * x0 + c * (((P : ℕ) : O) * x0) := by ring
      rw [e]
      exact J.add_mem (J.mul_mem_right _ hy) (J.mul_mem_left _ hpx)
    rw [(Ideal.Quotient.eq_zero_iff_mem).2 hx0, addOrderOf_zero] at hx
    exact P.2.one_lt.ne hx
  have hN : (Algebra.norm ℤ a).natAbs = (P : ℕ) ^ f * Ideal.absNorm J := by
    rw [← Ideal.absNorm_span_singleton, hIdealFactor, map_mul, hAbsNormEq]
  have hNormJNeZero : Ideal.absNorm J ≠ 0 := fun h => hJNeBot (Ideal.absNorm_eq_zero_iff.1 h)
  unfold padicValInt
  rw [hN, padicValNat.mul (pow_ne_zero _ P.2.ne_zero) hNormJNeZero, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hPNotDvdNormJ, add_zero]

end ZeroEstimates.Field.NormValuation
