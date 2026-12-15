/- Reading edition
Expresses the number field von Mangoldt function at n as a sum over Dirichlet characters
modulo N of χ(n)Λ(n) plus a correction coming from primes dividing N.
-/

import Mathlib
import P.SpecialSubvarieties.D.DedekindZetaAuxiliaryFunctions
import P.SpecialSubvarieties.P.PrimeIdealNormDivisibilityFacts
import P.SpecialSubvarieties.C.CyclotomicMangoldtPrimePowers
import P.SpecialSubvarieties.C.CharacterOrthogonalityPrimePowers

namespace Deduction2

namespace PairBounds2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem mangoldt_eq_sum_chars_add_bad (n : ℕ) :
    (ChebyshevBounds.numberFieldMangoldt K n : ℂ) =
      ∑ χ : DirichletCharacter ℂ N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) +
        (badPrimeVonMangoldt N K n : ℂ) := by
  classical
  rw [← Finset.sum_mul]
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hn
    have hOneLeK : 1 ≤ k := hk
    have hΛ : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [sum_chars_prime_pow_eq_ite (N := N) hp hOneLeK]
    by_cases hNotDvd : p ∣ N
    · have key : ChebyshevBounds.numberFieldMangoldt K (p ^ k) = badPrimeVonMangoldt N K (p ^ k) := by
        unfold ChebyshevBounds.numberFieldMangoldt badPrimeVonMangoldt
        refine finsum_congr fun v => Finset.sum_congr rfl fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        by_cases h : Ideal.absNorm v.asIdeal ^ j = p ^ k
        · have hNormMem := prime_mem_of_absNorm_pow_eq v hp hj1 h
          have hNMem3 : (N : 𝓞 K) ∈ v.asIdeal := by
            obtain ⟨m, hm⟩ := hNotDvd
            rw [hm, Nat.cast_mul]
            exact Ideal.mul_mem_right _ _ hNormMem
          rw [if_pos h, if_pos ⟨hNMem3, h⟩]
        · rw [if_neg h, if_neg (fun h' => h h'.2)]
      rw [if_neg (fun h => h.1 hNotDvd), zero_mul, zero_add, key]
    · have hZero26 : badPrimeVonMangoldt N K (p ^ k) = 0 := by
        unfold badPrimeVonMangoldt
        refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        rw [if_neg]
        rintro ⟨hNMem3, h⟩
        exact coprime_nat_not_mem v (prime_mem_of_absNorm_pow_eq v hp hj1 h)
          ((Nat.Prime.coprime_iff_not_dvd hp).2 hNotDvd) hNMem3
      rw [hZero26, mangoldt_prime_pow_eq_ite (N := N) (K := K) hp hNotDvd hOneLeK, hΛ]
      by_cases ho : orderOf (p : ZMod N) ∣ k
      · rw [if_pos ho, if_pos ⟨hNotDvd, ho⟩]
        push_cast
        ring
      · rw [if_neg ho, if_neg (fun h => ho h.2)]
        push_cast
        ring
  · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hn
    have hK : ChebyshevBounds.numberFieldMangoldt K n = 0 := by
      unfold ChebyshevBounds.numberFieldMangoldt
      refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [if_neg]
      intro h
      exact hn (h ▸ isPrimePow_absNorm_pow v hj1)
    have hZero26 : badPrimeVonMangoldt N K n = 0 := by
      unfold badPrimeVonMangoldt
      refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [if_neg]
      rintro ⟨-, h⟩
      exact hn (h ▸ isPrimePow_absNorm_pow v hj1)
    rw [hK, hZero26, hΛ]
    simp

end PairBounds2

end Deduction2
