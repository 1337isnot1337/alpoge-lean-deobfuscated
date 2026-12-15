/- Reading edition
Computes the number field von Mangoldt function at a power pᵏ of a prime not dividing N as
φ(N) log p when the order of p divides k, and zero otherwise.
-/

import Mathlib
import P.SpecialSubvarieties.D.DedekindZetaAuxiliaryFunctions
import P.SpecialSubvarieties.P.PrimeIdealNormDivisibilityFacts
import P.SpecialSubvarieties.C.CyclotomicPrimeNormOrder
import P.SpecialSubvarieties.C.CyclotomicPrimeSplittingCount

namespace Deduction2

namespace PairBounds2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem mangoldt_prime_pow_eq_ite {p k : ℕ} (hp : p.Prime) (hNotDvd : ¬ p ∣ N)
    (hk : 1 ≤ k) :
    ChebyshevBounds.numberFieldMangoldt K (p ^ k) =
      if orderOf (p : ZMod N) ∣ k then (N.totient : ℝ) * Real.log p else 0 := by
  classical
  have hcard := primesAbove_card_mul_orderOf_eq_totient (K := K) hp hNotDvd
  set f := orderOf (p : ZMod N) with hf
  have hTotientPos : 0 < N.totient := Nat.totient_pos.mpr (NeZero.pos N)
  have hFPos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, mul_zero] at hcard; omega
    · exact h
  have hS : Set.Finite {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal} := by
    apply Set.finite_of_ncard_ne_zero
    intro h0
    rw [h0, zero_mul] at hcard
    omega
  have hinner : ∀ v : HeightOneSpectrum (𝓞 K),
      (∑ j ∈ Finset.Icc 1 (p ^ k), if Ideal.absNorm v.asIdeal ^ j = p ^ k then
        Real.log (Ideal.absNorm v.asIdeal) else 0) =
        if (p : 𝓞 K) ∈ v.asIdeal then (if f ∣ k then (f : ℝ) * Real.log p else 0) else 0 := by
    intro v
    by_cases hWitness : (p : 𝓞 K) ∈ v.asIdeal
    · rw [if_pos hWitness]
      have hN : Ideal.absNorm v.asIdeal = p ^ f := absNorm_eq_pow_orderOf v hp hNotDvd hWitness
      rw [hN]
      have key : ∀ j, (p ^ f) ^ j = p ^ k ↔ f * j = k := fun j => by
        rw [← pow_mul]; exact (Nat.pow_right_injective hp.two_le).eq_iff
      simp_rw [key]
      split_ifs with hfNeZero
      · obtain ⟨m, rfl⟩ := hfNeZero
        have hm : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h, mul_zero] at hk; omega
          · exact h
        rw [Finset.sum_eq_single m]
        · rw [if_pos rfl]; push_cast; rw [Real.log_pow]
        · intro j _ hj
          rw [if_neg]
          intro h
          exact hj (Nat.eq_of_mul_eq_mul_left hFPos h)
        · intro hm'
          exfalso
          apply hm'
          rw [Finset.mem_Icc]
          refine ⟨hm, ?_⟩
          calc m ≤ p ^ m := (Nat.lt_pow_self hp.one_lt).le
            _ ≤ p ^ (f * m) := Nat.pow_le_pow_right hp.pos (Nat.le_mul_of_pos_left m hFPos)
      · apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]
        intro h
        exact hfNeZero ⟨j, h.symm⟩
    · rw [if_neg hWitness]
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg]
      intro h
      exact hWitness (prime_mem_of_absNorm_pow_eq v hp (Finset.mem_Icc.mp hj).1 h)
  rw [ChebyshevBounds.numberFieldMangoldt, finsum_congr hinner]
  rw [finsum_eq_sum_of_support_subset (s := hS.toFinset)]
  · rw [Finset.sum_congr rfl (g := fun _ => if f ∣ k then (f : ℝ) * Real.log p else 0)
      (fun v hWitness => if_pos (show (p : 𝓞 K) ∈ v.asIdeal from (Set.Finite.mem_toFinset hS).mp hWitness))]
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hS]
    split_ifs with hfNeZero
    · rw [← mul_assoc]
      have hc : (({v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.ncard : ℕ) : ℝ) * (f : ℝ) =
          (N.totient : ℝ) := by exact_mod_cast hcard
      rw [hc]
    · simp
  · intro v hWitness
    rw [Function.mem_support] at hWitness
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hWitness (if_neg h)


end PairBounds2

end Deduction2
