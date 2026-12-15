/- Reading edition
Uses an intermediate smooth divisor to bound large squarefree power divisibility counts by
large prime square counts and a sum over smaller squarefree divisors.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

namespace LargePowerDivisorCountBound

private theorem square_dvd_pow_of_dvd {e d k : ℕ} (hk : 2 ≤ k) (he : e ∣ d) : (e : ℤ) ^ 2 ∣ (d : ℤ) ^ k :=
  (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr he) 2).trans (pow_dvd_pow _ hk)

private theorem large_prime_or_intermediate_square (hD : IntermediateSmoothDivisor) (f : ℤ[X]) {k Y X m d : ℕ} (hk : 2 ≤ k) (hY : 1 ≤ Y)
    (hmLeX2 : m ≤ X) (hf : f.eval ((m : ℕ) : ℤ) ≠ 0) (hYLtD : Y < d) (hd : Squarefree d)
    (hdvd : (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)) :
    hasLargePrimeSquareDivisor f m ∨ ∃ e ∈ Finset.Ioc Y (Y * Nat.sqrt X), Squarefree e ∧ (e : ℤ) ^ 2 ∣ f.eval ((m : ℕ) : ℤ) := by
  by_cases hLargePrimeFactor : ∃ p ∈ d.primeFactors, Nat.sqrt X < p
  · obtain ⟨p, hp, hpX⟩ := hLargePrimeFactor
    refine Or.inl ⟨hf, p, Nat.prime_of_mem_primeFactors hp, ?_, ?_⟩
    · exact lt_of_le_of_lt hmLeX2 (Nat.sqrt_lt'.mp hpX)
    · exact (square_dvd_pow_of_dvd hk (Nat.dvd_of_mem_primeFactors hp)).trans hdvd
  · push Not at hLargePrimeFactor
    obtain ⟨e, hed, heBound, heSpec⟩ := hD d Y (Nat.sqrt X) hY hYLtD hLargePrimeFactor
    exact Or.inr ⟨e, Finset.mem_Ioc.mpr ⟨heBound, heSpec⟩, hd.squarefree_of_dvd hed, (square_dvd_pow_of_dvd hk hed).trans hdvd⟩

end LargePowerDivisorCountBound

open LargePowerDivisorCountBound in
theorem large_power_divisor_count_bound (hD : IntermediateSmoothDivisor) : LargePowerDivisorCountBound := by
  classical
  intro f k Y X hk hY
  set T := (Finset.Ioc Y (Y * Nat.sqrt X)).filter Squarefree with hT
  have hsub : {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
        ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)} ⊆
      {m ∈ Finset.Icc 1 X | hasLargePrimeSquareDivisor f m} ∪
        T.biUnion fun e => {m ∈ Finset.Icc 1 X | ((e ^ 2 : ℕ) : ℤ) ∣ f.eval ((m : ℕ) : ℤ)} := by
    intro m hm
    obtain ⟨hmRange, hf, d, hYLtD, hd, hdvd⟩ := Finset.mem_filter.mp hm
    rcases large_prime_or_intermediate_square hD f hk hY (Finset.mem_Icc.mp hmRange).2 hf hYLtD hd hdvd with hb | ⟨e, he, hsq, hSquareDvd⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmRange, hb⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hsq⟩, ?_⟩)
      exact Finset.mem_filter.mpr ⟨hmRange, by push_cast; exact hSquareDvd⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine add_le_add le_rfl ((Finset.card_biUnion_le).trans ?_)
  rfl

end ArithmeticCore.PolynomialValues2
