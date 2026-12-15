/- Reading edition
Expresses the conductor of the curve attached to (A,B) as a finite product of prime powers
and identifies the local exponents at primes at least 5 with an alternative formula.
-/

module

public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

private theorem conductor_eq_finprod (A B : ℤ) :
    importedConductor (shortWeierstrassCurve A B) = ∏ᶠ p : Nat.Primes, (p : ℕ) ^ shortLocalConductorExponent p A B :=
  finprod_congr fun p ↦ by simp [shortLocalConductorExponent, p.2]

private theorem prime_two_three_or_ge_five {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  have h2 := hp.two_le
  have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
  omega

theorem conductor_formula_large_primes : ConductorFromLargePrimeExponents := by
  intro hLocalEq10 A B hModel hD
  have hExponentEq : ∀ p : ℕ, p.Prime → 5 ≤ p → shortLocalConductorExponent p A B = largePrimeConductorExponent p A B :=
    fun p hp h5 ↦ hLocalEq10 p hp h5 A B (hModel p hp) hD
  have hD' : (discriminantForm A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  set T : Finset ℕ := {p ∈ (discriminantForm A B).natAbs.primeFactors | 5 ≤ p} with hT
  have hprime : ∀ p ∈ insert 2 (insert 3 T), p.Prime := by
    simp only [Finset.mem_insert, hT, Finset.mem_filter, Nat.mem_primeFactors]
    rintro p (rfl | rfl | ⟨⟨hp, -⟩, -⟩)
    exacts [Nat.prime_two, Nat.prime_three, hp]
  have hsupp :
      Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ (p : ℕ) ^ shortLocalConductorExponent p A B) ⊆
      ((insert 2 (insert 3 T)).subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Finset.mem_insert, hT, Finset.mem_filter,
      Nat.mem_primeFactors]
    rcases prime_two_three_or_ge_five p.2 with h | h | h5
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨⟨p.2, ?_, hD'⟩, h5⟩)
    by_contra hdvd
    refine hp ?_
    dsimp only
    simp [hExponentEq p p.2 h5, largePrimeConductorExponent, show ¬ (p : ℕ) < 5 by omega, Int.natCast_dvd, hdvd]
  have hTwoNotMem : (2 : ℕ) ∉ insert 3 T := by simp [hT]
  have hThreeNotMem : (3 : ℕ) ∉ T := by simp [hT]
  rw [conductor_eq_finprod]
  change ∏ᶠ p : {p : ℕ // p.Prime}, (p : ℕ) ^ shortLocalConductorExponent p A B = _
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (fun n : ℕ ↦ n ^ shortLocalConductorExponent n A B),
    Finset.filter_true_of_mem hprime,
    Finset.prod_insert hTwoNotMem, Finset.prod_insert hThreeNotMem, conductorWithLocalExponents, conductorAwayFromTwoThree,
    ← hT, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  simp only [hT, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hp, hdvd, -⟩, h5⟩ := hp
  split_ifs with hA <;>
    simp [hExponentEq p hp h5, largePrimeConductorExponent, show ¬ p < 5 by omega, Int.natCast_dvd, hdvd, hA]

end ArithmeticResults.ConductorCount2
