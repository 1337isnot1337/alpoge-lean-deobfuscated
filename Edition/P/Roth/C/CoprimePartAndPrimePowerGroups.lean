/- Reading edition
For m ≠ 0, the part of m built from primes not dividing the distinguished factor divides
m.natAbs and is coprime to that factor. Each prime-power group divides m.natAbs, groups for
distinct exponents are coprime, and each group is coprime to the distinguished factor.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

namespace ArithmeticCore.Roth2

theorem coprimePart_dvd_natAbs (a₀ y m : ℤ) (hm : m ≠ 0) : coprimePartOfValue a₀ y m ∣ m.natAbs := by
  unfold coprimePartOfValue
  exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.2 hm)).symm)

theorem coprimePart_coprime_distinguished (a₀ y m : ℤ) : Nat.Coprime (coprimePartOfValue a₀ y m) (leadingCofactorOfY a₀ y m) := by
  unfold coprimePartOfValue
  refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.pow_left _ ?_
  rw [Finset.mem_filter] at hl
  exact (Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hl.1)).2 hl.2

theorem prime_power_group_properties : primePowerGroupProperties := by
  intro _ r a₀ y m _ hm
  have h0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  have hsub : (coprimePartOfValue a₀ y m).primeFactors ⊆ m.natAbs.primeFactors :=
    Nat.primeFactors_mono (coprimePart_dvd_natAbs a₀ y m hm) h0
  refine ⟨fun e => ?_, fun e e' heNe => ?_, fun e => ?_⟩
  · unfold primePowerGroup
    rw [← Finset.prod_pow]
    refine (Finset.prod_dvd_prod_of_dvd _ (fun l => l ^ m.natAbs.factorization l) fun l hl => ?_).trans ?_
    · rw [Finset.mem_filter] at hl
      rw [← pow_mul, ← hl.2]
      exact pow_dvd_pow l (Nat.mul_div_le (m.natAbs.factorization l) (groupedExponent2 r (m.natAbs.factorization l)))
    · exact (Finset.prod_dvd_prod_of_subset _ _ _ ((Finset.filter_subset _ _).trans hsub)).trans
        (dvd_of_eq (Nat.prod_primeFactors_pow_factorization h0).symm)
  · unfold primePowerGroup
    refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun l' hl' => ?_
    rw [Finset.mem_filter] at hl hl'
    refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hl.1)
      (Nat.prime_of_mem_primeFactors hl'.1)).2 ?_)
    rintro rfl
    exact heNe (hl.2.symm.trans hl'.2)
  · unfold primePowerGroup
    refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.pow_left _ ?_
    rw [Finset.mem_filter] at hl
    exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hl.1) (coprimePart_coprime_distinguished a₀ y m)

end ArithmeticCore.Roth2
