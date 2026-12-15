/- Reading edition
Shows that the first positive multiple whose x-coordinate denominator is divisible by a
prime divides every such index, and combines prime-square divisibility into a radical
bound.
-/

module
public import P.Consequences.E.EllipticIntegralityAndPrimitiveDivisors

namespace ArithmeticResults

open StatementData

private theorem x_den_zero {A B : ℤ} : xDenominator (0 : ShortCurvePoint A B) = 0 := rfl

private theorem dvd_x_den_mul_index (hSubgroup4 : DenominatorPrimeSubgroup) {A B : ℤ} (hD : shortDiscriminantFactor A B ≠ 0)
    {P : ShortCurvePoint A B} {p r : ℕ} (hp : p.Prime) (hr : p ∣ xDenominator (r • P)) (j : ℕ) :
    p ∣ xDenominator ((j * r) • P) := by
  induction j with
  | zero => simp [x_den_zero]
  | succ j ih =>
    rw [Nat.succ_mul, add_smul]
    exact (hSubgroup4 A B hD p hp _ _ ih hr).2

private theorem dvd_x_den_sub_index (hSubgroup4 : DenominatorPrimeSubgroup) {A B : ℤ} (hD : shortDiscriminantFactor A B ≠ 0)
    {P : ShortCurvePoint A B} {p a b : ℕ} (hp : p.Prime) (hab : b ≤ a) (ha : p ∣ xDenominator (a • P))
    (hb : p ∣ xDenominator (b • P)) : p ∣ xDenominator ((a - b) • P) := by
  have hneg := (hSubgroup4 A B hD p hp _ _ hb hb).1
  have h := (hSubgroup4 A B hD p hp _ _ ha hneg).2
  have he : a • P + -(b • P) = (a - b) • P := by
    conv_lhs => rw [← Nat.sub_add_cancel hab, add_smul]
    exact add_neg_cancel_right _ _
  rwa [he] at h

private theorem min_x_den_index_dvd (hSubgroup4 : DenominatorPrimeSubgroup) {A B : ℤ} (hD : shortDiscriminantFactor A B ≠ 0)
    {P : ShortCurvePoint A B} {p r : ℕ} (hp : p.Prime) (hr0 : 0 < r) (hr : p ∣ xDenominator (r • P))
    (hMinimal29 : ∀ k, 0 < k → k < r → ¬ p ∣ xDenominator (k • P)) :
    ∀ k, 0 < k → p ∣ xDenominator (k • P) → r ∣ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hpk
    rcases lt_trichotomy k r with hlt | heq | hgt
    · exact absurd hpk (hMinimal29 k hk hlt)
    · exact heq ▸ dvd_refl r
    · have hsub := dvd_x_den_sub_index hSubgroup4 hD hp hgt.le hpk hr
      have hr' := ih (k - r) (by omega) (by omega) hsub
      have := Nat.dvd_add hr' (dvd_refl r)
      rwa [Nat.sub_add_cancel hgt.le] at this

private theorem prime_sq_dvd_x_den (hIntegral101 : DenominatorIsSquare) {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (Q : ShortCurvePoint A B) (hpQ : p ∣ xDenominator Q) : p ^ 2 ∣ xDenominator Q := by
  cases Q with
  | zero => exact dvd_zero _
  | some x y h =>
    have heq : y ^ 2 = x ^ 3 + A * x + B := by
      have h1 := h.1
      rw [WeierstrassCurve.Affine.equation_iff] at h1
      simpa [shortWeierstrassCurve] using h1
    obtain ⟨b, hb, -⟩ := hIntegral101 A B x y heq
    change p ∣ x.den at hpQ
    change p ^ 2 ∣ x.den
    rw [hb] at hpQ ⊢
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpQ) 2

private theorem prod_prime_sq_dvd (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (X : ℕ)
    (h : ∀ p ∈ s, p ^ 2 ∣ X) : ∏ p ∈ s, p ^ 2 ∣ X := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hPrimesInS : ∀ p ∈ s, p.Prime := fun p hp' => hs p (Finset.mem_insert_of_mem hp')
    have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ s, p ^ 2) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow 2 2 ?_
      rw [Nat.coprime_primes (hs a (Finset.mem_insert_self a s)) (hPrimesInS q hq)]
      rintro rfl
      exact ha hq
    exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s))
      (ih hPrimesInS fun p hp' => h p (Finset.mem_insert_of_mem hp'))

public theorem denominator_bound_of_sum_and_square : RadicalDivisibilityFromStructure := by
  intro hSubgroup4 hIntegral101 A B hD P _ n hn hDenominatorCondition
  have hRadSqEqProd : abcRadical (xDenominator (n • P)) ^ 2 =
      ∏ p ∈ (xDenominator (n • P)).primeFactors, p ^ 2 := by
    unfold abcRadical
    exact (Finset.prod_pow _ _ _).symm
  rw [hRadSqEqProd]
  refine prod_prime_sq_dvd _ (fun p hp => (Nat.mem_primeFactors.mp hp).1) _ ?_
  intro p hp
  obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
  have hex : ∃ m, 0 < m ∧ p ∣ xDenominator (m • P) := by
    obtain ⟨m, hm0, -, hm⟩ := hDenominatorCondition p hpp hpn
    exact ⟨m, hm0, hm⟩
  classical
  let r := Nat.find hex
  have hr : 0 < r ∧ p ∣ xDenominator (r • P) := Nat.find_spec hex
  have hMinimal29 : ∀ k, 0 < k → k < r → ¬ p ∣ xDenominator (k • P) :=
    fun k hk hKLtMin hpk => Nat.find_min hex hKLtMin ⟨hk, hpk⟩
  have hRDividesIndices := min_x_den_index_dvd hSubgroup4 hD hpp hr.1 hr.2 hMinimal29
  have hrn : r ∣ n := hRDividesIndices n (by omega) hpn
  have hRLtN : r < n := by
    obtain ⟨m, hm0, hmn, hm⟩ := hDenominatorCondition p hpp hpn
    exact lt_of_le_of_lt (Nat.le_of_dvd hm0 (hRDividesIndices m hm0 hm)) hmn
  obtain ⟨t, ht⟩ := hrn
  have hTwoLeT : 2 ≤ t := by
    rcases Nat.lt_or_ge t 2 with h | h
    · interval_cases t <;> simp_all
    · exact h
  set l := t.minFac with hl
  have hLPrime : l.Prime := Nat.minFac_prime (by omega)
  have hlt : l ∣ t := Nat.minFac_dvd t
  have hln : l ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hLPrime, ht ▸ dvd_mul_of_dvd_right hlt r, by omega⟩
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hln)
  apply prime_sq_dvd_x_den hIntegral101 hpp
  obtain ⟨u, hu⟩ := hlt
  have hnl : n / l = u * r := by
    rw [ht, hu, mul_comm l u, ← mul_assoc, Nat.mul_div_cancel _ hLPrime.pos, mul_comm]
  rw [hnl]
  exact dvd_x_den_mul_index hSubgroup4 hD hpp hr.2 u

end ArithmeticResults
