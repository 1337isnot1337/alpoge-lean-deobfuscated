/- Reading edition
Separates primes occurring once from the powerful part of aⁿ − 1 and combines radical
estimates with the natural-number abc hypothesis to bound that part.
-/

module

public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData

private theorem powerful_quotient_and_factorization {m : ℕ} (hm : m ≠ 0) :
    IsKFull 2 (m / simplePrimePart m) ∧ simplePrimePart m * (m / simplePrimePart m) = m := by
  classical
  set Q := ∏ p ∈ m.primeFactors with ¬ m.factorization p = 1, p ^ m.factorization p
  have hQBound2 : simplePrimePart m * Q = m := by
    calc simplePrimePart m * Q
        = (∏ p ∈ m.primeFactors with m.factorization p = 1, p ^ m.factorization p) * Q := by
          congr 1
          exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2, pow_one]
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
          Finset.prod_filter_mul_prod_filter_not _ _ _
      _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm
  have he : 0 < simplePrimePart m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hQBound2 ▸ hm))
  have hDivEq2 : m / simplePrimePart m = Q := Nat.div_eq_of_eq_mul_right he hQBound2.symm
  rw [hDivEq2]
  refine ⟨⟨Finset.prod_pos fun p hp ↦
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hp).1) _, fun l hl hLogQ4 ↦ ?_⟩, hQBound2⟩
  obtain ⟨p, hp, hLogHeight2⟩ := (Nat.prime_iff.1 hl).dvd_finsetProd_iff _ |>.1 hLogQ4
  have hp' := Finset.mem_filter.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hp'.1
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hpp).1 (hl.dvd_of_dvd_pow hLogHeight2)
  have hpos := hpp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp'.1)
  exact (pow_dvd_pow l (by omega)).trans (Finset.dvd_prod_of_mem _ hp)

private theorem radical_sq_mul_powerful_part_le_sq (hGrowthAux3 : NaturalRadicalProperties) (hDistBound : KFullRadicalPowerBound)
    {m : ℕ} (hm : m ≠ 0) : abcRadical m ^ 2 * (m / simplePrimePart m) ≤ m ^ 2 := by
  obtain ⟨hQ, hQBound2⟩ := powerful_quotient_and_factorization hm
  set Q := m / simplePrimePart m
  have he : 0 < simplePrimePart m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hQBound2 ▸ hm))
  have hMemRadical : abcRadical m ≤ simplePrimePart m * abcRadical Q :=
    calc abcRadical m = abcRadical (simplePrimePart m * Q) := by rw [hQBound2]
      _ ≤ abcRadical (simplePrimePart m) * abcRadical Q := hGrowthAux3.1 _ _
      _ ≤ simplePrimePart m * abcRadical Q := Nat.mul_le_mul_right _ (hGrowthAux3.2.2.1 _ he)
  calc abcRadical m ^ 2 * Q ≤ (simplePrimePart m * abcRadical Q) ^ 2 * Q := by gcongr
    _ = simplePrimePart m ^ 2 * (abcRadical Q ^ 2 * Q) := by ring
    _ ≤ simplePrimePart m ^ 2 * (Q * Q) := by gcongr; exact hDistBound 2     Q hQ
    _ = (simplePrimePart m * Q) ^ 2 := by ring
    _ = m ^ 2 := by rw [hQBound2]

theorem powerful_part_bound_of_natural_abc : PowerfulPartBoundOfNaturalAbc := by
  intro hGrowthAux3 hDistBound ε K hε hK habc a n ha hn
  set m := a ^ n - 1
  have hPowBound8 : 2 ≤ a ^ n := ha.trans (Nat.le_self_pow (by omega) a)
  have hm0 : 0 < m := by omega
  obtain ⟨hQ, -⟩ := powerful_quotient_and_factorization hm0.ne'
  set P := m / simplePrimePart m
  have hR : abcRadical (m * a ^ n) ^ 2 * P ≤ a ^ (2 * n + 2) := by
    have hra : abcRadical (m * a ^ n) ≤ abcRadical m * a := (hGrowthAux3.1 _ _).trans <|
      Nat.mul_le_mul_left _ ((hGrowthAux3.2.1 a n (by omega)).le.trans (hGrowthAux3.2.2.1 a (by omega)))
    calc abcRadical (m * a ^ n) ^ 2 * P ≤ (abcRadical m * a) ^ 2 * P := by gcongr
      _ = abcRadical m ^ 2 * P * a ^ 2 := by ring
      _ ≤ m ^ 2 * a ^ 2 := by gcongr; exact radical_sq_mul_powerful_part_le_sq                   hGrowthAux3 hDistBound hm0.ne'
      _ ≤ (a ^ n) ^ 2 * a ^ 2 := by gcongr; omega
      _ = a ^ (2 * n + 2) := by ring
  have hEstimate46 := habc 1 m (a ^ n) one_pos hm0 (Nat.coprime_one_left m) (by omega)
  rw [one_mul] at hEstimate46
  push_cast at hEstimate46
  have hA : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hNonneg : (0 : ℝ) < a := by linarith
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast hQ.1
  have hR' : ((abcRadical (m * a ^ n) : ℕ) : ℝ) ^ 2 * P ≤ (a : ℝ) ^ (2 * n + 2) := by exact_mod_cast hR
  rcases le_or_gt ε 1 with hLeOne | hLeOne
  · have hsq : (a : ℝ) ^ (2 * n) ≤ K ^ 2 * (((abcRadical (m * a ^ n) : ℕ) : ℝ) ^ 2) ^ (1 + ε) := by
      rw [← Real.rpow_pow_comm (Nat.cast_nonneg _), pow_mul', ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hEstimate46 2
    have hExp : ((a : ℝ) ^ (2 * n + 2)) ^ (1 + ε) =
        (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) * (a : ℝ) ^ (2 * n) := by
      rw [← Real.rpow_natCast (a : ℝ) (2 * n + 2), ← Real.rpow_natCast (a : ℝ) (2 * n),
        ← Real.rpow_mul hNonneg.le, ← Real.rpow_add hNonneg, ← Real.rpow_add hNonneg]
      congr 1
      push_cast
      ring
    have key : (P : ℝ) ^ (1 + ε) * (a : ℝ) ^ (2 * n) ≤
        K ^ 2 * (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) * (a : ℝ) ^ (2 * n) :=
      calc (P : ℝ) ^ (1 + ε) * (a : ℝ) ^ (2 * n)
          ≤ (P : ℝ) ^ (1 + ε) * (K ^ 2 * (((abcRadical (m * a ^ n) : ℕ) : ℝ) ^ 2) ^ (1 + ε)) := by
            gcongr
        _ = K ^ 2 * (((abcRadical (m * a ^ n) : ℕ) : ℝ) ^ 2 * P) ^ (1 + ε) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
            ring
        _ ≤ K ^ 2 * ((a : ℝ) ^ (2 * n + 2)) ^ (1 + ε) := by gcongr
        _ = _ := by rw [hExp]; ring
    have hPAux := le_of_mul_le_mul_right key (by positivity)
    have h4 : (a : ℝ) ^ (2 * (1 + ε)) ≤ (a : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    calc (P : ℝ) ≤ (P : ℝ) ^ (1 + ε) := Real.self_le_rpow_of_one_le hP (by linarith)
      _ ≤ K ^ 2 * (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) := hPAux
      _ ≤ K ^ 2 * (a : ℝ) ^ 4 * (a : ℝ) ^ (2 * ε * n) := by gcongr
      _ = (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n) := by ring
  · have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (P : ℝ) ≤ (a : ℝ) ^ n := by exact_mod_cast (Nat.div_le_self _ _).trans (by omega)
      _ = (a : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (a : ℝ) ^ (2 * ε * n) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      _ ≤ (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n) := by
          refine le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_)
          exact one_le_mul_of_one_le_of_one_le hK (by nlinarith)

end ArithmeticResults
