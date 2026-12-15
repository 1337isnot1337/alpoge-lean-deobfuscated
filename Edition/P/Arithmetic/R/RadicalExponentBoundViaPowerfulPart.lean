/- Reading edition
Splits an integer into its squarefree-exponent part and a powerful cofactor, bounds the
radical accordingly, and proves a numerical estimate 4k·30^(1+1/64) ≤ 3600k used in an
assembly proof.
-/

module
public import P.Arithmetic.F.FibonacciPrimeDensityThresholds
public import P.Consequences.N.NaturalRadicalBounds

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults ArithmeticCore.ExplicitTowerInstances

namespace fibQuotientBoundFromInequality

theorem div_simple_prime_part_full_and_mul_eq {m : ℕ} (hm : m ≠ 0) :
    IsKFull 2 (m / simplePrimePart m) ∧ simplePrimePart m * (m / simplePrimePart m) = m := by
  classical
  set Q := ∏ p ∈ m.primeFactors with ¬ m.factorization p = 1, p ^ m.factorization p
  have hMulEq25 : simplePrimePart m * Q = m := by
    calc simplePrimePart m * Q
        = (∏ p ∈ m.primeFactors with m.factorization p = 1, p ^ m.factorization p) * Q := by
          congr 1
          exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2, pow_one]
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
          Finset.prod_filter_mul_prod_filter_not _ _ _
      _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm
  have he : 0 < simplePrimePart m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hMulEq25 ▸ hm))
  have hDivEq : m / simplePrimePart m = Q := Nat.div_eq_of_eq_mul_right he hMulEq25.symm
  rw [hDivEq]
  refine ⟨⟨Finset.prod_pos fun p hp ↦
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hp).1) _, fun l hl hlDvd ↦ ?_⟩, hMulEq25⟩
  obtain ⟨p, hp, hlDvdP⟩ := (Nat.prime_iff.1 hl).dvd_finsetProd_iff _ |>.1 hlDvd
  have hp' := Finset.mem_filter.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hp'.1
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hpp).1 (hl.dvd_of_dvd_pow hlDvdP)
  have hpos := hpp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp'.1)
  exact (pow_dvd_pow l (by omega)).trans (Finset.dvd_prod_of_mem _ hp)

theorem radical_sq_mul_div_simple_prime_part_le_sq (hRadicalBound4 : KFullRadicalPowerBound) {m : ℕ} (hm : m ≠ 0) :
    abcRadical m ^ 2 * (m / simplePrimePart m) ≤ m ^ 2 := by
  obtain ⟨hQ, hMulEq25⟩ := div_simple_prime_part_full_and_mul_eq hm
  set Q := m / simplePrimePart m
  have he : 0 < simplePrimePart m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hMulEq25 ▸ hm))
  have hRadicalLe : abcRadical m ≤ simplePrimePart m * abcRadical Q :=
    calc abcRadical m = abcRadical (simplePrimePart m * Q) := by rw [hMulEq25]
      _ ≤ abcRadical (simplePrimePart m) * abcRadical Q := naturalRadical_properties.1 _ _
      _ ≤ simplePrimePart m * abcRadical Q := Nat.mul_le_mul_right _ (naturalRadical_properties.2.2.1 _ he)
  calc abcRadical m ^ 2 * Q ≤ (simplePrimePart m * abcRadical Q) ^ 2 * Q := by gcongr
    _ = simplePrimePart m ^ 2 * (abcRadical Q ^ 2 * Q) := by ring
    _ ≤ simplePrimePart m ^ 2 * (Q * Q) := by gcongr; exact hRadicalBound4 2     Q hQ
    _ = (simplePrimePart m * Q) ^ 2 := by ring
    _ = m ^ 2 := by rw [hMulEq25]

theorem four_k_rpow_le_3600k (k : ℕ) :
    4 * (k : ℝ) * (30 : ℝ) ^ (1 + 1 / 64 : ℝ) ≤ 3600 * k := by
  have h : (30 : ℝ) ^ (1 + 1 / 64 : ℝ) ≤ 30 ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (30 : ℝ) ^ (2 : ℝ) = 900 := by norm_num
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

end fibQuotientBoundFromInequality

open fibQuotientBoundFromInequality in
theorem radical_exponent_bound_proof : fibQuotientBoundFromInequality := by
  intro hRadicalBound4 k hK n hn
  set δ : ℝ := 1 / 64 with hδ
  set A : ℝ := 4 * (k : ℝ) * 30 ^ (1 + δ)
  have hANonneg : 0 ≤ A := by positivity
  have hA : A ≤ 3600 * k := four_k_rpow_le_3600k k
  set m := Nat.fib n
  have hm0 : 0 < m := Nat.fib_pos.2 (by omega)
  obtain ⟨hQ, -⟩ := div_simple_prime_part_full_and_mul_eq hm0.ne'
  set P := m / simplePrimePart m
  have hR : abcRadical m ^ 2 * P ≤ m ^ 2 := radical_sq_mul_div_simple_prime_part_le_sq hRadicalBound4 hm0.ne'
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast hQ.1
  have hR' : ((abcRadical m : ℕ) : ℝ) ^ 2 * P ≤ (m : ℝ) ^ 2 := by exact_mod_cast hR
  set r : ℝ := ((abcRadical m : ℕ) : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hb : (m : ℝ) ^ 2 ≤ A * ((m : ℝ) * r) ^ (1 + δ) := by
    have := hK n hn
    rw [mul_assoc 30, Real.mul_rpow (by norm_num) (by positivity)] at this
    simpa only [A, mul_assoc] using this
  have hsq : (m : ℝ) ^ 4 ≤ A ^ 2 * (((m : ℝ) * r) ^ 2) ^ (1 + δ) := by
    rw [← Real.rpow_pow_comm (by positivity), ← mul_pow,
      show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hb 2
  have hPowRewrite : ((m : ℝ) ^ 4) ^ (1 + δ) = (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast (m : ℝ) 4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    rw [hδ]
    ring
  have key : (P : ℝ) ^ (1 + δ) * (m : ℝ) ^ 4 ≤ A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 :=
    calc (P : ℝ) ^ (1 + δ) * (m : ℝ) ^ 4
        ≤ (P : ℝ) ^ (1 + δ) * (A ^ 2 * (((m : ℝ) * r) ^ 2) ^ (1 + δ)) := by gcongr
      _ = A ^ 2 * (((m : ℝ) * r) ^ 2 * P) ^ (1 + δ) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          ring
      _ ≤ A ^ 2 * ((m : ℝ) ^ 4) ^ (1 + δ) := by
          gcongr
          calc ((m : ℝ) * r) ^ 2 * P = (m : ℝ) ^ 2 * (r ^ 2 * P) := by ring
            _ ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ 2 := by gcongr
            _ = (m : ℝ) ^ 4 := by ring
      _ = A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 := by rw [hPowRewrite]; ring
  have hQuotLe := le_of_mul_le_mul_right key (by positivity)
  calc ((m / simplePrimePart m : ℕ) : ℝ) = (P : ℝ) := rfl
    _ ≤ (P : ℝ) ^ (1 + δ) := Real.self_le_rpow_of_one_le hP (by norm_num)
    _ ≤ A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) := hQuotLe
    _ ≤ (3600 * (k : ℝ)) ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) := by gcongr
    _ = ((fibQuotientConstant k : ℕ) : ℝ) * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ) := by
          simp only [fibQuotientConstant, m]
          push_cast
          ring

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
