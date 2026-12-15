/- Reading edition
Approximates exact squarefree gaps by periodic tests excluding small prime squares and
bounds the contribution of intervals containing large prime square divisors.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentReductions

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

namespace FixedGapDensityReduction

def IsSquarefreeUpTo (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ^ 2 ∣ n

def IsSquarefreeGapUpTo (z g m : ℕ) : Prop :=
  IsSquarefreeUpTo z m ∧ IsSquarefreeUpTo z (m + g) ∧ ∀ i : ℕ, 1 ≤ i → i < g → ¬ IsSquarefreeUpTo z (m + i)

theorem squarefreeUpTo_add_factorial_sq (z n : ℕ) :
    IsSquarefreeUpTo z (n + z.factorial ^ 2) ↔ IsSquarefreeUpTo z n := by
  unfold IsSquarefreeUpTo
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hpz => ?_
  have h : p ^ 2 ∣ z.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpz) 2
  rw [Nat.dvd_add_left h]

theorem gapUpTo_add_factorial_sq (z g m : ℕ) :
    IsSquarefreeGapUpTo z g (m + z.factorial ^ 2) ↔ IsSquarefreeGapUpTo z g m := by
  have e : ∀ i, m + z.factorial ^ 2 + i = m + i + z.factorial ^ 2 := fun i => by ring
  simp only [IsSquarefreeGapUpTo, e, squarefreeUpTo_add_factorial_sq]

theorem squarefree_iff_no_prime_sq_dvd (n : ℕ) : Squarefree n ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp only [sq]

theorem squarefree_iff_truncated_of_no_large {z g m : ℕ}
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) (i : ℕ) (hi : i ≤ g) :
    Squarefree (m + i) ↔ IsSquarefreeUpTo z (m + i) := by
  rw [squarefree_iff_no_prime_sq_dvd]
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp hdvd
    by_cases hpz : p ≤ z
    · exact h p hp hpz hdvd
    · exact H ⟨i, hi, p, hp, by omega, hdvd⟩

theorem gap_iff_truncated_of_no_large (hGapChar : NextSquarefreeGapCharacterization) {z g m : ℕ} (hg : 1 ≤ g)
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) :
    (Squarefree m ∧ nextSquarefreeGap m = g) ↔ IsSquarefreeGapUpTo z g m := by
  have e := squarefree_iff_truncated_of_no_large H
  have e0 : Squarefree m ↔ IsSquarefreeUpTo z m := by simpa using e 0 (Nat.zero_le g)
  rw [hGapChar m g hg, IsSquarefreeGapUpTo, e0, e g le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun h2 => by rw [e i h2.le]

theorem sieve_error_le_mul_of_thresholds {g z M N : ℕ} {η : ℝ} (hη : 0 < η) (hz : 2 * ((g : ℝ) + 1) / η < z)
    (hM : 8 * ((g : ℝ) + 1) ^ 2 / η ^ 2 < M) (hN : M + g ≤ N) :
    ((g : ℝ) + 1) * ((N : ℝ) / z + Real.sqrt (N + g)) ≤ η * N := by
  set c : ℝ := (g : ℝ) + 1 with hcDef
  have hc : 0 < c := by positivity
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hzpos : (0 : ℝ) < z := lt_trans (by positivity) hz
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast (show M ≤ N by omega)
  have hgLeN : (g : ℝ) ≤ N := by exact_mod_cast (show g ≤ N by omega)
  rw [div_lt_iff₀ hη] at hz
  rw [div_lt_iff₀ (by positivity)] at hM
  have h1 : c * ((N : ℝ) / z) ≤ η * N / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hzpos]
    nlinarith [mul_nonneg (sub_nonneg.2 hz.le) hNNonneg]
  have h3 : 8 * c ^ 2 ≤ η ^ 2 * N := by nlinarith [mul_le_mul_of_nonneg_left hMN (sq_nonneg η)]
  have h4 : c ^ 2 * (N + g) ≤ (η * N / 2) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h3 hNNonneg, mul_le_mul_of_nonneg_left hgLeN (sq_nonneg c)]
  have h2 : c * Real.sqrt (N + g) ≤ η * N / 2 := by
    calc c * Real.sqrt (N + g) = Real.sqrt (c ^ 2 * (N + g)) := by
          rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      _ ≤ Real.sqrt ((η * N / 2) ^ 2) := Real.sqrt_le_sqrt h4
      _ = η * N / 2 := Real.sqrt_sq (by positivity)
  rw [mul_add]
  linarith

end FixedGapDensityReduction

open FixedGapDensityReduction in
theorem gap_density_of_periodic_approx : FixedGapDensityReduction := by
  intro hGapChar hper hDominates hDensity g hg
  refine hDominates (fun m => Squarefree m ∧ nextSquarefreeGap m = g) fun η hη => ?_
  obtain ⟨z, hz⟩ := exists_nat_gt (2 * ((g : ℝ) + 1) / η)
  have hOneLeZ : 1 ≤ z := by
    have h0 : (0 : ℝ) < z := lt_trans (by positivity) hz
    have : 0 < z := by exact_mod_cast h0
    omega
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * ((g : ℝ) + 1) ^ 2 / η ^ 2)
  refine ⟨IsSquarefreeGapUpTo z g, _, hper _ _ (by positivity) (gapUpTo_add_factorial_sq z g), M + g,
    fun N hN => ?_⟩
  calc ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ¬ ((Squarefree m ∧ nextSquarefreeGap m = g) ↔ IsSquarefreeGapUpTo z g m)}.ncard : ℝ)
      ≤ ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i}.ncard : ℝ) := by
        refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ((Set.finite_Iic N).subset fun m hm => hm.2.1))
        rintro m ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        by_contra H
        exact h3 (gap_iff_truncated_of_no_large hGapChar hg H)
    _ ≤ (g + 1) * ((N : ℝ) / z + Real.sqrt (N + g)) := hDensity z g N hOneLeZ
    _ ≤ η * N := sieve_error_le_mul_of_thresholds hη hz hM hN

end ArithmeticCore.ExplicitTowerInstances
