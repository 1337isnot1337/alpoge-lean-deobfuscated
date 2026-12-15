/- Reading edition
Rescales the two coordinates by p² and p³ and uses periodic summation to reduce a shifted
discriminant density to the case where p does not divide A.
-/

module

public import P.Consequences.L.LatticeCountsAndLocalDensityStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting Finset

private theorem sum_supported_on_multiples {f : ℕ → ℝ} {d K : ℕ} (hd : 0 < d)
    (hf : ∀ x, ¬ d ∣ x → f x = 0) : ∑ x ∈ range (d * K), f x = ∑ y ∈ range K, f (d * y) := by
  rw [← sum_image fun y _ y' _ h => Nat.eq_of_mul_eq_mul_left hd h]
  symm
  apply sum_subset
  · intro x hx
    simp only [mem_image, mem_range] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    exact Nat.mul_lt_mul_of_pos_left hy hd
  · intro x hx hx'
    refine hf x fun ⟨y, hy⟩ => hx' ?_
    subst hy
    simp only [mem_range] at hx
    exact mem_image.2 ⟨y, mem_range.2 (Nat.lt_of_mul_lt_mul_left hx), rfl⟩

private theorem scaled_disc_condition_iff {p : ℕ} (hp : p ≠ 0) (n : ℕ) (a b : ℤ) :
    HasScaledDiscriminantDivisibility p n ((p : ℤ) ^ 2 * a) ((p : ℤ) ^ 3 * b) ↔ HasUnitAAndDiscriminantDivisibility p n a b := by
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  have hdisc : discriminantForm ((p : ℤ) ^ 2 * a) ((p : ℤ) ^ 3 * b) = (p : ℤ) ^ 6 * discriminantForm a b := by
    simp only [discriminantForm]; ring
  rw [HasScaledDiscriminantDivisibility, HasUnitAAndDiscriminantDivisibility, hdisc, pow_add, mul_comm ((p : ℤ) ^ n),
    mul_dvd_mul_iff_left (pow_ne_zero 6 hp'), show (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * p by ring,
    mul_dvd_mul_iff_left (pow_ne_zero 2 hp')]
  simp

private theorem unit_disc_indicator_periodic (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    IsPeriodicMod (p ^ n) fun A B => realIndicator (HasUnitAAndDiscriminantDivisibility p n A B) := by
  intro A B A' B' hA hB
  have hdvd : (p : ℤ) ∣ ((p ^ n : ℕ) : ℤ) := by
    push_cast; exact dvd_pow_self _ (by omega)
  have hD : discriminantForm A B ≡ discriminantForm A' B' [ZMOD (p ^ n : ℕ)] := by
    unfold discriminantForm; gcongr
  have hA' : A ≡ A' [ZMOD p] := hA.of_dvd hdvd
  push_cast at hD
  rw [Int.ModEq] at hA' hD
  simp only [HasUnitAAndDiscriminantDivisibility, Int.dvd_iff_emod_eq_zero, hA', hD]

theorem scaled_disc_density_of_unit_density : ScaledDensityFromUnitADensity := by
  intro hsum hBound p hp hpFive n M hn hM
  obtain ⟨k, rfl⟩ : ∃ k, M = n + 6 + k := ⟨M - (n + 6), by omega⟩
  have hp0 : 0 < p := hp.pos
  set φ : ℤ → ℤ → ℝ := fun A B => realIndicator (HasUnitAAndDiscriminantDivisibility p n A B) with hφ
  have hDoubleSum : ∑ a ∈ range (p ^ (n + 6 + k)), ∑ b ∈ range (p ^ (n + 6 + k)),
      realIndicator (HasScaledDiscriminantDivisibility p n a b) =
      ∑ a ∈ range (p ^ n * p ^ (k + 4)), ∑ b ∈ range (p ^ n * p ^ (k + 3)), φ a b := by
    rw [show p ^ (n + 6 + k) = p ^ 2 * (p ^ n * p ^ (k + 4)) by ring,
      sum_supported_on_multiples (pow_pos hp0 2)]
    · refine sum_congr rfl fun a _ => ?_
      rw [show p ^ 2 * (p ^ n * p ^ (k + 4)) = p ^ 3 * (p ^ n * p ^ (k + 3)) by ring,
        sum_supported_on_multiples (pow_pos hp0 3)]
      · refine sum_congr rfl fun b _ => ?_
        push_cast
        rw [hφ, scaled_disc_condition_iff hp.ne_zero]
      · intro b hb
        simp only [realIndicator, ite_eq_right_iff, one_ne_zero, imp_false]
        rintro ⟨-, -, h, -⟩
        exact hb (by exact_mod_cast h)
    · intro a ha
      refine sum_eq_zero fun b _ => ?_
      simp only [realIndicator, ite_eq_right_iff, one_ne_zero, imp_false]
      rintro ⟨h, -⟩
      exact ha (by exact_mod_cast h)
  have hper := hsum (p ^ n) (p ^ (k + 4)) (p ^ (k + 3)) φ (unit_disc_indicator_periodic p hn)
  have hbase := hBound p hp hpFive n n hn le_rfl
  rw [residuePairAverage] at hbase ⊢
  rw [hDoubleSum, hper]
  simp only [hφ]
  have hpPos : (0 : ℝ) < p := by exact_mod_cast hp0
  rw [div_eq_div_iff (by positivity) (by positivity)] at hbase
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast at hbase ⊢
  linear_combination (p : ℝ) ^ (k + 4) * p ^ (k + 3) * p ^ 5 * hbase

end ArithmeticResults.ConductorCount2
