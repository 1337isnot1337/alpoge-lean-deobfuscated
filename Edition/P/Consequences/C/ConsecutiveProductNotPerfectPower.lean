/- Reading edition
Proves that a product of k consecutive integers starting at n, with n ≤ k and k ≥ 2, is
never a perfect l-th power for l ≥ 2.
-/

module
public import P.Consequences.A.ArithmeticProgressionPowerDefinitions

@[expose] public section

namespace ArithmeticResults

theorem consecutive_product_ne_perfect_pow {n k y l : ℕ} (hn : 0 < n) (hnk : n ≤ k) (hk : 2 ≤ k) (hl : 2 ≤ l) :
    progressionProduct n 1 k ≠ y ^ l := by
  obtain ⟨p, hp, hmp, hpPow⟩ := Nat.exists_prime_lt_and_le_two_mul ((n + k - 1) / 2) (by omega)
  have hpn : n ≤ p := by omega
  have hSeriesAux : p ≤ n + k - 1 := by omega
  have hi : p - n ∈ Finset.range k := Finset.mem_range.2 (by omega)
  have hsplit : progressionProduct n 1 k = p * ∏ j ∈ (Finset.range k).erase (p - n), (n + j * 1) := by
    unfold progressionProduct
    rw [← Finset.mul_prod_erase _ _ hi]
    congr 1
    omega
  have hR : ¬ p ∣ ∏ j ∈ (Finset.range k).erase (p - n), (n + j * 1) := by
    rw [hp.prime.dvd_finsetProd_iff]
    rintro ⟨j, hj, hdvd⟩
    obtain ⟨hji, hjk⟩ := Finset.mem_erase.1 hj
    rw [Finset.mem_range] at hjk
    obtain ⟨c, hc⟩ := hdvd
    rcases c with _ | _ | c
    · omega
    · omega
    · have : p * (c + 1 + 1) = p * c + 2 * p := by ring
      omega
  intro h
  rw [hsplit] at h
  have hpy : p ∣ y := hp.dvd_of_dvd_pow (h ▸ dvd_mul_right p _)
  have hp2 : p * p ∣ p * ∏ j ∈ (Finset.range k).erase (p - n), (n + j * 1) := by
    rw [h, ← pow_two]
    exact (pow_dvd_pow_of_dvd hpy 2).trans (pow_dvd_pow y hl)
  exact hR (Nat.dvd_of_mul_dvd_mul_left hp.pos hp2)

end ArithmeticResults
