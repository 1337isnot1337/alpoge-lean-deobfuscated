/- Reading edition
Bounds the radical of consecutive square times cube products and applies the natural abc
inequality to control the product of their cube bases.
-/

module
public import P.Arithmetic.P.PowerfulPairsAndCubeFullShifts

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData

namespace AbcCubeBaseProductBound

theorem natural_radical_le_self6 {m : ℕ} (hm : m ≠ 0) : abcRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

theorem natural_radical_le_of_dvd2 {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : abcRadical m ≤ abcRadical n :=
  Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn)
    (fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)

theorem naturalRadical_pow2 (m : ℕ) {k : ℕ} (hk : k ≠ 0) : abcRadical (m ^ k) = abcRadical m := by
  unfold abcRadical
  rw [Nat.primeFactors_pow m hk]

theorem radical_consecutive_le_base_product {n a b c d : ℕ} (hn : 0 < n) (ha : n = a ^ 2 * b ^ 3)
    (hc : n + 1 = c ^ 2 * d ^ 3) : abcRadical (n * 1 * (n + 1)) ≤ a * b * c * d := by
  have hNonzero : a * b * c * d ≠ 0 := by
    have h1 : a ^ 2 * b ^ 3 ≠ 0 := by omega
    have h2 : c ^ 2 * d ^ 3 ≠ 0 := by omega
    simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at h1 h2 ⊢
    exact ⟨⟨⟨h1.1, h1.2⟩, h2.1⟩, h2.2⟩
  have hdvd : n * 1 * (n + 1) ∣ (a * b * c * d) ^ 3 := by
    rw [mul_one, hc, ha]
    exact ⟨a * c, by ring⟩
  calc abcRadical (n * 1 * (n + 1)) ≤ abcRadical ((a * b * c * d) ^ 3) :=
        natural_radical_le_of_dvd2 hdvd (pow_ne_zero 3 hNonzero)
    _ = abcRadical (a * b * c * d) := naturalRadical_pow2 _ (by norm_num)
    _ ≤ a * b * c * d := natural_radical_le_self6 hNonzero

end AbcCubeBaseProductBound

open AbcCubeBaseProductBound in
theorem cube_base_product_bound_of_abc : AbcCubeBaseProductBound := by
  intro ε K hε hK n a b c d hn ha hc
  have habc := hK n 1 (n + 1) hn one_pos (Nat.coprime_one_right n) rfl
  have hMemRadical := radical_consecutive_le_base_product hn ha hc
  have hProductSqBound2 : (a * b * c * d) ^ 2 * (b * d) ≤ (n + 1) ^ 2 := by
    have : (a * b * c * d) ^ 2 * (b * d) = n * (n + 1) := by rw [ha] at hc ⊢; rw [hc]; ring
    rw [this, sq]
    exact Nat.mul_le_mul_right _ (Nat.le_succ n)
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hNSpec
  set B : ℝ := ((b * d : ℕ) : ℝ) with hBDef
  set P : ℝ := ((a * b * c * d : ℕ) : ℝ) with hPEq
  set R : ℝ := ((abcRadical (n * 1 * (n + 1)) : ℕ) : ℝ) with hRDef
  have hN : 0 < N := by positivity
  have hB : 0 ≤ B := by positivity
  have hP : 0 ≤ P := by positivity
  have hR : 0 ≤ R := by positivity
  have hLeOne : 0 ≤ 1 + ε := by linarith
  have ht : 0 ≤ (1 + ε) / 2 := by linarith
  have hEstimate46 : N ≤ K * R ^ (1 + ε) := by simpa [hNSpec, hRDef] using habc
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push Not at hneg
    have : K * R ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (Real.rpow_nonneg hR _)
    linarith
  have hAction : R ^ (1 + ε) ≤ P ^ (1 + ε) :=
    Real.rpow_le_rpow hR (by simp only [hRDef, hPEq]; exact_mod_cast hMemRadical) hLeOne
  have hProdBound : P ^ 2 * B ≤ N ^ 2 := by
    simp only [hPEq, hBDef, hNSpec]; exact_mod_cast hProductSqBound2
  have hPowBound8 : (P ^ 2 * B) ^ ((1 + ε) / 2) ≤ (N ^ 2) ^ ((1 + ε) / 2) :=
    Real.rpow_le_rpow (by positivity) hProdBound ht
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ ((1 + ε) / 2) = x ^ (1 + ε) := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    push_cast
    ring
  rw [Real.mul_rpow (by positivity) hB, hsq P hP, hsq N hN.le,
    Real.rpow_add hN, Real.rpow_one] at hPowBound8
  have key : N * B ^ ((1 + ε) / 2) ≤ N * (K * N ^ ε) := by
    calc N * B ^ ((1 + ε) / 2) ≤ K * R ^ (1 + ε) * B ^ ((1 + ε) / 2) :=
          mul_le_mul_of_nonneg_right hEstimate46 (Real.rpow_nonneg hB _)
      _ ≤ K * P ^ (1 + ε) * B ^ ((1 + ε) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAction hK0)
            (Real.rpow_nonneg hB _)
      _ = K * (P ^ (1 + ε) * B ^ ((1 + ε) / 2)) := by ring
      _ ≤ K * (N * N ^ ε) := mul_le_mul_of_nonneg_left hPowBound8 hK0
      _ = N * (K * N ^ ε) := by ring
  exact le_of_mul_le_mul_left key hN

end ArithmeticCore.ExplicitTowerInstances
