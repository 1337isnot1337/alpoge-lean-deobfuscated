/- Reading edition
Using the triangular number formula, chooses an initial range of integers k satisfying
size constraints relative to a prime p such that a weighted sum exceeds √p/10.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma two_mul_sum_Icc_eq (K : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 K, k = K * (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

private lemma mul_lt_of_square_bound {p n₁ n₂ k : ℕ} (hn₁ : 0 < n₁) (h₂ : n₂ ^ 2 < p)
    (hk : (k ^ 2 * n₁ * n₂) ^ 2 ≤ p ^ 3) : k * n₂ < p := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) h₂
  have h4 : (k * n₂) ^ 4 < p ^ 4 := by
    calc (k * n₂) ^ 4 = (k ^ 2 * 1 * n₂) ^ 2 * n₂ ^ 2 := by ring
      _ ≤ (k ^ 2 * n₁ * n₂) ^ 2 * n₂ ^ 2 := by gcongr; omega
      _ ≤ p ^ 3 * n₂ ^ 2 := by gcongr
      _ < p ^ 3 * p := by gcongr
      _ = p ^ 4 := by ring
  exact lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) h4

theorem exists_range_with_large_weighted_sum {p n₁ n₂ : ℕ} (hp : 1000 ≤ p) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (h₁ : n₁ ^ 2 < p) (h₂ : n₂ ^ 2 < p) :
    ∃ K : ℕ, (∀ k ∈ Finset.Icc 1 K, k * n₂ < p ∧ (k ^ 2 * n₁ * n₂) ^ 2 ≤ p ^ 3) ∧
      (p : ℝ) ^ (1 / 2 : ℝ) / 10 ≤ ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * n₂ * n₁ / p := by
  have hp0 : 0 < p := by omega
  have hm : n₁ * n₂ < p := by
    have : (n₁ * n₂) ^ 2 < p ^ 2 := by
      rw [mul_pow, sq p]
      exact Nat.mul_lt_mul'' h₁ h₂
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) this
  have h1 : (1 ^ 2 * n₁ * n₂) ^ 2 ≤ p ^ 3 := by
    calc (1 ^ 2 * n₁ * n₂) ^ 2 = (n₁ * n₂) ^ 2 * 1 := by ring
      _ ≤ p ^ 2 * p := by gcongr; omega
      _ = p ^ 3 := by ring
  obtain ⟨K, hK⟩ : ∃ K, K = Nat.findGreatest (fun k => (k ^ 2 * n₁ * n₂) ^ 2 ≤ p ^ 3) p :=
    ⟨_, rfl⟩
  have hKP : (K ^ 2 * n₁ * n₂) ^ 2 ≤ p ^ 3 := by
    rw [hK]
    exact Nat.findGreatest_spec (P := fun k => (k ^ 2 * n₁ * n₂) ^ 2 ≤ p ^ 3)
      (by omega : 1 ≤ p) h1
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact Nat.le_findGreatest (P := fun k => (k ^ 2 * n₁ * n₂) ^ 2 ≤ p ^ 3) (by omega) h1
  have hKLtP : K < p :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right K hn₂) (mul_lt_of_square_bound hn₁ h₂ hKP)
  have hnext : ¬((K + 1) ^ 2 * n₁ * n₂) ^ 2 ≤ p ^ 3 := by
    have := Nat.findGreatest_is_greatest (P := fun k => (k ^ 2 * n₁ * n₂) ^ 2 ≤ p ^ 3)
      (n := p) (k := K + 1) (by omega) (by omega)
    exact this
  refine ⟨K, fun k hk => ?_, ?_⟩
  · have hk' := Finset.mem_Icc.mp hk
    have hSqLePCube : (k ^ 2 * n₁ * n₂) ^ 2 ≤ p ^ 3 := le_trans (by gcongr; exact hk'.2) hKP
    exact ⟨mul_lt_of_square_bound hn₁ h₂ hSqLePCube, hSqLePCube⟩
  · obtain ⟨S, hS⟩ : ∃ S, S = ∑ k ∈ Finset.Icc 1 K, k := ⟨_, rfl⟩
    have hS2 : 2 * S = K * (K + 1) := hS ▸ two_mul_sum_Icc_eq K
    have hPCubeLt : p ^ 3 < 16 * S ^ 2 * (n₁ * n₂) ^ 2 := by
      have h4 : (K + 1) ^ 2 ≤ 4 * S := by nlinarith
      calc p ^ 3 < ((K + 1) ^ 2 * n₁ * n₂) ^ 2 := not_le.mp hnext
        _ = ((K + 1) ^ 2) ^ 2 * (n₁ * n₂) ^ 2 := by ring
        _ ≤ (4 * S) ^ 2 * (n₁ * n₂) ^ 2 := by gcongr
        _ = 16 * S ^ 2 * (n₁ * n₂) ^ 2 := by ring
    have hsum : ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * n₂ * n₁ / p = (S : ℝ) * n₂ * n₁ / p := by
      rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, hS, Nat.cast_sum]
    have hpPos : (0 : ℝ) < p := by exact_mod_cast hp0
    have hPCubeLtReal : (p : ℝ) ^ 3 < 16 * (S : ℝ) ^ 2 * ((n₁ : ℝ) * n₂) ^ 2 := by
      exact_mod_cast hPCubeLt
    have hsq : (√(p : ℝ) * p) ^ 2 = (p : ℝ) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hpPos.le]
      ring
    have hlt : √(p : ℝ) * p < 4 * ((S : ℝ) * n₂ * n₁) := by
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      rw [hsq]
      nlinarith
    have hnn : (0 : ℝ) ≤ (S : ℝ) * n₂ * n₁ := by positivity
    rw [← Real.sqrt_eq_rpow, hsum, div_le_div_iff₀ (by norm_num) hpPos]
    linarith

end ArithmeticResults
