/- Reading edition
Defines approximation of a scaled diagonal indicator tensor by sums of normalized
sign-table products modulo integers, and shows a half-scale hardness statement implies a
finer exponentially small hardness statement.
-/

module

public import Mathlib

@[expose] public section

open UniqueFactorizationMonoid

namespace AuxiliaryTheory

def diagonalIndicator2 (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

structure SignTable (N : ℕ) where
  p : ℕ
  hp : p ≤ N
  h : ℕ
  table : Fin 4 → Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType

noncomputable def SignTable.value2 {N : ℕ} (t : SignTable N) (x : Fin 4 → Fin (2 ^ N)) : ℝ :=
  (∑ hV01, ∑ i₂₃, ∑ hIndexThree, ∑ indexPair, (t.table 0 (x 0) hV01 hIndexThree : ℝ) * (t.table 1 (x 1) hV01 indexPair : ℝ) *
    (t.table 2 (x 2) i₂₃ indexPair : ℝ) * (t.table 3 (x 3) i₂₃ hIndexThree : ℝ)) / 2 ^ t.h

def approxBySignTables (N J : ℕ) (θ acc : ℝ) : Prop :=
  ∃ (t : Fin J → SignTable N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ), ∀ x,
    |θ * diagonalIndicator2 N x - ∑ j, (t j).value2 x - Z x| ≤ acc

def hardFineApprox : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ approxBySignTables N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))

def hardHalfApprox : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ approxBySignTables N J (1 / 2) (1 / 2 ^ (C * N))

theorem approxBySignTables.scale_pow_two {N J : ℕ} {θ acc : ℝ} (k : ℕ) (H : approxBySignTables N J θ acc) :
    approxBySignTables N J (2 ^ k * θ) (2 ^ k * acc) := by
  obtain ⟨t, Z, hDataZ⟩ := H
  have hint : ∀ (s : SignTable N) x, ∃ n : ℤ, s.value2 x = n / 2 ^ s.h := fun s x =>
    ⟨∑ hV01, ∑ i₂₃, ∑ hIndexThree, ∑ indexPair, (s.table 0 (x 0) hV01 hIndexThree : ℤ) * (s.table 1 (x 1) hV01 indexPair : ℤ) *
      (s.table 2 (x 2) i₂₃ indexPair : ℤ) * (s.table 3 (x 3) i₂₃ hIndexThree : ℤ), by simp [SignTable.value2]⟩
  let t' : Fin J → SignTable N := fun j => { t j with h := (t j).h - k }
  have hdiff : ∀ j x, ∃ n : ℤ, 2 ^ k * (t j).value2 x = (t' j).value2 x + n := by
    intro j x
    obtain ⟨n, hn⟩ := hint (t j) x
    have hn' : (t' j).value2 x = n / 2 ^ ((t j).h - k) := by
      have : (t j).value2 x * 2 ^ (t j).h = n := by rw [hn]; field_simp
      rw [← this]; simp [SignTable.value2, t']
    rcases le_total k (t j).h with hk | hk
    · refine ⟨0, ?_⟩
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      rw [hn', hn, hd, Nat.add_sub_cancel_left, pow_add]; field_simp; simp
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      refine ⟨(2 ^ d - 1) * n, ?_⟩
      rw [hn', hn, Nat.sub_eq_zero_of_le hk, hd, pow_add]; push_cast; field_simp; ring
  choose n hn using hdiff
  refine ⟨t', fun x => 2 ^ k * Z x + ∑ j, n j x, fun x => ?_⟩
  have : 2 ^ k * θ * diagonalIndicator2 N x - ∑ j, (t' j).value2 x - ((2 ^ k * Z x + ∑ j, n j x : ℤ) : ℝ)
      = 2 ^ k * (θ * diagonalIndicator2 N x - ∑ j, (t j).value2 x - Z x) := by
    rw [mul_sub, mul_sub, Finset.mul_sum]; simp only [hn, Finset.sum_add_distrib]; push_cast; ring
  rw [this, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hDataZ x) (by positivity)

theorem approxBySignTables.mono {N J : ℕ} {θ acc acc' : ℝ} (h : acc ≤ acc') (H : approxBySignTables N J θ acc) :
    approxBySignTables N J θ acc' :=
  let ⟨t, Z, hDataZ⟩ := H; ⟨t, Z, fun x => (hDataZ x).trans h⟩

theorem hardHalfApprox.implies_hardFineApprox (H : hardHalfApprox) : hardFineApprox := by
  obtain ⟨δ, C, hδ, H⟩ := H
  refine ⟨δ, C + 1, hδ, (H.and_eventually (Filter.eventually_ge_atTop 1)).mono ?_⟩
  rintro N ⟨hN, h1⟩ J hIndexJ hI
  obtain ⟨k, hk⟩ : ∃ k, (C + 1) * N = k + 1 := ⟨(C + 1) * N - 1, by have : 1 ≤ (C + 1) * N := Nat.mul_pos (by omega) h1; omega⟩
  have h2 := hI.scale_pow_two k
  have e1 : (2 : ℝ) ^ k * (1 / 2 ^ ((C + 1) * N)) = 1 / 2 := by rw [hk, pow_succ]; field_simp
  rw [e1] at h2
  refine hN J hIndexJ (h2.mono ?_)
  have e2 : 2 * (C + 1) * N = k + (C * N + (N + 1)) := by nlinarith
  rw [e2, pow_add, pow_add]
  have : (1 : ℝ) ≤ 2 ^ (N + 1) := one_le_pow₀ (by norm_num)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < 2 ^ k * 2 ^ (C * N) by positivity]

end AuxiliaryTheory
