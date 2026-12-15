/- Reading edition
Finds two polynomial terms of equal nonarchimedean absolute value to derive a rational
root norm exponent whose denominator is coprime to q.
-/

module
public import P.Arithmetic.R.RootValuationExponentFrameworkPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm

open Finset

private theorem nonarch_abs_sum_lt_of_pos {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w)
    (s : Finset ℕ) (t : ℕ → L) {M : ℝ} (hM : 0 < M) (h : ∀ k ∈ s, w (t k) < M) :
    w (∑ k ∈ s, t k) < M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hna _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem exists_pair_abs_eq_of_sum_eq_zero {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w) (n : ℕ)
    (t : ℕ → L) (hn : t n ≠ 0) (hsum : ∑ k ∈ range (n + 1), t k = 0) :
    ∃ a b : ℕ, a < b ∧ b ≤ n ∧ t a ≠ 0 ∧ t b ≠ 0 ∧ w (t a) = w (t b) := by
  obtain ⟨m, hm, hmax⟩ := (range (n + 1)).exists_max_image (fun k => w (t k)) ⟨n, by simp⟩
  have hnm : w (t n) ≤ w (t m) := hmax n (by simp)
  have hWPos : 0 < w (t m) := lt_of_lt_of_le (w.pos hn) hnm
  have hm0 : t m ≠ 0 := fun h => by simp [h] at hWPos
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key : ∃ k ∈ (range (n + 1)).erase m, w (t k) = w (t m) := by
    by_contra H
    push Not at H
    have hlt : w (∑ k ∈ (range (n + 1)).erase m, t k) < w (t m) :=
      nonarch_abs_sum_lt_of_pos hna _ t hWPos fun k hk => lt_of_le_of_ne (hmax k (mem_of_mem_erase hk)) (H k hk)
    have hSumErase : ∑ k ∈ (range (n + 1)).erase m, t k = -t m := by
      rw [← Finset.add_sum_erase _ _ hm] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [hSumErase, map_neg_eq_map] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, hkWeight⟩ := key
  have hKNeM : k ≠ m := ne_of_mem_erase hk
  have hKLeN : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
  have htkNeZero : t k ≠ 0 := fun h => by simp [h] at hkWeight; linarith
  rcases lt_or_gt_of_ne hKNeM with h | h
  · exact ⟨k, m, h, hmn, htkNeZero, hm0, hkWeight⟩
  · exact ⟨m, k, h, hKLeN, hm0, htkNeZero, hkWeight.symm⟩

private theorem not_dvd_den_sub_div_nat_succ {q : ℕ} (hq : q.Prime) (u v : ℚ) (n : ℕ) (hu : ¬ q ∣ u.den) (hWitness : ¬ q ∣ v.den)
    (hn : ¬ q ∣ n + 1) : ¬ q ∣ ((u - v) / ((n + 1 : ℕ) : ℚ)).den := by
  have hf : (u - v) / ((n + 1 : ℕ) : ℚ) = Rat.divInt (u - v).num (((u - v).den * (n + 1) : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [← div_div, Rat.num_div_den]
  have h1 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ (u - v).den * (n + 1) := by
    rw [hf]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have h2 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ u.den * v.den * (n + 1) :=
    h1.trans (Nat.mul_dvd_mul_right (Rat.sub_den_dvd u v) _)
  intro hd
  rcases (Nat.Prime.dvd_mul hq).mp (hd.trans h2) with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hu h
    · exact hWitness h
  · exact hn h

theorem root_exponent_q_integral : rootNormRationalExponent := by
  intro L _ w q m N c e y hq hMPos2 hna hN hy hLeadNe hsum hBound
  have hNPos : (0 : ℝ) < N := lt_trans one_pos hN
  obtain ⟨a, b, hab, hARange, ha0, hBRange, heq⟩ :=
    exists_pair_abs_eq_of_sum_eq_zero hna m (fun k => c k * y ^ k) (mul_ne_zero hLeadNe (pow_ne_zero _ hy)) hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hca : c a ≠ 0 := left_ne_zero_of_mul ha0
  have hcb : c (a + n + 1) ≠ 0 := left_ne_zero_of_mul hBRange
  obtain ⟨hda, hwa⟩ := hBound a (by omega) hca
  obtain ⟨hdb, hwb⟩ := hBound (a + n + 1) hARange hcb
  have hn : ¬ q ∣ n + 1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  refine ⟨(e a - e (a + n + 1)) / ((n + 1 : ℕ) : ℚ), not_dvd_den_sub_div_nat_succ hq _ _ n hda hdb hn, ?_⟩
  have hwy : 0 < w y := w.pos hy
  simp only [map_mul, map_pow, hwa, hwb] at heq
  have hWPow : w y ^ (n + 1) = N ^ ((e (a + n + 1) : ℝ) - e a) := by
    have hya : 0 < w y ^ a := pow_pos hwy a
    have h1 : N ^ (-(e a : ℝ)) = N ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1) := by
      have : N ^ (-(e a : ℝ)) * w y ^ a = (N ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
        rw [heq]; ring
      exact mul_right_cancel₀ hya.ne' this
    have h2 : N ^ ((e (a + n + 1) : ℝ) - e a) = N ^ (-(e a : ℝ)) / N ^ (-(e (a + n + 1) : ℝ)) := by
      rw [← Real.rpow_sub hNPos]; ring_nf
    rw [h2, h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hNPos _).ne']
  rw [← pow_left_inj₀ hwy.le (Real.rpow_pos_of_pos hNPos _).le (Nat.succ_ne_zero n), hWPow,
    ← Real.rpow_natCast, ← Real.rpow_mul hNPos.le]
  congr 1
  push_cast
  field_simp
  ring

end ArithmeticCore.UniformExplicitBoundsForm
