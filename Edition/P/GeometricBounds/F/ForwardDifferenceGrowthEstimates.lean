/- Reading edition
Derives normalized growth limits from affine iterated forward differences and bounds the
remainder using initial errors and sums of binomial coefficients.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open Filter Topology Finset

namespace ArithmeticCore.MilnorWood2.Normalization2

private lemma iterated_fwd_diff_nat_cast (g : ℝ → ℝ) (k m : ℕ) :
    (fwdDiff 1)^[k] (fun j : ℕ => g j) m = (fwdDiff 1)^[k] g (m : ℝ) := by
  simp [fwdDiff_iter_eq_sum_shift]

private lemma iterated_fwd_diff_sub (f g : ℕ → ℝ) (k m : ℕ) :
    (fwdDiff 1)^[k] (fun j => f j - g j) m = (fwdDiff 1)^[k] f m - (fwdDiff 1)^[k] g m := by
  simp [fwdDiff_iter_eq_sum_shift, smul_sub, sum_sub_distrib]

private lemma iterated_fwd_diff_pow_succ (n : ℕ) (x : ℝ) :
    (fwdDiff (1 : ℝ))^[n] (fun r : ℝ => r ^ (n + 1)) x = (n + 1).factorial * (x + n / 2) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hΔ : (fwdDiff (1 : ℝ) fun r : ℝ => r ^ (n + 2)) =
        ∑ i ∈ range (n + 2), (n + 2).choose i • fun r : ℝ => r ^ i := by
      ext y
      simp [nsmul_eq_mul, fwdDiff, add_pow, sum_range_succ, mul_comm]
    rw [Function.iterate_succ_apply, hΔ, fwdDiff_iter_finsetSum, Finset.sum_apply,
      sum_range_succ, sum_range_succ, sum_eq_zero]
    · rw [fwdDiff_iter_const_smul, fwdDiff_iter_const_smul, zero_add, Pi.smul_apply, Pi.smul_apply,
        ih, fwdDiff_iter_eq_factorial, Pi.natCast_apply, nsmul_eq_mul, nsmul_eq_mul]
      have h2 : ((n + 2).choose n * n.factorial * 2 : ℕ) = (n + 2).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show n ≤ n + 2 by omega)
        simpa [show n + 2 - n = 2 by omega] using this
      have h1 : (n + 2).choose (n + 1) = n + 2 := Nat.choose_succ_self_right (n + 1)
      have h3 : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
      rw [h1]
      have h2' : ((n + 2).choose n : ℝ) * n.factorial * 2 = (n + 2) * (n + 1).factorial := by
        exact_mod_cast h2.trans h3
      rw [show n + 1 + 1 = n + 2 by rfl, h3]
      push_cast
      linear_combination h2' / 2
    · intro i hi
      rw [fwdDiff_iter_const_smul, fwdDiff_iter_pow_eq_zero_of_lt (mem_range.mp hi)]
      simp

private lemma eq_initial_add_sum_fwd_diff (f : ℕ → ℝ) (M : ℕ) :
    f (M + 1) = f 1 + ∑ j ∈ range M, fwdDiff 1 f (j + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    simp [fwdDiff]

private lemma sum_choose_eq_choose_succ (M k : ℕ) :
    ∑ j ∈ range M, (j.choose k : ℝ) = M.choose (k + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ' M k]
    push_cast
    ring

private lemma newton_lower_of_fwd_diff_ge (n : ℕ) (f : ℕ → ℝ) (c : ℝ)
    (hf : ∀ m, 1 ≤ m → c ≤ (fwdDiff 1)^[n] f m) (M : ℕ) :
    ∑ k ∈ range n, (M.choose k : ℝ) * (fwdDiff 1)^[k] f 1 + M.choose n * c ≤ f (M + 1) := by
  induction n generalizing f M with
  | zero => simpa using hf (M + 1) (by omega)
  | succ n ih =>
    have hg : ∀ m, 1 ≤ m → c ≤ (fwdDiff 1)^[n] (fwdDiff 1 f) m := fun m hm => by
      simpa [Function.iterate_succ_apply] using hf m hm
    calc ∑ k ∈ range (n + 1), (M.choose k : ℝ) * (fwdDiff 1)^[k] f 1 + M.choose (n + 1) * c
        = f 1 + ∑ j ∈ range M, (∑ k ∈ range n, (j.choose k : ℝ) * (fwdDiff 1)^[k] (fwdDiff 1 f) 1
            + j.choose n * c) := by
          rw [sum_add_distrib, sum_comm, ← sum_mul, sum_choose_eq_choose_succ, sum_range_succ']
          simp only [sum_mul, Function.iterate_succ_apply, ← sum_choose_eq_choose_succ]
          simp
          ring
      _ ≤ f 1 + ∑ j ∈ range M, fwdDiff 1 f (j + 1) := by
          gcongr with j
          exact ih (fwdDiff 1 f) hg j
      _ = f (M + 1) := (eq_initial_add_sum_fwd_diff f M).symm

private lemma abs_iterated_fwd_diff_le (f : ℕ → ℝ) (A : ℝ) (k : ℕ)
    (hf : ∀ j ≤ k, |f (1 + j)| ≤ A) : |(fwdDiff 1)^[k] f 1| ≤ 2 ^ k * A := by
  rw [fwdDiff_iter_eq_sum_shift]
  calc _ ≤ ∑ j ∈ range (k + 1), |((-1 : ℤ) ^ (k - j) * k.choose j) • f (1 + j • 1)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (k + 1), (k.choose j : ℝ) * A := by
        gcongr with j hj
        rw [zsmul_eq_mul]
        push_cast
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
        gcongr
        simpa using hf j (by simp at hj; omega)
    _ = 2 ^ k * A := by
        rw [← sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose k

private lemma remainder_lower_of_fwd_diff_ge (n : ℕ) (R : ℕ → ℝ) (h γ A : ℝ) (M : ℕ)
    (hR : ∀ m : ℕ, 1 ≤ m → m * h + (n * h + γ) / 2 ≤ (fwdDiff 1)^[n] R m)
    (hA : ∀ m ∈ Set.Icc 1 n, |R m - m ^ (n + 1) * h / (n + 1).factorial| ≤ A) :
    M.choose n * (γ / 2) - 2 ^ n * A * ∑ k ∈ Finset.range n, (M.choose k : ℝ) ≤
      R (M + 1) - (M + 1) ^ (n + 1) * h / (n + 1).factorial := by
  obtain ⟨P, hPDef15⟩ : ∃ P : ℕ → ℝ, P = fun m : ℕ => (m : ℝ) ^ (n + 1) * h / (n + 1).factorial :=
    ⟨_, rfl⟩
  have hP : ∀ m : ℕ, (fwdDiff 1)^[n] P m = h * (m + n / 2) := by
    intro m
    have hPEq19 : P = fun j : ℕ => ((h / (n + 1).factorial) • fun r : ℝ => r ^ (n + 1)) (j : ℝ) := by
      funext j
      simp only [hPDef15, Pi.smul_apply, smul_eq_mul]
      ring
    have hf : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [hPEq19, iterated_fwd_diff_nat_cast, fwdDiff_iter_const_smul, Pi.smul_apply, iterated_fwd_diff_pow_succ,
      smul_eq_mul]
    field_simp
  have hD : ∀ m, 1 ≤ m → γ / 2 ≤ (fwdDiff 1)^[n] (fun j => R j - P j) m := by
    intro m hm
    rw [iterated_fwd_diff_sub, hP]
    linarith [hR m hm]
  have key := newton_lower_of_fwd_diff_ge n _ _ hD M
  have hTermLower : ∀ k ∈ range n, -((M.choose k : ℝ) * (2 ^ n * A)) ≤
      (M.choose k : ℝ) * (fwdDiff 1)^[k] (fun j => R j - P j) 1 := by
    intro k hk
    have hk' := mem_range.mp hk
    have hANonneg : 0 ≤ A := le_trans (abs_nonneg _) (hA 1 ⟨le_rfl, by omega⟩)
    have hb := abs_iterated_fwd_diff_le (fun j => R j - P j) A k (fun j hj => by
      simpa [hPDef15] using hA (1 + j) ⟨by omega, by omega⟩)
    have h2 : (2 : ℝ) ^ k * A ≤ 2 ^ n * A :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk'.le) hANonneg
    have hneg := neg_abs_le ((fwdDiff 1)^[k] (fun j => R j - P j) 1)
    have hc : (0 : ℝ) ≤ M.choose k := by positivity
    nlinarith
  have hsum := sum_le_sum hTermLower
  rw [sum_neg_distrib, ← sum_mul] at hsum
  have hPEq2 : P (M + 1) = ((M : ℝ) + 1) ^ (n + 1) * h / (n + 1).factorial := by
    simp [hPDef15]
  rw [hPEq2] at key
  linarith

private lemma growth_limits_of_affine_fwd_diff (n : ℕ) (R : ℕ → ℝ) (a b : ℝ)
    (hR : ∀ m : ℕ, 1 ≤ m → (fwdDiff 1)^[n] R m = m * a + b) :
    Tendsto (fun m : ℕ => (n + 1).factorial * R m / m ^ (n + 1)) atTop (𝓝 a) ∧
      (a = 0 → Tendsto (fun m : ℕ => n.factorial * R m / m ^ n) atTop (𝓝 b)) := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = b - a * n / 2 := ⟨_, rfl⟩
  obtain ⟨P, hPDef15⟩ : ∃ P : ℕ → ℝ, P = fun m : ℕ =>
      a * (m : ℝ) ^ (n + 1) / (n + 1).factorial + β * (m : ℝ) ^ n / n.factorial := ⟨_, rfl⟩
  have hf1 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  have hFactNe : (n.factorial : ℝ) ≠ 0 := by positivity
  have hP : ∀ m : ℕ, (fwdDiff 1)^[n] P m = m * a + b := by
    intro m
    have hPEq19 : P = fun j : ℕ => (((a / (n + 1).factorial) • fun r : ℝ => r ^ (n + 1)) +
        ((β / n.factorial) • fun r : ℝ => r ^ n)) (j : ℝ) := by
      funext j
      simp only [hPDef15, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hPEq19, iterated_fwd_diff_nat_cast, fwdDiff_iter_add, fwdDiff_iter_const_smul,
      fwdDiff_iter_const_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, iterated_fwd_diff_pow_succ,
      fwdDiff_iter_eq_factorial, Pi.natCast_apply, smul_eq_mul, smul_eq_mul, hβ]
    field_simp
    ring
  obtain ⟨D, hDEq⟩ : ∃ D : ℕ → ℝ, D = fun j => R j - P j := ⟨_, rfl⟩
  have hRDecomp : ∀ m, R m = P m + D m := fun m => by simp [hDEq]
  have hDFormula : ∀ M : ℕ, D (M + 1) = ∑ k ∈ range n, (M.choose k : ℝ) * (fwdDiff 1)^[k] D 1 := by
    intro M
    have hD : ∀ m, 1 ≤ m → (0 : ℝ) ≤ (fwdDiff 1)^[n] D m := fun m hm => by
      rw [hDEq, iterated_fwd_diff_sub, hP, hR m hm, sub_self]
    have hD' : ∀ m, 1 ≤ m → (0 : ℝ) ≤ (fwdDiff 1)^[n] (fun j => P j - R j) m := fun m hm => by
      rw [iterated_fwd_diff_sub, hP, hR m hm, sub_self]
    have h1 := newton_lower_of_fwd_diff_ge n D 0 hD M
    have h2 := newton_lower_of_fwd_diff_ge n (fun j => P j - R j) 0 hD' M
    have h3 : ∀ k, (fwdDiff 1)^[k] (fun j => P j - R j) 1 = -(fwdDiff 1)^[k] D 1 := by
      intro k
      rw [hDEq, iterated_fwd_diff_sub, iterated_fwd_diff_sub]
      ring
    simp only [h3, mul_neg, sum_neg_distrib, mul_zero, add_zero] at h1 h2
    have h4 := hRDecomp (M + 1)
    linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ k ∈ range n, |(fwdDiff 1)^[k] D 1| := ⟨_, rfl⟩
  have hbound : ∀ M : ℕ, |D (M + 1)| * ((M : ℝ) + 1) ≤ S * ((M : ℝ) + 1) ^ n := by
    intro M
    rw [hDFormula, hS, sum_mul]
    calc _ ≤ (∑ k ∈ range n, (M.choose k : ℝ) * |(fwdDiff 1)^[k] D 1|) * ((M : ℝ) + 1) := by
          gcongr
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp [abs_mul]
      _ = ∑ k ∈ range n, ((M.choose k : ℝ) * ((M : ℝ) + 1)) * |(fwdDiff 1)^[k] D 1| := by
          rw [sum_mul]
          congr 1 with k
          ring
      _ ≤ ∑ k ∈ range n, ((M : ℝ) + 1) ^ n * |(fwdDiff 1)^[k] D 1| := by
          gcongr with k hk
          have hk' := mem_range.mp hk
          have hc : (M.choose k : ℝ) ≤ (M : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow M k
          calc (M.choose k : ℝ) * ((M : ℝ) + 1) ≤ ((M : ℝ) + 1) ^ k * ((M : ℝ) + 1) := by
                gcongr
                exact hc.trans (pow_le_pow_left₀ (Nat.cast_nonneg M) (by linarith) k)
            _ = ((M : ℝ) + 1) ^ (k + 1) := (pow_succ _ _).symm
            _ ≤ ((M : ℝ) + 1) ^ n := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) M])
                (by omega)
      _ = _ := by
          congr 1 with k
          ring
  have hE : Tendsto (fun m : ℕ => D m / (m : ℝ) ^ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat S)
    filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.cast_succ, abs_of_pos hpos,
      div_le_div_iff₀ (by positivity) hpos]
    exact hbound M
  have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  constructor
  · have hlim := ((tendsto_const_nhds (x := a)).add
      ((tendsto_const_nhds (x := ((n : ℝ) + 1) * β)).mul hinv)).add
      ((tendsto_const_nhds (x := ((n + 1).factorial : ℝ))).mul (hE.mul hinv))
    simp only [mul_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [hRDecomp m, hPDef15, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · intro ha
    have hlim := (tendsto_const_nhds (x := β)).add
      ((tendsto_const_nhds (x := (n.factorial : ℝ))).mul hE)
    rw [mul_zero, add_zero, hβ, ha, zero_mul, zero_div, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [hRDecomp m, hPDef15, hβ, ha]
    field_simp
    ring

theorem forward_difference_estimates : ForwardDifferenceEstimates := fun n R =>
  ⟨fun a b hR => growth_limits_of_affine_fwd_diff n R a b hR,
    fun h γ A M hR hA => remainder_lower_of_fwd_diff_ge n R h γ A M hR hA⟩

end ArithmeticCore.MilnorWood2.Normalization2
