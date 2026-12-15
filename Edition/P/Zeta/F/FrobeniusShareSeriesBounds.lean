/- Reading edition
Shows the Frobenius share of a prime lies in [0,1], bounds prime powers geometrically, and
proves the Frobenius power series is absolutely summable for Re s > 1.
-/

module

public import P.Zeta.A.ArtinLogSeriesData

@[expose] public section

namespace ZetaTheory.LocalFactors.CharacterMap

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

namespace FrobeniusSeriesBounds

theorem frobeniusShare_nonneg3 (c : Gal(M/ℚ)) (p : ℕ) : 0 ≤ ZeroEstimates.frobeniusShare M c p := by
  rw [ZeroEstimates.frobeniusShare]
  split_ifs <;> positivity

theorem frobeniusShare_le_one3 (c : Gal(M/ℚ)) (p : ℕ) : ZeroEstimates.frobeniusShare M c p ≤ 1 := by
  rw [ZeroEstimates.frobeniusShare]
  split_ifs
  · rcases finite_or_infinite
        {P : Ideal (𝓞 M) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M)} with h | h
    · refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast Nat.card_le_card_of_injective
        (fun P : {P : Ideal (𝓞 M) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M) ∧
          IsArithFrobAt ℤ c P} =>
          (⟨P.1, P.2.1⟩ : {P : Ideal (𝓞 M) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M)}))
        (fun a b hab => Subtype.ext (by have h' := congrArg Subtype.val hab; exact h'))
    · have h0 : Nat.card {P : Ideal (𝓞 M) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M)} = 0 :=
        Nat.card_eq_zero_of_infinite
      rw [h0, Nat.cast_zero, div_zero]
      exact zero_le_one
  · exact zero_le_one

theorem summable_log_mul_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => Real.log n * (n : ℝ) ^ (-σ)) := by
  have hε : 0 < (σ - 1) / 2 := by linarith
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Real.log_natCast_nonneg n)
    (Real.rpow_nonneg n.cast_nonneg _)) (fun n => ?_)
    ((Real.summable_nat_rpow.mpr (by linarith : (σ - 1) / 2 - σ < -1)).div_const ((σ - 1) / 2))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.log_zero, zero_mul]
    exact div_nonneg (Real.rpow_nonneg le_rfl _) hε.le
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc Real.log n * (n : ℝ) ^ (-σ)
        ≤ (n : ℝ) ^ ((σ - 1) / 2) / ((σ - 1) / 2) * (n : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right (Real.log_le_rpow_div hpos.le hε) (Real.rpow_nonneg hpos.le _)
      _ = (n : ℝ) ^ ((σ - 1) / 2 - σ) / ((σ - 1) / 2) := by
          rw [Real.rpow_sub hpos, Real.rpow_neg hpos.le]
          ring

theorem rpow_neg_mul_le_geometric {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 1 ≤ σ) {j : ℕ} (hj : 1 ≤ j) :
    (n : ℝ) ^ (-((j : ℝ) * σ)) ≤ 2 * (n : ℝ) ^ (-σ) * (1 / 2 : ℝ) ^ j := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
  have hx1 : (n : ℝ) ^ (-σ) ≤ 1 / 2 := by
    calc (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (n : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hn'
  rw [show -((j : ℝ) * σ) = -σ * j by ring, Real.rpow_mul (by positivity), Real.rpow_natCast]
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  calc ((n : ℝ) ^ (-σ)) ^ (k + 1) = (n : ℝ) ^ (-σ) * ((n : ℝ) ^ (-σ)) ^ k := pow_succ' _ _
    _ ≤ (n : ℝ) ^ (-σ) * (1 / 2 : ℝ) ^ k := by gcongr
    _ = 2 * (n : ℝ) ^ (-σ) * (1 / 2 : ℝ) ^ (k + 1) := by ring

end FrobeniusSeriesBounds

theorem summable_frobeniusPowerTerm (σ : Gal(M/ℚ)) {s : ℂ} (hs : 1 < s.re) :
    Summable (frobeniusPowerTerm (ZeroEstimates.frobeniusShare M) σ s) := by
  classical
  set N : ℝ := (Fintype.card Gal(M/ℚ) : ℝ) with hN
  have hg : Summable (fun pj : ℕ × ℕ =>
      (2 * N * (Real.log pj.1 * (pj.1 : ℝ) ^ (-s.re))) * (1 / 2 : ℝ) ^ pj.2) :=
    Summable.mul_of_nonneg ((FrobeniusSeriesBounds.summable_log_mul_rpow hs).mul_left (2 * N))
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      (fun n => mul_nonneg (by positivity) (mul_nonneg (Real.log_natCast_nonneg n)
        (Real.rpow_nonneg n.cast_nonneg _)))
      (fun j => by positivity)
  refine Summable.of_norm_bounded hg (fun pj => ?_)
  obtain ⟨n, j⟩ := pj
  have hg0 : 0 ≤ (2 * N * (Real.log n * (n : ℝ) ^ (-s.re))) * (1 / 2 : ℝ) ^ j :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (Real.log_natCast_nonneg n)
      (Real.rpow_nonneg n.cast_nonneg _))) (by positivity)
  rw [frobeniusPowerTerm]
  split_ifs with h
  · have hS0 : 0 ≤ ∑ c ∈ Finset.univ.filter (fun c : Gal(M/ℚ) => c ^ j = σ),
        ZeroEstimates.frobeniusShare M c n :=
      Finset.sum_nonneg fun c _ => FrobeniusSeriesBounds.frobeniusShare_nonneg3 c n
    have hSumFilter : ∑ c ∈ Finset.univ.filter (fun c : Gal(M/ℚ) => c ^ j = σ),
        ZeroEstimates.frobeniusShare M c n ≤ N := by
      calc ∑ c ∈ Finset.univ.filter (fun c : Gal(M/ℚ) => c ^ j = σ), ZeroEstimates.frobeniusShare M c n
          ≤ ∑ c ∈ Finset.univ.filter (fun c : Gal(M/ℚ) => c ^ j = σ), (1 : ℝ) :=
            Finset.sum_le_sum fun c _ => FrobeniusSeriesBounds.frobeniusShare_le_one3 c n
        _ ≤ N := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, hN]
            exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_univ.le
    have hLogNonneg : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hLogNonneg hS0),
      Complex.norm_natCast_cpow_of_pos h.1.pos,
      show (-((j : ℂ) * s)).re = -((j : ℝ) * s.re) by simp]
    calc Real.log n * (∑ c ∈ Finset.univ.filter (fun c : Gal(M/ℚ) => c ^ j = σ),
          ZeroEstimates.frobeniusShare M c n) * (n : ℝ) ^ (-((j : ℝ) * s.re))
        ≤ Real.log n * N * (2 * (n : ℝ) ^ (-s.re) * (1 / 2 : ℝ) ^ j) := by
          gcongr
          exact FrobeniusSeriesBounds.rpow_neg_mul_le_geometric h.1.two_le hs.le h.2
      _ = (2 * N * (Real.log n * (n : ℝ) ^ (-s.re))) * (1 / 2 : ℝ) ^ j := by ring
  · rw [norm_zero]
    exact hg0

end ZetaTheory.LocalFactors.CharacterMap
