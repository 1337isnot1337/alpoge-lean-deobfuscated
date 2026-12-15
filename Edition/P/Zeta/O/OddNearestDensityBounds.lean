/- Reading edition
Proves integer min and absolute value identities, nearest-odd-integer optimality, and uses
them to bound the pair score and the limiting density by max(1/p, 1 − 3|ω − e|) for some
odd e.
-/

module
public import P.PrimeCoordinates.D.DiagonalPairLimitDensity
public import P.PrimeCoordinates.R.RoundedWeightLimitingDensity

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.LayerDecomposition

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Congruence3 Polynomial

theorem min_eq_sub_abs (a b : ℤ) : min a (2 * b - a) = b - |a - b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right (by linarith)]; ring

theorem le_abs_sub_add_abs_sub (a : ℤ) {q : ℤ} (hq : 0 ≤ q) {m n : ℕ} (h : m ≠ n) :
    q ≤ |a - q * m| + |a - q * n| := by
  have h1 := le_abs_self (a - q * m)
  have h2 := neg_le_abs (a - q * m)
  have h3 := le_abs_self (a - q * n)
  have h4 := neg_le_abs (a - q * n)
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have hmn : (m : ℤ) + 1 ≤ n := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hmn hq
    nlinarith
  · have hmn : (n : ℤ) + 1 ≤ m := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hmn hq
    nlinarith

theorem nearest_odd_abs_le {x : ℝ} (hx : 0 ≤ x) {o : ℕ} (ho : Odd o) :
    |x - ((2 * ⌊x / 2⌋₊ + 1 : ℕ) : ℝ)| ≤ |x - o| := by
  obtain ⟨m, rfl⟩ := ho
  have h1 : (⌊x / 2⌋₊ : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
  have h2 : x / 2 < ⌊x / 2⌋₊ + 1 := Nat.lt_floor_add_one _
  generalize ⌊x / 2⌋₊ = k at h1 h2 ⊢
  have he : |x - ((2 * k + 1 : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_le]; push_cast; constructor <;> linarith
  rcases lt_trichotomy m k with h | rfl | h
  · have hSuccLe2 : (m : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
    calc _ ≤ 1 := he
      _ ≤ x - ((2 * m + 1 : ℕ) : ℝ) :=    by push_cast; linarith
      _ ≤ _ := le_abs_self _
  · exact le_refl _
  · have hSuccLe2 : (k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
    calc _ ≤ 1 := he
      _ ≤ -(x - ((2 * m + 1 : ℕ) : ℝ))    := by push_cast; linarith
      _ ≤ _ := neg_le_abs _

variable {p : ℕ} [Fact p.Prime]

theorem exists_pow_bound_pairScore (a : ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3)
    {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) :
    ∃ i : ℕ, diagonalPairScore (fun _ => a) N f g ≤ (p : ℤ) ^ i ∧
      (diagonalPairScore (fun _ => a) N f g ≤ 0 ∨ ∃ o : ℕ, Odd o ∧
        diagonalPairScore (fun _ => a) N f g ≤ (p : ℤ) ^ i - 3 * |(a : ℤ) - (p : ℤ) ^ i * o|) := by
  classical
  obtain ⟨i, f₀, g₀, rfl, rfl, hc, hW⟩ := exists_frobenius_pair_wronskian_ne h hD
  have hResultantNe : pairDegree f₀ g₀ ≠ 0 := by
    intro h0; apply hD; rw [pairDegree_pow, h0, mul_zero]
  refine ⟨i, ?_⟩
  rw [diagonalScore_eq_of_degree_ne_zero a N h hD]
  simp_rw [target_order_frobenius hc hResultantNe i, pairDegree_pow]
  have hBound := sum_target_order_add_two_le hW N
  rw [h3] at hBound
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton] at hBound ⊢
  push_cast
  simp only [min_eq_sub_abs]
  have hPowNonneg : (0 : ℤ) ≤ (p : ℤ) ^ i := by positivity
  generalize projectiveVanishingOrder x (pairDegree f₀ g₀) (targetPolynomial x f₀ g₀) = o₁ at hBound ⊢
  generalize projectiveVanishingOrder y (pairDegree f₀ g₀) (targetPolynomial y f₀ g₀) = o₂ at hBound ⊢
  generalize projectiveVanishingOrder z (pairDegree f₀ g₀) (targetPolynomial z f₀ g₀) = offset14 at hBound ⊢
  generalize pairDegree f₀ g₀ = D at hBound ⊢
  generalize (p : ℤ) ^ i = q at hPowNonneg ⊢
  have hsN : o₁ + o₂ + offset14 ≤ 2 * D + 1 := by omega
  have hs : (o₁ : ℤ) + o₂ + offset14 ≤ 2 * D + 1 := by exact_mod_cast hsN
  have hA₁ := abs_nonneg ((a : ℤ) - q * o₁)
  have hA₂ := abs_nonneg ((a : ℤ) - q * o₂)
  have hAbsNonneg := abs_nonneg ((a : ℤ) - q * offset14)
  have hqs := mul_le_mul_of_nonneg_left hs hPowNonneg
  refine ⟨by nlinarith, ?_⟩
  by_cases hle : o₁ + o₂ + offset14 ≤ 2 * D
  · left
    have hs' : (o₁ : ℤ) + o₂ + offset14 ≤ 2 * D := by exact_mod_cast hle
    have := mul_le_mul_of_nonneg_left hs' hPowNonneg
    nlinarith
  · have hSumEq : (o₁ : ℤ) + o₂ + offset14 = 2 * D + 1 := by
      exact_mod_cast (by omega : o₁ + o₂ + offset14 = 2 * D + 1)
    have hMulSumEq : q * ((o₁ : ℤ) + o₂ + offset14) = q * (2 * D + 1) := by rw [hSumEq]
    by_cases heq : o₁ = o₂ ∧ o₂ = offset14
    · obtain ⟨h12, h23⟩ := heq
      right
      refine ⟨o₁, Nat.odd_iff.mpr (by omega), ?_⟩
      rw [← h23, ← h12] at hMulSumEq ⊢
      nlinarith
    · left
      rcases not_and_or.mp heq with hNot | hNot
      · have := le_abs_sub_add_abs_sub (a : ℤ) hPowNonneg hNot
        nlinarith
      · have := le_abs_sub_add_abs_sub (a : ℤ) hPowNonneg hNot
        nlinarith

theorem exists_odd_density_bound (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) {ω : ℝ≥0}
    (hω : 3 * (ω : ℝ) ≤ 2 * p) :
    ∃ e : ℕ, Odd e ∧ (uniformLimitDensity N ω : ℝ) ≤ max (1 / (p : ℝ)) (1 - 3 * |(ω : ℝ) - e|) := by
  refine ⟨2 * ⌊(ω : ℝ) / 2⌋₊ + 1, ⟨_, rfl⟩, ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℝ) < p := by linarith
  set e : ℕ := 2 * ⌊(ω : ℝ) / 2⌋₊ + 1 with he
  set b : ℝ := max (1 / (p : ℝ)) (1 - 3 * |(ω : ℝ) - e|) with hb
  have hb1 : 1 / (p : ℝ) ≤ b := le_max_left _ _
  have hb2 : 1 - 3 * |(ω : ℝ) - e| ≤ b := le_max_right _ _
  have hBPos : 0 < b := lt_of_lt_of_le (by positivity) hb1
  refine asymptoticScore_le_of_pair_bound N ω (c := 6) ?_
  intro E f g hfg
  have hPowPos : (0 : ℝ) < (p : ℝ) ^ E := by positivity
  have hBPowNonneg : 0 ≤ b * (p : ℝ) ^ E := mul_nonneg hBPos.le hPowPos.le
  have hFloorLe : (level2 p ω E : ℝ) ≤ (p : ℝ) ^ E * ω := roundedWeight_le_scaled p ω E
  have hLtAddTwo : (p : ℝ) ^ E * ω < level2 p ω E + 2 := scaled_lt_roundedWeight_add_two p ω E
  generalize level2 p ω E = a at hFloorLe hLtAddTwo ⊢
  by_cases hD : pairDegree f g = 0
  · have h0 := diagonalScore_le_of_degree_zero a N hfg hD
    rw [hN] at h0
    push_cast at h0
    have hScoreNonpos : diagonalPairScore (fun _ => a) N f g ≤ 0 := by
      have : (0 : ℤ) ≤ a := Int.natCast_nonneg a
      linarith
    have : (diagonalPairScore (fun _ => a) N f g : ℝ) ≤ 0 := by exact_mod_cast hScoreNonpos
    linarith
  obtain ⟨i, hScoreLe, hIProp⟩ := exists_pow_bound_pairScore a hN hfg hD
  have hR1 : (diagonalPairScore (fun _ => a) N f g : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast hScoreLe
  rcases hIProp with h0 | ⟨o, ho, hlt⟩
  · have : (diagonalPairScore (fun _ => a) N f g : ℝ) ≤ 0 := by exact_mod_cast h0
    linarith
  have hR : (diagonalPairScore (fun _ => a) N f g : ℝ) ≤ (p : ℝ) ^ i - 3 * |(a : ℝ) - (p : ℝ) ^ i * o| := by
    exact_mod_cast hlt
  rcases lt_trichotomy i E with hi | hi | hi
  · have hpi : (p : ℝ) ^ i * p ≤ (p : ℝ) ^ E := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
    have h1 : (p : ℝ) ^ i ≤ 1 / p * (p : ℝ) ^ E := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp0]; linarith
    have := mul_le_mul_of_nonneg_right hb1 hPowPos.le
    linarith
  · rw [hi] at hR
    have hAbsBound := nearest_odd_abs_le ω.coe_nonneg ho
    have h1 : (p : ℝ) ^ E * |(ω : ℝ) - o| = |(p : ℝ) ^ E * ω - (p : ℝ) ^ E * o| := by
      rw [← mul_sub, abs_mul, abs_of_pos hPowPos]
    have h2 : |(p : ℝ) ^ E * ω - (p : ℝ) ^ E * o| ≤
        |(p : ℝ) ^ E * ω - a| + |(a : ℝ) - (p : ℝ) ^ E * o| := abs_sub_le _ _ _
    have h3 : |(p : ℝ) ^ E * ω - a| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have h4 := mul_le_mul_of_nonneg_left hAbsBound hPowPos.le
    have h5 := mul_le_mul_of_nonneg_right hb2 hPowPos.le
    nlinarith
  · have hOneLeO : (1 : ℝ) ≤ o := Nat.one_le_cast.mpr ho.pos
    have hpi : (p : ℝ) ^ E * p ≤ (p : ℝ) ^ i := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
    have h3 := mul_le_mul_of_nonneg_left hω hPowPos.le
    have habs : (p : ℝ) ^ i * o - a ≤ |(a : ℝ) - (p : ℝ) ^ i * o| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hpo : (p : ℝ) ^ i ≤ (p : ℝ) ^ i * o := le_mul_of_one_le_right (by positivity) hOneLeO
    nlinarith

end ZetaTheory.LayerDecomposition
