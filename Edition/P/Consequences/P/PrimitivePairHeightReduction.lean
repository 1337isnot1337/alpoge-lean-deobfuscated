/- Reading edition
Combines discriminant factorization, a height inequality and a separate zero coordinate
estimate to reduce primitive pair counting to auxiliary bounds.
-/

module

public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

private theorem one_le_conductor_product (A B : ℤ) : 1 ≤ conductorAwayFromTwoThree A B := by
  refine Nat.succ_le_of_lt (Finset.prod_pos fun p hp => ?_)
  have := Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  split_ifs <;> positivity

private theorem disc_natAbs_le_thirty_one_height (A B : ℤ) :
    (discriminantForm A B).natAbs ≤ 31 * coefficientHeight A B := by
  have h := Int.natAbs_add_le (4 * A ^ 3) (27 * B ^ 2)
  norm_num [Int.natAbs_mul, Int.natAbs_pow] at h
  have h₁ := le_max_left (A.natAbs ^ 3) (B.natAbs ^ 2)
  have h₂ := le_max_right (A.natAbs ^ 3) (B.natAbs ^ 2)
  rw [discriminantForm, coefficientHeight]
  linarith

private theorem half_le_neg_inv_pow {T : ℝ} {k : ℕ} (hk : k ≠ 0) (hT : 0 < T)
    (hT2 : T ≤ 2 ^ k) : 1 / 2 ≤ T ^ (-(1 : ℝ) / k) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  calc (1 : ℝ) / 2 = ((2 : ℝ) ^ k) ^ (-(1 : ℝ) / k) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hk',
          Real.rpow_neg_one, one_div]
    _ ≤ T ^ (-(1 : ℝ) / k) :=
        Real.rpow_le_rpow_of_nonpos hT hT2 (div_nonpos_of_nonpos_of_nonneg (by norm_num)
          (Nat.cast_nonneg k))

private theorem height_condition_of_large_quotient (hfac : DiscriminantFactorizationIdentities) {X s : ℝ} (hX : 0 ≤ X)
    (hs : 0 < s) {A B : ℤ} (hReductionBound : IsMinimalPair A B) (hA : A ≠ 0) (hB : B ≠ 0)
    (hD : discriminantForm A B ≠ 0) (hN : (conductorAwayFromTwoThree A B : ℝ) ≤ X)
    (hNBound3 : X / s < conductorAwayFromTwoThree A B) (hIndexJ : s ^ 2 < discriminantToLargeConductorRatio A B) :
    IsLargeHeightConductorPair X (X * s / 31) A B := by
  refine ⟨hReductionBound, hA, hB, hD, hN, ?_⟩
  have hProdBound : (conductorAwayFromTwoThree A B : ℝ) * discriminantToLargeConductorRatio A B = (discriminantForm A B).natAbs := by
    exact_mod_cast (hfac A B hD).1
  have hHeightBound4 : ((discriminantForm A B).natAbs : ℝ) ≤ 31 * coefficientHeight A B := by
    exact_mod_cast disc_natAbs_le_thirty_one_height A B
  have hXs : X * s = X / s * s ^ 2 := by field_simp
  have hlt : X * s < (conductorAwayFromTwoThree A B : ℝ) * discriminantToLargeConductorRatio A B :=
    hXs ▸ mul_lt_mul'' hNBound3 hIndexJ (by positivity) (by positivity)
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem primitive_count_of_height_reduction : LargeQuotientCountFromPairBounds := by
  intro hfac hZeroSlice C₁ C₂ hAtomCount2 hReduction n X T hX hT S hS
  have hXZero : 0 < X := by linarith
  have he : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hax : 0 ≤ (zeroCoefficientCountConstant n : ℝ) * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) := by positivity
  have hC₁ : 0 ≤ (C₁ n : ℝ) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12) := by
    positivity
  have hC₂ : 0 ≤ (C₂ n : ℝ) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by positivity
  by_cases hFourLe : T ≤ 4096
  · have hc : 1 / 2 ≤ T ^ (-(1 : ℝ) / 12) := by
      exact_mod_cast half_le_neg_inv_pow (k := 12) (by norm_num) hT (by norm_num [hFourLe])
    have h := hReduction n X hX S fun q hq => ⟨(hS q hq).1, (hS q hq).2.1, (hS q hq).2.2.1⟩
    nlinarith [mul_le_mul_of_nonneg_left hc hC₂]
  push Not at hFourLe
  have hs : (64 : ℝ) < √T := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; linarith)
  have hs0 : 0 < √T := by linarith
  have hSqrtBound : √T ^ (-(1 : ℝ) / 6) = T ^ (-(1 : ℝ) / 12) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le]
    norm_num
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun q : ℤ × ℤ => q.1 = 0 ∨ q.2 = 0)
  have hFilterSplit := Finset.card_filter_add_card_filter_not
    (s := S.filter fun q : ℤ × ℤ => ¬ (q.1 = 0 ∨ q.2 = 0))
    (fun q : ℤ × ℤ => (conductorAwayFromTwoThree q.1 q.2 : ℝ) ≤ X / √T)
  set S₀ := S.filter fun q : ℤ × ℤ => q.1 = 0 ∨ q.2 = 0
  set R := S.filter fun q : ℤ × ℤ => ¬ (q.1 = 0 ∨ q.2 = 0)
  set S₁ := R.filter fun q : ℤ × ℤ => (conductorAwayFromTwoThree q.1 q.2 : ℝ) ≤ X / √T
  set S₂ := R.filter fun q : ℤ × ℤ => ¬ (conductorAwayFromTwoThree q.1 q.2 : ℝ) ≤ X / √T
  have hcard : (S.card : ℝ) = S₀.card + S₁.card + S₂.card := by
    exact_mod_cast (by omega : S.card = S₀.card + S₁.card + S₂.card)
  have h₀ := hZeroSlice n X hX S₀ fun q hq => by
    obtain ⟨hq2, hq⟩ := Finset.mem_filter.mp hq
    exact ⟨(hS q hq2).1, hq, (hS q hq2).2.1, (hS q hq2).2.2.1⟩
  have h₁ : (S₁.card : ℝ) ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
      T ^ (-(1 : ℝ) / 12) := by
    by_cases hXs : 1 ≤ X / √T
    · calc (S₁.card : ℝ) ≤ C₂ n * (X / √T) ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) :=
            hReduction n (X / √T) hXs S₁ fun q hq => by
              obtain ⟨hQPos3, hq⟩ := Finset.mem_filter.mp hq
              have hq' := hS q (Finset.mem_filter.mp hQPos3).1
              exact ⟨hq'.1, hq'.2.1, hq⟩
        _ = C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
              √T ^ (-((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))) := by
            rw [Real.rpow_neg hs0.le, Real.div_rpow hXZero.le hs0.le, div_eq_mul_inv, mul_assoc]
        _ ≤ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * √T ^ (-(1 : ℝ) / 6) := by
            gcongr
            exacts [by linarith, by linarith]
        _ = _ := by rw [hSqrtBound]
    · push Not at hXs
      have hempty : S₁ = ∅ := Finset.filter_eq_empty_iff.mpr fun q _ hq => by
        have : (1 : ℝ) ≤ conductorAwayFromTwoThree q.1 q.2 := by
          exact_mod_cast one_le_conductor_product q.1 q.2
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have h₂ : (S₂.card : ℝ) ≤ 2 * C₁ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) *
      T ^ (-(1 : ℝ) / 12) := by
    have hDataZ : 1 ≤ X * √T / 31 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    have h31 : 1 / 2 ≤ (31 : ℝ) ^ (-(1 : ℝ) / 6) := by
      exact_mod_cast half_le_neg_inv_pow (k := 6) (by norm_num) (by norm_num) (by norm_num)
    have hXe : X ^ (1 + 1 / ((n : ℝ) + 1)) * X ^ (-(1 : ℝ) / 6) =
        X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add hXZero]
      ring_nf
    calc (S₂.card : ℝ) ≤ C₁ n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (X * √T / 31) ^ (-(1 : ℝ) / 6) :=
          hAtomCount2 n X _ hX hDataZ S₂ fun q hq => by
            obtain ⟨hQPos3, hNBound3⟩ := Finset.mem_filter.mp hq
            obtain ⟨hq2, hax⟩ := Finset.mem_filter.mp hQPos3
            obtain ⟨hReductionBound, hD, hN, hIndexJ⟩ := hS q hq2
            push Not at hax hNBound3
            exact height_condition_of_large_quotient hfac hXZero.le hs0 hReductionBound hax.1 hax.2 hD hN hNBound3
              (by rwa [Real.sq_sqrt hT.le])
      _ = C₁ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12) /
            31 ^ (-(1 : ℝ) / 6) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hXZero.le hs0.le, hSqrtBound,
            ← hXe]
          ring
      _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h31 hC₁]
  rw [hcard]
  nlinarith

end ArithmeticResults.ConductorCount2
