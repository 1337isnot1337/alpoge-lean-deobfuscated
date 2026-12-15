/- Reading edition
Combines primitive pair estimates across scaling factors using an inverse square sum to
bound the total number of admissible integer pairs.
-/

module

public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting Finset

private theorem large_prime_conductor_pos (A B : ℤ) : 0 < conductorAwayFromTwoThree A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

private theorem sum_inv_sq_le_two2 (N : ℕ) : ∑ d ∈ Icc 1 N, ((d : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← add_sum_Ioc_eq_sum_Icc hN]
  have h := sum_Ioc_inv_sq_le_sub (α := ℝ) one_ne_zero hN
  have h0 : 0 ≤ ((N : ℝ))⁻¹ := by positivity
  simp only [Nat.cast_one, inv_one, one_pow] at h ⊢
  linarith

private theorem cube_le_twelfth_pow_rpow {d c : ℝ} (hd : 1 ≤ d) (hc : 1 / 4 ≤ c) :
    d ^ 3 ≤ (d ^ 12) ^ c := by
  calc d ^ 3 = ((d ^ 3) ^ 4) ^ ((4 : ℕ)⁻¹ : ℝ) :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ (d ^ 12) ^ c := by
        rw [← pow_mul]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hd) (by norm_num; linarith)

private theorem root_thirty_six_mul_le_twice {d : ℝ} (hd : 1 ≤ d) :
    (36 * d) ^ ((1 : ℝ) / 36) ≤ 2 * d := by
  rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num),
    show (2 * d) ^ (36 : ℝ) = (2 * d) ^ 36 by exact_mod_cast Real.rpow_natCast (2 * d) 36,
    mul_pow]
  have : d ≤ d ^ 36 := le_self_pow₀ hd (by norm_num)
  nlinarith

private theorem scaled_primitive_pair_card_bound {C₁ C₂ : ℕ → ℕ} (hind : PrimitiveLargeQuotientCount C₁ C₂) (n : ℕ)
    {X Y : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) {d : ℕ} (hd : 1 ≤ d) (F : Finset (ℤ × ℤ))
    (hF : ∀ q ∈ F, IsMinimalPair q.1 q.2 ∧ discriminantForm q.1 q.2 ≠ 0 ∧
      (d : ℝ) ^ 12 * conductorAwayFromTwoThree q.1 q.2 ≤ X ∧
      Y < 36 * (d : ℝ) * (discriminantToLargeConductorRatio q.1 q.2 : ℝ) ^ 3) :
    (F.card : ℝ) ≤ (zeroCoefficientCountConstant n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) +
      4 * (C₁ n + C₂ n) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)) *
        ((d : ℝ) ^ 2)⁻¹ := by
  have hXNonneg33 : 0 ≤ X := by linarith
  have hYPos : 0 < Y := by linarith
  have hRpowNonneg := Real.rpow_nonneg hXNonneg33 ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))
  rcases F.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp only [card_empty, Nat.cast_zero]
    have := Real.rpow_nonneg hXNonneg33 ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1))
    have := Real.rpow_nonneg hYPos.le (-(1 : ℝ) / 36)
    positivity
  have hOneLeD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hDPowPos : (0 : ℝ) < (d : ℝ) ^ 12 := by positivity
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hX' : 1 ≤ X / (d : ℝ) ^ 12 := by
    have h1 : (1 : ℝ) ≤ conductorAwayFromTwoThree q₀.1 q₀.2 := by
      exact_mod_cast large_prime_conductor_pos q₀.1 q₀.2
    rw [le_div_iff₀ hDPowPos]
    nlinarith [(hF q₀ hq₀).2.2.1]
  set v := (Y / (36 * d)) ^ ((1 : ℝ) / 36) with hWitness
  have hVPos : 0 < v := by positivity
  have hPow36 : v ^ 36 = Y / (36 * d) := by
    have := Real.rpow_inv_natCast_pow (x := Y / (36 * d)) (n := 36) (by positivity) (by norm_num)
    rw [hWitness, one_div]
    exact_mod_cast this
  have hT : (v ^ 12) ^ (-(1 : ℝ) / 12) = v⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hVPos.le]
    norm_num [Real.rpow_neg_one]
  have hVInvLe : v⁻¹ ≤ 2 * d * Y ^ (-(1 : ℝ) / 36) := by
    rw [hWitness, ← Real.inv_rpow (by positivity), inv_div, Real.div_rpow (by positivity) hYPos.le,
      neg_div, Real.rpow_neg hYPos.le, div_eq_mul_inv]
    gcongr
    exact root_thirty_six_mul_le_twice hOneLeD
  have hcard := hind n (X / (d : ℝ) ^ 12) (v ^ 12) hX' (by positivity) F fun q hq => by
    obtain ⟨hr, hD, hN, hIndexJ⟩ := hF q hq
    refine ⟨hr, hD, by rw [le_div_iff₀ hDPowPos]; linarith, ?_⟩
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [← pow_mul, hPow36, div_lt_iff₀ (by positivity)]
    linarith
  have ha : (X / (d : ℝ) ^ 12) ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) ≤
      X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) / (d : ℝ) ^ 2 := by
    rw [Real.div_rpow hXNonneg33 hDPowPos.le]
    refine div_le_div_of_nonneg_left (Real.rpow_nonneg hXNonneg33 _) (by positivity) ?_
    exact (pow_le_pow_right₀ hOneLeD (by norm_num)).trans (cube_le_twelfth_pow_rpow hOneLeD (by linarith))
  have hb : (X / (d : ℝ) ^ 12) ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) ≤
      X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) / (d : ℝ) ^ 3 := by
    rw [Real.div_rpow hXNonneg33 hDPowPos.le]
    exact div_le_div_of_nonneg_left hRpowNonneg (by positivity) (cube_le_twelfth_pow_rpow hOneLeD (by linarith))
  rw [hT] at hcard
  refine hcard.trans ?_
  calc _ ≤ zeroCoefficientCountConstant n * (X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) / (d : ℝ) ^ 2) +
        2 * (C₁ n + C₂ n) * (X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) / (d : ℝ) ^ 3) *
          (2 * d * Y ^ (-(1 : ℝ) / 36)) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hVInvLe (by positivity)
            (mul_nonneg (by positivity) (div_nonneg hRpowNonneg (by positivity))))
    _ = _ := by
        field_simp
        ring

theorem pair_count_of_primitive_count : TailCountFromPrimitiveReduction := by
  intro hSetup C₁ C₂ hind f n X Y hY hYX S hS
  have hX : 1 ≤ X := hY.trans hYX
  have key : ∀ q ∈ S, ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ q.1 = (d : ℤ) ^ 4 * A' ∧
      q.2 = (d : ℤ) ^ 6 * B' ∧ IsMinimalPair A' B' ∧ discriminantForm A' B' ≠ 0 ∧
      (d : ℝ) ^ 12 * conductorAwayFromTwoThree A' B' ≤ X ∧
      Y < 36 * (d : ℝ) * (discriminantToLargeConductorRatio A' B' : ℝ) ^ 3 := fun q hq => by
    obtain ⟨d, A', B', h1, h2, h3, h4, h5, hDivProp, h7, -⟩ := hSetup f X Y hX hY q.1 q.2 (hS q hq)
    exact ⟨d, A', B', h1, h2, h3, h4, h5, hDivProp, h7⟩
  choose! d A' B' hd hA hB hr hD hN hIndexJ using key
  have hmaps : (S : Set (ℤ × ℤ)).MapsTo d (Icc 1 ⌊X⌋₊) := by
    intro q hq
    refine mem_Icc.2 ⟨hd q hq, Nat.le_floor ?_⟩
    have h1 : (1 : ℝ) ≤ conductorAwayFromTwoThree (A' q) (B' q) := by
      exact_mod_cast large_prime_conductor_pos _ _
    have h2 : (d q : ℝ) ≤ (d q : ℝ) ^ 12 := le_self_pow₀ (by exact_mod_cast hd q hq) (by norm_num)
    nlinarith [hN q hq]
  set M := zeroCoefficientCountConstant n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) +
    4 * (C₁ n + C₂ n) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) with hM
  have hCardBound : ∀ e ∈ Icc 1 ⌊X⌋₊, ((S.filter fun q => d q = e).card : ℝ) ≤ M * ((e : ℝ) ^ 2)⁻¹ := by
    intro e he
    have hinj : Set.InjOn (fun q => (A' q, B' q)) (S.filter fun q => d q = e) := by
      intro q hq r hr hqr
      rw [mem_coe, mem_filter] at hq hr
      simp only [Prod.mk.injEq] at hqr
      exact Prod.ext (by rw [hA q hq.1, hA r hr.1, hq.2, hr.2, hqr.1])
        (by rw [hB q hq.1, hB r hr.1, hq.2, hr.2, hqr.2])
    rw [← card_image_of_injOn hinj]
    refine scaled_primitive_pair_card_bound hind n hX hY (mem_Icc.1 he).1 _ ?_
    simp only [mem_image, mem_filter]
    rintro _ ⟨q, ⟨hq, rfl⟩, rfl⟩
    exact ⟨hr q hq, hD q hq, hN q hq, hIndexJ q hq⟩
  have hXNonneg33 : 0 ≤ X := by linarith
  have hMNonneg : 0 ≤ M := by
    have := Real.rpow_nonneg hXNonneg33 ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1))
    have := Real.rpow_nonneg hXNonneg33 ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1))
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Y) (-(1 : ℝ) / 36)
    positivity
  have hab : X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) ≤
      X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    calc _ ≤ X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1) + -(1 : ℝ) / 36) :=
          Real.rpow_le_rpow_of_exponent_le hX (by linarith)
      _ = X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * X ^ (-(1 : ℝ) / 36) :=
          Real.rpow_add (by linarith) _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) hYX (by norm_num)) (Real.rpow_nonneg hXNonneg33 _)
  calc (S.card : ℝ) = ∑ e ∈ Icc 1 ⌊X⌋₊, ((S.filter fun q => d q = e).card : ℝ) := by
        rw [card_eq_sum_card_fiberwise hmaps]
        push_cast
        rfl
    _ ≤ ∑ e ∈ Icc 1 ⌊X⌋₊, M * ((e : ℝ) ^ 2)⁻¹ := sum_le_sum hCardBound
    _ = M * ∑ e ∈ Icc 1 ⌊X⌋₊, ((e : ℝ) ^ 2)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ M * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two2 _) hMNonneg
    _ ≤ _ := by
        rw [hM, combinedCountingBound2]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg (α := ℝ) (zeroCoefficientCountConstant n))]

end ArithmeticResults.ConductorCount2
