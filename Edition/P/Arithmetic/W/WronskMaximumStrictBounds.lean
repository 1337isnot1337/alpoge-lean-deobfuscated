/- Reading edition
Proves strict valuation bounds for pairwise derivative combinations of a quartic Fermat
solution, shows the maximal combination is invariant under swapping halves, and identifies
when it is attained.
-/

import P.Arithmetic.V.ValuationMaxAndWronskAttainment

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem strict_wronsk_bounds_off_max [CharZero F] {c : Fin 4 → F} (hNonzero : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hComboNe4 : ∀ i j, i ≠ j → derivativeBracket D c i j ≠ 0) (hR : OcticBounds.IsAdmissibleBlock D v δ c) {i j : Fin 4} (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (hSecondMax : v (c j) = max (v (c 2)) (v (c 3))) :
    (∀ l, v (c l) * v (derivativeBracket D c 0 1) < v (c i) * maxMinorValuation D v c) ∧
      v (c i) * v (derivativeBracket D c 2 3) < v (c j) * maxMinorValuation D v c := by
  set E := maxMinorValuation D v c with hEEq
  set N := maxCoordValuation v c with hNSpec
  have hcNe : ∀ k, v (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (hNonzero k)
  have hle := coord_valuation_le_max v c
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hcNe 0)) (hle 0))
  have hNPos : (0 : Γ) < N := zero_lt_iff.2 hN
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (hComboNe4 0 1 (by decide))))
    (minor_valuation_le_max D v c 0 1))
  have hNEq : N = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := maxValuation_eq_max_four v c
  have e2 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -e
  have U : (∀ l, v (c l) * v (derivativeBracket D c 0 1) < v (c i) * E) ∧ v (c i) * v (derivativeBracket D c 2 3) < v (c j) * E ∧
      v (derivativeBracket D c 0 1) < E ∧ v (derivativeBracket D c 2 3) < E := by
    unfold OcticBounds.IsAdmissibleBlock at hR
    split_ifs at hR with hem
    · have hMaxLt : max (v (c 0)) (v (c 1)) < N := (div_lt_one₀ hNPos).1 (by simpa [OcticBounds.firstPairMaxRatio] using hem)
      have hMaxEq3 : max (v (c 2)) (v (c 3)) = N := by
        rw [hNEq] at hMaxLt ⊢
        rcases max_choice (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
        · rw [h] at hMaxLt; exact absurd hMaxLt (lt_irrefl _)
        · rw [h]
      have hbe : v (c 2 ^ 8 - c 3 ^ 8) < N ^ 8 := by
        rw [e2]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
          exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) hMaxLt) zero_le (by norm_num)
      obtain ⟨p2, hMaxEq9⟩ := both_eq_max_of_octic_diff_lt v hN hMaxEq3 hbe
      have hp := hR.1
      simp only [OcticBounds.normalizedFirstMinor, OcticBounds.firstPairMaxRatio, normalizedBracketSup, ← hEEq, ← hNSpec] at hp
      have hp' : v (derivativeBracket D c 0 1) < max (v (c 0)) (v (c 1)) / N * E := by
        have := (div_lt_iff₀ (pow_pos hNPos 2)).1 hp
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at this
        exact this
      have hMulEq : N * (max (v (c 0)) (v (c 1)) / N * E) = max (v (c 0)) (v (c 1)) * E := by
        rw [div_eq_mul_inv]
        calc N * (max (v (c 0)) (v (c 1)) * N⁻¹ * E) = (N * N⁻¹) * (max (v (c 0)) (v (c 1)) * E) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hN, one_mul]
      have hComboLt3 : v (derivativeBracket D c 0 1) < E := lt_of_lt_of_le hp'
        (mul_le_of_le_one_left zero_le ((div_le_one₀ hNPos).2 hMaxLt.le))
      have h23 : N ^ 7 * v (derivativeBracket D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := by
        have hq := congrArg v (weighted_minor_identity_of_octic D c e)
        rw [map_mul, map_pow, p2] at hq
        rw [hq]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul, map_pow] <;>
          exact mul_le_mul' (pow_le_pow_left₀ zero_le (by simp) 7) (minor_valuation_le_max D v c _ _)
      have hPowLt : max (v (c 0)) (v (c 1)) ^ 8 * E < N ^ 8 * E :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMaxLt zero_le (by norm_num)) (zero_lt_iff.2 hE)
      refine ⟨fun l => ?_, ?_, hComboLt3, ?_⟩
      · rw [hmi]
        calc v (c l) * v (derivativeBracket D c 0 1) ≤ N * v (derivativeBracket D c 0 1) := mul_le_mul_of_nonneg_right (hle l) zero_le
          _ < N * (max (v (c 0)) (v (c 1)) / N * E) := mul_lt_mul_left_ne_zero hN hp'
          _ = _ := hMulEq
      · rw [hmi, hSecondMax, hMaxEq3]
        apply lt_of_mul_lt_mul_left_val (a := N ^ 7)
        calc N ^ 7 * (max (v (c 0)) (v (c 1)) * v (derivativeBracket D c 2 3))
            = max (v (c 0)) (v (c 1)) * (N ^ 7 * v (derivativeBracket D c 2 3)) := mul_left_comm _ _ _
          _ ≤ max (v (c 0)) (v (c 1)) * (max (v (c 0)) (v (c 1)) ^ 7 * E) := mul_le_mul_left_val h23
          _ = max (v (c 0)) (v (c 1)) ^ 8 * E := by rw [← mul_assoc, ← pow_succ']
          _ < N ^ 8 * E := hPowLt
          _ = N ^ 7 * (N * E) := by rw [pow_succ, mul_assoc]
      · apply lt_of_mul_lt_mul_left_val (a := N ^ 7)
        calc N ^ 7 * v (derivativeBracket D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := h23
          _ < N ^ 7 * E := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMaxLt zero_le (by norm_num))
              (zero_lt_iff.2 hE)
    · obtain ⟨hac, hnb, hnn, -⟩ := hR
      have hMaxEq2 : max (v (c 0)) (v (c 1)) = N := le_antisymm (max_le (hle 0) (hle 1))
        ((one_le_div₀ hNPos).1 (not_lt.1 (by simpa [OcticBounds.firstPairMaxRatio] using hem)))
      have hA := coord_max_swap_pairs v c
      have hMaxEq : max (v (c 2)) (v (c 3)) = N := by
        have := hac
        simp only [OcticBounds.firstPairMaxRatio, hA] at this
        have h' := (div_eq_one_iff_eq hN).1 this
        simpa [swapPairs3] using h'
      have hbe : v (c 0 ^ 8 - c 1 ^ 8) < N ^ 8 := by
        simp only [OcticBounds.normalizedOcticDifference, OcticBounds.octicDifference] at hnb
        exact (div_lt_one₀ (pow_pos hNPos 8)).1 hnb
      obtain ⟨p0, p1⟩ := both_eq_max_of_octic_diff_lt v hN hMaxEq2 hbe
      obtain ⟨p2, hMaxEq9⟩ := both_eq_max_of_octic_diff_lt v hN hMaxEq (by rw [e2]; exact hbe)
      simp only [normalizedBracketPairMax, normalizedBracketSup, ← hEEq, ← hNSpec] at hnn
      have hlt := (div_lt_div_iff_of_pos_right (pow_pos hNPos 2)).1 hnn
      have hComboLt : v (derivativeBracket D c 0 1) < E := lt_of_le_of_lt (le_max_left _ _) hlt
      have hComboLt2 : v (derivativeBracket D c 2 3) < E := lt_of_le_of_lt (le_max_right _ _) hlt
      have hci : v (c i) = N := by rw [hmi, hMaxEq2]
      have hcj : v (c j) = N := by rw [hSecondMax, hMaxEq]
      have hAllEq : ∀ l, v (c l) = N := fun l => by fin_cases l <;> assumption
      refine ⟨fun l => ?_, ?_, hComboLt, hComboLt2⟩
      · rw [hAllEq l, hci]; exact mul_lt_mul_left_ne_zero hN hComboLt
      · rw [hci, hcj]; exact mul_lt_mul_left_ne_zero hN hComboLt2
  exact ⟨U.1, U.2.1⟩

theorem wronskPair_swapHalves (b : Fin 4 → F) (k l : Fin 4) :
    derivativeBracket D (swapPairs3 b) k l = derivativeBracket D b (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
  fin_cases k <;> fin_cases l <;> rfl

theorem maxWronsk_swapHalves (b : Fin 4 → F) : maxMinorValuation D v (swapPairs3 b) = maxMinorValuation D v b := by
  apply le_antisymm
  · obtain ⟨k, l, h⟩ := exists_minor_valuation_eq_max D v (swapPairs3 b)
    rw [← h, wronskPair_swapHalves]; exact minor_valuation_le_max D v b _ _
  · obtain ⟨k, l, h⟩ := exists_minor_valuation_eq_max D v b
    rw [← h]
    have e : ∀ m : Fin 4, ![2, 3, 0, 1] (![2, 3, 0, 1] m) = m := fun m => by fin_cases m <;> rfl
    have := minor_valuation_le_max D v (swapPairs3 b) (![2, 3, 0, 1] k) (![2, 3, 0, 1] l)
    rwa [wronskPair_swapHalves, e, e] at this

theorem wronsk_max_attained_and_strict [CharZero F] {b : Fin 4 → F} (s : OcticBounds.NondegenerateSolution D b) (side : Bool)
    (hR : OcticBounds.IsAdmissibleBlock D v δ (OcticBounds.homogeneous_vanish_of_generic side b)) :
    (∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
      v (b j) = max (v (b 2)) (v (b 3)) → v (derivativeBracket D b i j) = maxMinorValuation D v b) ∧
    max (v (b 2)) (v (b 3)) * v (derivativeBracket D b 0 1) < max (v (b 0)) (v (b 1)) * maxMinorValuation D v b ∧
    max (v (b 0)) (v (b 1)) * v (derivativeBracket D b 2 3) < max (v (b 2)) (v (b 3)) * maxMinorValuation D v b := by
  obtain ⟨e, hNonzero, -, hComboNe4⟩ := s
  have hExistsI : ∃ i, (i = 0 ∨ i = 1) ∧ v (b i) = max (v (b 0)) (v (b 1)) := by
    rcases max_choice (v (b 0)) (v (b 1)) with h | h
    · exact ⟨0, Or.inl rfl, h.symm⟩
    · exact ⟨1, Or.inr rfl, h.symm⟩
  have hExistsJ : ∃ j, (j = 2 ∨ j = 3) ∧ v (b j) = max (v (b 2)) (v (b 3)) := by
    rcases max_choice (v (b 2)) (v (b 3)) with h | h
    · exact ⟨2, Or.inl rfl, h.symm⟩
    · exact ⟨3, Or.inr rfl, h.symm⟩
  obtain ⟨i0, hi0Mem, hi0Spec⟩ := hExistsI
  obtain ⟨j0, hj0, hjSpec⟩ := hExistsJ
  cases side
  · have hs : OcticBounds.homogeneous_vanish_of_generic false b = b := by simp [OcticBounds.homogeneous_vanish_of_generic]
    rw [hs] at hR
    obtain ⟨hStrictFirst, hWronskBound2⟩ := strict_wronsk_bounds_off_max D v δ hNonzero e hComboNe4 hR hi0Mem hj0 hi0Spec hjSpec
    refine ⟨fun i j hi hj hmi hSecondMax => wronsk_val_eq_max_of_maximal D v δ hNonzero e hComboNe4 hR hi hj hmi hSecondMax, ?_, ?_⟩
    · have := hStrictFirst j0; rwa [hjSpec, hi0Spec] at this
    · rwa [hi0Spec, hjSpec] at hWronskBound2
  · have hs : OcticBounds.homogeneous_vanish_of_generic true b = swapPairs3 b := by simp [OcticBounds.homogeneous_vanish_of_generic]
    rw [hs] at hR
    have hne' : ∀ i, swapPairs3 b i ≠ 0 := fun i => by fin_cases i <;> simp [swapPairs3, hNonzero]
    have e' : swapPairs3 b 0 ^ 8 + swapPairs3 b 3 ^ 8 = swapPairs3 b 1 ^ 8 + swapPairs3 b 2 ^ 8 := by
      simp [swapPairs3]; linear_combination -e
    have hComboNe : ∀ i j, i ≠ j → derivativeBracket D (swapPairs3 b) i j ≠ 0 := fun i j hij => by
      rw [wronskPair_swapHalves]; apply hComboNe4
      fin_cases i <;> fin_cases j <;> simp_all
    have hSwapZero : swapPairs3 b 0 = b 2 := rfl
    have hA1 : swapPairs3 b 1 = b 3 := rfl
    have hA2 : swapPairs3 b 2 = b 0 := rfl
    have hSwapThree : swapPairs3 b 3 = b 1 := rfl
    have tr : ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
        v (b j) = max (v (b 2)) (v (b 3)) → v (derivativeBracket D b i j) = maxMinorValuation D v b := by
      intro i j hi hj hmi hSecondMax
      have key : ∀ i' j', (i' = 0 ∨ i' = 1) → (j' = 2 ∨ j' = 3) → swapPairs3 b i' = b j → swapPairs3 b j' = b i →
          derivativeBracket D (swapPairs3 b) i' j' = -derivativeBracket D b i j := by
        intro i' j' hi' hj' h1 h2
        simp only [derivativeBracket, h1, h2]; ring
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      all_goals first
        | (have h := wronsk_val_eq_max_of_maximal D v δ hne' e' hComboNe hR (i := 0) (j := 2) (Or.inl rfl) (Or.inl rfl)
              (by simpa [hSwapZero, hA1] using hSecondMax) (by simpa [hA2, hSwapThree] using hmi)
           rw [key 0 2 (Or.inl rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, maxWronsk_swapHalves] at h; exact h)
        | (have h := wronsk_val_eq_max_of_maximal D v δ hne' e' hComboNe hR (i := 0) (j := 3) (Or.inl rfl) (Or.inr rfl)
              (by simpa [hSwapZero, hA1] using hSecondMax) (by simpa [hA2, hSwapThree] using hmi)
           rw [key 0 3 (Or.inl rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, maxWronsk_swapHalves] at h; exact h)
        | (have h := wronsk_val_eq_max_of_maximal D v δ hne' e' hComboNe hR (i := 1) (j := 2) (Or.inr rfl) (Or.inl rfl)
              (by simpa [hSwapZero, hA1] using hSecondMax) (by simpa [hA2, hSwapThree] using hmi)
           rw [key 1 2 (Or.inr rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, maxWronsk_swapHalves] at h; exact h)
        | (have h := wronsk_val_eq_max_of_maximal D v δ hne' e' hComboNe hR (i := 1) (j := 3) (Or.inr rfl) (Or.inr rfl)
              (by simpa [hSwapZero, hA1] using hSecondMax) (by simpa [hA2, hSwapThree] using hmi)
           rw [key 1 3 (Or.inr rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, maxWronsk_swapHalves] at h; exact h)
    refine ⟨tr, ?_, ?_⟩
    ·
      have hMaxZeroOne : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (swapPairs3 b i') = max (v (swapPairs3 b 0)) (v (swapPairs3 b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [hSwapZero, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [hSwapZero, hA1] using h.symm⟩
      have hMaxTwoThree : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (swapPairs3 b j') = max (v (swapPairs3 b 2)) (v (swapPairs3 b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, hSwapThree] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, hSwapThree] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := hMaxZeroOne
      obtain ⟨j', hj', h2⟩ := hMaxTwoThree
      have hWronskBound2 := (strict_wronsk_bounds_off_max D v δ hne' e' hComboNe hR hi' hj' h1 h2).2
      rw [h1, h2, maxWronsk_swapHalves, wronskPair_swapHalves] at hWronskBound2
      simpa [hSwapZero, hA1, hA2, hSwapThree] using hWronskBound2
    · have hMaxZeroOne : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (swapPairs3 b i') = max (v (swapPairs3 b 0)) (v (swapPairs3 b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [hSwapZero, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [hSwapZero, hA1] using h.symm⟩
      have hMaxTwoThree : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (swapPairs3 b j') = max (v (swapPairs3 b 2)) (v (swapPairs3 b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, hSwapThree] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, hSwapThree] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := hMaxZeroOne
      obtain ⟨j', hj', h2⟩ := hMaxTwoThree
      have hStrictFirst := (strict_wronsk_bounds_off_max D v δ hne' e' hComboNe hR hi' hj' h1 h2).1 j'
      rw [h1, h2, maxWronsk_swapHalves, wronskPair_swapHalves] at hStrictFirst
      simpa [hSwapZero, hA1, hA2, hSwapThree] using hStrictFirst

end
end ArithmeticCore.GaussNorm
