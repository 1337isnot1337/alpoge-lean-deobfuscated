/- Reading edition
Shows that the product of all four repetition counts is positive and eventually bounded
above by an explicit power of x.
-/

module
public import P.Zeta.I.IterationParametersAndErrorTerms

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7

theorem total_multiplicity_bounds : ∀ (C cp ϑ A₁ a : ℝ), ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), IterationInputBounds C cp ϑ A₁ a x η n m L side →
    1 ≤ firstScaleCeilPower a x * inverseErrorCeilSquare A₁ x * thirdScaleCeilPower C A₁ a x * combinedScaleCeilSquare C A₁ a x ∧
      ((firstScaleCeilPower a x * inverseErrorCeilSquare A₁ x * thirdScaleCeilPower C A₁ a x * combinedScaleCeilSquare C A₁ a x : ℕ) : ℝ) ≤ x ^ totalScaleExponent C A₁ a := by
  intro C cp ϑ A₁ a
  refine ⟨2, ?_⟩
  intro x hx η n m L side h
  have hC : 1 ≤ C := h.oneLeC
  have hA : 20 ≤ A₁ := h.twentyLeAOne
  have hxpos : 0 < x := by linarith
  have hx0 : 0 ≤ x := hxpos.le
  have hx1 : 1 ≤ x := by linarith
  set b := baseExponent5 a with hbDef2
  set K := scaleExponent4 C A₁ with hKDef7
  have hb : 6 ≤ b := by
    simp only [hbDef2, baseExponent5]
    linarith [le_max_right a 4]
  have hThirtyLeK : 30 ≤ K := by
    simp only [hKDef7, scaleExponent4]
    omega
  have hKr : (30 : ℝ) ≤ K := by exact_mod_cast hThirtyLeK
  set s := C * b * (K : ℝ) ^ 3 with hsDef2
  have hKCubeLower : (27000 : ℝ) ≤ (K : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 30) hKr 3
    norm_num at this
    linarith
  have hKSqLeCube : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hBLeKCube : 25 * b ≤ b * (K : ℝ) ^ 3 := by nlinarith
  have hs1 : b * 25 ≤ s := by
    have : b * (K : ℝ) ^ 3 ≤ C * (b * (K : ℝ) ^ 3) := le_mul_of_one_le_left (by positivity) hC
    rw [hsDef2]
    nlinarith
  have hBKKCLe : b * K * K * C ≤ s := by
    calc b * K * K * C = (C * b) * (K : ℝ) ^ 2 := by ring
      _ ≤ (C * b) * (K : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hKSqLeCube (by positivity)
      _ = s := by rw [hsDef2]
  have hs0 : 0 ≤ s := by rw [hsDef2]; positivity
  set w := x ^ s with hwInv
  have hw1 : 1 ≤ w := Real.one_le_rpow hx1 hs0
  have hw0 : 0 ≤ w := by linarith
  set v := (x ^ A₁) ^ 2 with hvDef2
  have hv1 : 1 ≤ v := one_le_pow₀ (Real.one_le_rpow hx1 (by linarith))
  have hVNonneg : 0 ≤ v := by linarith
  have e1 : xFirst2 a x ^ 25 = x ^ (b * ((25 : ℕ) : ℝ)) := by
    simp only [xFirst2, ← hbDef2]
    rw [Real.rpow_mul_natCast hx0]
  have hFirstEq : xThird3 C A₁ a x = x ^ (b * (K : ℝ) * (K : ℝ)) := by
    simp only [xThird3, xSecond3, xFirst2, ← hbDef2, ← hKDef7]
    rw [Real.rpow_mul_natCast hx0, Real.rpow_mul_natCast hx0]
  have hSecondEq : xFinal2 C A₁ a x = x ^ (b * (K : ℝ) * (K : ℝ) * ((30 * K : ℕ) : ℝ)) := by
    rw [show xFinal2 C A₁ a x = xThird3 C A₁ a x ^ (30 * K) from rfl, hFirstEq, ← Real.rpow_mul_natCast hx0]
  have hFirstPos : 0 < xThird3 C A₁ a x := by rw [hFirstEq]; exact Real.rpow_pos_of_pos hxpos _
  have hSecondPos : 0 < xFinal2 C A₁ a x := by rw [hSecondEq]; exact Real.rpow_pos_of_pos hxpos _
  have hScalePowC : xThird3 C A₁ a x ^ C = x ^ (b * K * K * C) := by rw [hFirstEq, ← Real.rpow_mul hx0]
  have hScalePowTwentyFiveC : xThird3 C A₁ a x ^ (25 * C) = x ^ (b * K * K * C * ((25 : ℕ) : ℝ)) := by
    rw [hFirstEq, ← Real.rpow_mul hx0]
    congr 1
    push_cast
    ring
  have hAuxPowEqThirty : xFinal2 C A₁ a x ^ C = w ^ 30 := by
    rw [hSecondEq, ← Real.rpow_mul hx0, hwInv, ← Real.rpow_mul_natCast hx0]
    congr 1
    rw [hsDef2]
    push_cast
    ring
  have h3C : xThird3 C A₁ a x ^ C ≤ w := by
    rw [hScalePowC, hwInv]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hBKKCLe
  have hScalePowNonneg : 0 ≤ xThird3 C A₁ a x ^ C := Real.rpow_nonneg hFirstPos.le _
  have hFormulaLe : (firstScaleCeilPower a x : ℝ) ≤ 2 * w := by
    have hy0 : 0 ≤ xFirst2 a x ^ 25 := by rw [e1]; positivity
    have hc := Nat.ceil_lt_add_one hy0
    have hy : xFirst2 a x ^ 25 ≤ w := by
      rw [e1, hwInv]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    simp only [firstScaleCeilPower]
    linarith
  have hAckermannLe : (inverseErrorCeilSquare A₁ x : ℝ) ≤ 2 * v := by
    have e : (x ^ (-A₁))⁻¹ ^ 2 = v := by rw [hvDef2, Real.rpow_neg hx0, inv_inv]
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (x ^ (-A₁))⁻¹ ^ 2 by positivity)
    simp only [inverseErrorCeilSquare]
    rw [e] at hc ⊢
    linarith
  have hn1 : (thirdScaleCeilPower C A₁ a x : ℝ) ≤ 2 * w ^ 25 := by
    have hy0 : 0 ≤ xThird3 C A₁ a x ^ (25 * C) := Real.rpow_nonneg hFirstPos.le _
    have hc := Nat.ceil_lt_add_one hy0
    have hy : xThird3 C A₁ a x ^ (25 * C) ≤ w ^ 25 := by
      rw [hScalePowTwentyFiveC, hwInv, ← Real.rpow_mul_natCast hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; nlinarith)
    have hOneLeWPow : 1 ≤ w ^ 25 := one_le_pow₀ hw1
    simp only [thirdScaleCeilPower]
    linarith
  have hCastNonneg : (0 : ℝ) ≤ thirdScaleCeilPower C A₁ a x := Nat.cast_nonneg _
  have hn2 : (combinedScaleCeilSquare C A₁ a x : ℝ) ≤ 442 * w ^ 60 := by
    have hB0 : 0 ≤ 10 * (xThird3 C A₁ a x ^ C * thirdScaleCeilPower C A₁ a x) + xFinal2 C A₁ a x ^ C := by
      have := Real.rpow_nonneg hSecondPos.le C
      positivity
    have hB : 10 * (xThird3 C A₁ a x ^ C * thirdScaleCeilPower C A₁ a x) + xFinal2 C A₁ a x ^ C ≤ 21 * w ^ 30 := by
      have h1 : xThird3 C A₁ a x ^ C * thirdScaleCeilPower C A₁ a x ≤ w * (2 * w ^ 25) := mul_le_mul h3C hn1 hCastNonneg hw0
      have h2 : w ^ 26 ≤ w ^ 30 := pow_le_pow_right₀ hw1 (by norm_num)
      have e : w * (2 * w ^ 25) = 2 * w ^ 26 := by ring
      rw [hAuxPowEqThirty]
      linarith
    have hsq : (10 * (xThird3 C A₁ a x ^ C * thirdScaleCeilPower C A₁ a x) + xFinal2 C A₁ a x ^ C) ^ 2 ≤ 441 * w ^ 60 := by
      calc (10 * (xThird3 C A₁ a x ^ C * thirdScaleCeilPower C A₁ a x) + xFinal2 C A₁ a x ^ C) ^ 2 ≤ (21 * w ^ 30) ^ 2 :=
            pow_le_pow_left₀ hB0 hB 2
        _ = 441 * w ^ 60 := by ring
    have hc := Nat.ceil_lt_add_one (sq_nonneg (10 * (xThird3 C A₁ a x ^ C * thirdScaleCeilPower C A₁ a x) + xFinal2 C A₁ a x ^ C))
    have hWPowGeOne : 1 ≤ w ^ 60 := one_le_pow₀ hw1
    simp only [combinedScaleCeilSquare]
    linarith
  have hpos : ∀ y : ℝ, 0 < y → 0 < ⌈y⌉₊ := fun y hy => Nat.ceil_pos.2 hy
  refine ⟨?_, ?_⟩
  · have p0 : 0 < firstScaleCeilPower a x := hpos _ (by rw [e1]; exact Real.rpow_pos_of_pos hxpos _)
    have p1 : 0 < inverseErrorCeilSquare A₁ x := hpos _ (by have := Real.rpow_pos_of_pos hxpos (-A₁); positivity)
    have p2 : 0 < thirdScaleCeilPower C A₁ a x := hpos _ (Real.rpow_pos_of_pos hFirstPos _)
    have hPos : 0 < combinedScaleCeilSquare C A₁ a x := hpos _ (by
      have := Real.rpow_pos_of_pos hSecondPos C
      have := Real.rpow_nonneg hFirstPos.le C
      positivity)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p0 p1) p2) hPos
  · have hXPowEq : x ^ totalScaleExponent C A₁ a = w ^ 200 * v * x ^ 20 := by
      have e : totalScaleExponent C A₁ a = s * ((200 : ℕ) : ℝ) + A₁ * ((2 : ℕ) : ℝ) + 1 * ((20 : ℕ) : ℝ) := by
        simp only [totalScaleExponent, ← hbDef2, ← hKDef7]
        rw [hsDef2]
        push_cast
        ring
      rw [e, Real.rpow_add hxpos, Real.rpow_add hxpos, Real.rpow_mul_natCast hx0, Real.rpow_mul_natCast hx0,
        Real.rpow_mul_natCast hx0, Real.rpow_one]
    have hFormulaNonneg : (0 : ℝ) ≤ firstScaleCeilPower a x := Nat.cast_nonneg _
    have hAckermannNonneg : (0 : ℝ) ≤ inverseErrorCeilSquare A₁ x := Nat.cast_nonneg _
    have hCastNonneg2 : (0 : ℝ) ≤ combinedScaleCeilSquare C A₁ a x := Nat.cast_nonneg _
    push_cast
    calc (firstScaleCeilPower a x : ℝ) * inverseErrorCeilSquare A₁ x * thirdScaleCeilPower C A₁ a x * combinedScaleCeilSquare C A₁ a x
        ≤ (2 * w) * (2 * v) * (2 * w ^ 25) * (442 * w ^ 60) := by
          apply mul_le_mul _ hn2 hCastNonneg2 (by positivity)
          apply mul_le_mul _ hn1 hCastNonneg (by positivity)
          exact mul_le_mul hFormulaLe hAckermannLe hAckermannNonneg (by positivity)
      _ = 3536 * w ^ 86 * v := by ring
      _ ≤ x ^ 20 * w ^ 200 * v := by
          have h1 : w ^ 86 ≤ w ^ 200 := pow_le_pow_right₀ hw1 (by norm_num)
          have h2 : (3536 : ℝ) ≤ x ^ 20 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 20)
          exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity)) hVNonneg
      _ = x ^ totalScaleExponent C A₁ a := by rw [hXPowEq]; ring

end ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7
