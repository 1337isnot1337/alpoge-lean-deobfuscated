/- Reading edition
Combines derivative bounds, cofactor estimates and dyadic counting for integer points near
the curve u = a·v^{2/3} into an explicit count of order N^{10/11}.
-/

module
public import P.Arithmetic.C.CuspRegionPointEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2.CuspRegionCount
open MvPolynomial
open scoped Polynomial

theorem cusp_region_count_le_ten_elevenths_pow {f H G : BinaryPolynomial2} {cs : ℚ} {C0 baseConst12 a κ c1 e1 sectorConst widthConst lowerThreshold3 N B : ℝ}
    (hCGeOne2 : 1 ≤ C0) (hκ : 0 < κ) (hKappaLt2 : κ < a / 2) (hc1 : 1 ≤ c1) (he1 : 0 < e1) (hRolle : 0 ≤ baseConst12)
    (hcs : cs ≠ 0) (hWPos15 : 0 < widthConst) (hEpsLeHalfA : sectorConst ≤ a / 2) (hEpsLeInv : sectorConst ≤ 1 / (2 * (a + κ)))
    (hEpsLeHalf : sectorConst ≤ 1 / 2)
    (hDerivBound14 : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * budget z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i *
        (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|)
    (hSector : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)|)
    (hSector2 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)|)
    (hChain10 : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[2] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
      (T.card : ℝ) ≤ baseConst12 * (1 + (N / L) ^ (1 / 2 : ℝ)))
    (hfv : pderiv 1 f = C cs * G)
    (hW : ∀ Y : ℝ, lowerThreshold3 ≤ Y → ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
      (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ widthConst * Y ^ (1 / 6 : ℝ)) →
      (∀ i, sectorConst * Y ≤ (z i).1 ∧ sectorConst * (z i).1 ≤ Y ∧ sectorConst * Y ^ (3 / 2 : ℝ) ≤ (z i).2 ∧
        sectorConst * (z i).2 ≤ Y ^ (3 / 2 : ℝ)) →
      ∃ i, Y ^ (9 / 4 : ℝ) < |(val G (z i) : ℝ)|)
    (hN : 1 ≤ N) (hB : 1 ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, (|(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤
        κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧ c1 < z.2) ∧
      val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧ B ≤ z.2 ∧ z.2 ≤ 2 * B) :
    (T.card : ℝ) ≤ baseConst12 * (1 + (1 / e1) ^ (1 / 2 : ℝ)) *
      (2 * (a + κ) * max (max lowerThreshold3 1)
          ((C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)|) ^ 8) +
        2 * (2 * (a + κ) / widthConst + 1) *
          (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (10 / 11 : ℝ)) *
      N ^ (10 / 11 : ℝ) := by
  classical
  set growthConstant := C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)| with hKG
  set yThreshold := max (max lowerThreshold3 1) (growthConstant ^ 8) with hThresholdDef2
  set isPrimrecApproximation := 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) with hDef23
  set fibreConstant := baseConst12 * (1 + (1 / e1) ^ (1 / 2 : ℝ)) with hKf
  have ha : 0 < a := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hNNonneg : 0 ≤ N := by linarith
  set Y := B ^ (2 / 3 : ℝ) with hYDef
  have hOneLeY : 1 ≤ Y := Real.one_le_rpow hB (by norm_num)
  have hYPos : 0 < Y := by linarith
  have hBEqYPow : B = Y ^ (3 / 2 : ℝ) := by rw [hYDef, ← Real.rpow_mul hB0]; norm_num
  have hYLeB : Y ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (2 / 3 : ℝ) ≤ 1)
  clear_value growthConstant yThreshold isPrimrecApproximation fibreConstant Y
  have hFstBounds : ∀ z ∈ T, a / 2 * Y ≤ z.1 ∧ (z.1 : ℝ) ≤ 2 * (a + κ) * Y := fun z hz =>
    cusp_region_coordinate_bounds hκ hKappaLt2 hOneLeY (hT z hz).1.1 (by rw [← hBEqYPow]; exact (hT z hz).2.2.2.1)
      (by rw [← hBEqYPow]; exact (hT z hz).2.2.2.2)
  have hFstUpperNonneg : 0 ≤ 2 * (a + κ) * Y := by positivity
  have hU : ((T.image Prod.fst).card : ℝ) ≤ 2 * (a + κ) * Y := by
    apply card_pos_int_finset_le _ _ hFstUpperNonneg
    intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    have h := hFstBounds z hz
    refine ⟨?_, h.2⟩
    have h0 : (0 : ℝ) < z.1 := lt_of_lt_of_le (by positivity) h.1
    have hFstPos : (0 : ℤ) < z.1 := by exact_mod_cast h0
    omega
  have hFibreCardLe : ∀ u₀, ((T.filter (fun z => z.1 = u₀)).card : ℝ) ≤
      baseConst12 * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) := fun u₀ =>
    fiber_card_le_of_second_derivative hκ hKappaLt2 he1 hB hNNonneg hChain10 hSector2 T
      (fun z hz => ⟨(hT z hz).1.1, (hT z hz).1.2, (hT z hz).2.2.1, (hT z hz).2.2.2.1⟩) u₀
  have hCardByFibres := card_le_image_fst_mul_fiber_bound T _ hFibreCardLe
  have hKfNonneg : 0 ≤ fibreConstant := by rw [hKf]; positivity
  have hConstantNonneg : 0 ≤ isPrimrecApproximation := by rw [hDef23]; positivity
  have hOneLeNPow : 1 ≤ N ^ (10 / 11 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have hThresholdOne : 1 ≤ yThreshold := by rw [hThresholdDef2]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hS0 : 0 ≤ 2 * (2 * (a + κ) / widthConst + 1) * (isPrimrecApproximation / e1) ^ (10 / 11 : ℝ) := by positivity
  by_cases hA : Y ^ (11 / 10 : ℝ) ≤ N
  · have hYLeNPow : Y ≤ N ^ (10 / 11 : ℝ) := by
      calc Y = (Y ^ (11 / 10 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul hYPos.le]; norm_num
        _ ≤ N ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) hA (by norm_num)
    have hsq : (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ) = (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B := by
      rw [show N / (e1 * B ^ 2) = (1 / e1) * N / B ^ 2 by field_simp,
        Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hNNonneg]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]; norm_num
    have hSqrtNLe : N ^ (1 / 2 : ℝ) ≤ N ^ (10 / 11 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    have hYB' : Y / B ≤ 1 := div_le_one_of_le₀ hYLeB hB0
    rw [hsq] at hCardByFibres
    calc (T.card : ℝ) ≤ _ := hCardByFibres
      _ ≤ (2 * (a + κ) * Y) * (baseConst12 * (1 + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) / B)) := by
          gcongr
      _ = 2 * (a + κ) * baseConst12 * (Y + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (1 / 2 : ℝ) * (Y / B)) := by ring
      _ ≤ 2 * (a + κ) * baseConst12 *
          (N ^ (10 / 11 : ℝ) + (1 / e1) ^ (1 / 2 : ℝ) * N ^ (10 / 11 : ℝ) * 1) := by
          gcongr
      _ = 2 * (a + κ) * fibreConstant * N ^ (10 / 11 : ℝ) := by rw [hKf]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith only [mul_le_mul_of_nonneg_left hThresholdOne (by positivity : 0 ≤ 2 * (a + κ) * fibreConstant),
            mul_nonneg hKfNonneg hS0]
  · rw [not_le] at hA
    have hNB : N ≤ B ^ 2 := by
      have h1 : Y ^ (11 / 10 : ℝ) ≤ Y ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hOneLeY (by norm_num)
      rw [← hBEqYPow] at h1
      linarith only [hA, h1, mul_le_mul_of_nonneg_left hB hB0]
    have hq : N / (e1 * B ^ 2) ≤ 1 / e1 := by
      rw [div_le_div_iff₀ (by positivity) he1]
      linarith only [mul_le_mul_of_nonneg_right hNB he1.le]
    have hq' := Real.rpow_le_rpow (by positivity) hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hKfBound : baseConst12 * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) ≤ fibreConstant := by
      rw [hKf]
      exact mul_le_mul_of_nonneg_left (by linarith) hRolle
    have hCardLeImageMulFibre : (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * fibreConstant :=
      hCardByFibres.trans (mul_le_mul_of_nonneg_left hKfBound (Nat.cast_nonneg _))
    by_cases hYLarge : yThreshold ≤ Y
    · rcases T.eq_empty_or_nonempty with hTEmpty | ⟨z0, hZMem16⟩
      · rw [hTEmpty, Finset.card_empty, Nat.cast_zero]
        have h0 : 0 ≤ 2 * (a + κ) * yThreshold := mul_nonneg (by positivity) (by linarith only [hThresholdOne])
        exact mul_nonneg (mul_nonneg hKfNonneg (by linarith only [h0, hS0])) (by positivity)
      have hz := hT z0 hZMem16
      have hlb := val_lower_bound_in_cusp_region hκ hKappaLt2 hc1 hDerivBound14 hSector z0 hz.1.1 hz.1.2 hz.2.1
      rw [← hDef23] at hlb
      have hYLowerPowerLe : Y ^ (19 / 20 : ℝ) ≤ isPrimrecApproximation / e1 * N := by
        have h1 : Y ^ (19 / 20 : ℝ) = B ^ (19 / 30 : ℝ) := by
          rw [hYDef, ← Real.rpow_mul hB0]; norm_num
        have h2 : B ^ (19 / 30 : ℝ) ≤ (z0.2 : ℝ) ^ (19 / 30 : ℝ) :=
          Real.rpow_le_rpow hB0 hz.2.2.2.1 (by norm_num)
        have h3 := mul_le_mul_of_nonneg_left hz.2.2.1 hConstantNonneg
        rw [h1, div_mul_eq_mul_div, le_div_iff₀ he1]
        linarith only [mul_le_mul_of_nonneg_left h2 he1.le, hlb, h3]
      have hYFiveSixthsLe : Y ^ (5 / 6 : ℝ) ≤ (isPrimrecApproximation / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ) := by
        calc Y ^ (5 / 6 : ℝ) ≤ Y ^ (19 / 22 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hOneLeY (by norm_num)
          _ = (Y ^ (19 / 20 : ℝ)) ^ (10 / 11 : ℝ) := by rw [← Real.rpow_mul hYPos.le]; norm_num
          _ ≤ (isPrimrecApproximation / e1 * N) ^ (10 / 11 : ℝ) := Real.rpow_le_rpow (by positivity) hYLowerPowerLe (by norm_num)
          _ = _ := Real.mul_rpow (by positivity) hNNonneg
      have hLiftBoundLeY : lowerThreshold3 ≤ Y := by
        have : lowerThreshold3 ≤ yThreshold := by rw [hThresholdDef2]; exact le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have hPowEightLeY : growthConstant ^ 8 ≤ Y := by
        have : growthConstant ^ 8 ≤ yThreshold := by rw [hThresholdDef2]; exact le_max_right _ _
        linarith
      have hWp : 0 < widthConst * Y ^ (1 / 6 : ℝ) := by positivity
      have hCoordinateBounds : ∀ z ∈ T, sectorConst * Y ≤ z.1 ∧ sectorConst * z.1 ≤ Y ∧ sectorConst * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧
          sectorConst * z.2 ≤ Y ^ (3 / 2 : ℝ) := by
        intro z hz
        obtain ⟨hu1, hu2⟩ := hFstBounds z hz
        have hv1 := (hT z hz).2.2.2.1
        have hPointCondition := (hT z hz).2.2.2.2
        rw [← hBEqYPow]
        have hu0 : 0 ≤ (z.1 : ℝ) := le_trans (by positivity) hu1
        have hSndNonneg : 0 ≤ (z.2 : ℝ) := by linarith only [hv1, hB0]
        refine ⟨?_, ?_, ?_, ?_⟩
        · linarith only [mul_le_mul_of_nonneg_right hEpsLeHalfA hYPos.le, hu1]
        · have h1 := mul_le_mul_of_nonneg_right hEpsLeInv hu0
          have h2 : 1 / (2 * (a + κ)) * (z.1 : ℝ) ≤ Y := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith only [hu2]
          linarith only [h1, h2]
        · linarith only [mul_le_mul_of_nonneg_right hEpsLeHalf hB0, hB0, hv1]
        · linarith only [mul_le_mul_of_nonneg_right hEpsLeHalf hSndNonneg, hPointCondition]
      have hPointCountBound := card_first_coords_le_of_triple_rule T
        (fun z => sectorConst * Y ≤ z.1 ∧ sectorConst * z.1 ≤ Y ∧
          sectorConst * Y ^ (3 / 2 : ℝ) ≤ z.2 ∧ sectorConst * z.2 ≤ Y ^ (3 / 2 : ℝ))
        (fun z => Y ^ (9 / 4 : ℝ) < |(val G z : ℝ)|) (2 * (a + κ) * Y)
        (widthConst * Y ^ (1 / 6 : ℝ)) hWp hFstUpperNonneg
        (fun z hz => ⟨le_trans (by positivity) (hFstBounds z hz).1, (hFstBounds z hz).2⟩)
        (fun z hz => ⟨hCoordinateBounds z hz, not_lt.2 (cofactor_val_le_rpow hcs hCGeOne2 hκ hKappaLt2 hOneLeY hfv hDerivBound14 z (hT z hz).1.1
          (hT z hz).2.1 (hT z hz).2.2.1 (by rw [← hBEqYPow]; exact (hT z hz).2.2.2.1)
          (by rw [← hBEqYPow]; exact (hT z hz).2.2.2.2) hA.le (by rw [← hKG]; exact hPowEightLeY))⟩)
        (hW Y hLiftBoundLeY)
      have hYPowProduct : Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ) = Y := by rw [← Real.rpow_add hYPos]; norm_num
      have hScaledYDivEq : 2 * (a + κ) * Y / (widthConst * Y ^ (1 / 6 : ℝ)) =
          2 * (a + κ) / widthConst * Y ^ (5 / 6 : ℝ) := by
        rw [div_eq_iff hWp.ne']
        calc 2 * (a + κ) * Y = 2 * (a + κ) * (Y ^ (5 / 6 : ℝ) * Y ^ (1 / 6 : ℝ)) := by rw [hYPowProduct]
          _ = _ := by field_simp
      have hOneLeYPow : 1 ≤ Y ^ (5 / 6 : ℝ) := Real.one_le_rpow hOneLeY (by norm_num)
      rw [hScaledYDivEq] at hPointCountBound
      have hFstCardLe : ((T.image Prod.fst).card : ℝ) ≤ 2 * (2 * (a + κ) / widthConst + 1) * Y ^ (5 / 6 : ℝ) := by
        linarith only [hPointCountBound, hOneLeYPow]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * fibreConstant := hCardLeImageMulFibre
        _ ≤ (2 * (2 * (a + κ) / widthConst + 1) * Y ^ (5 / 6 : ℝ)) * fibreConstant := by gcongr
        _ ≤ (2 * (2 * (a + κ) / widthConst + 1) *
            ((isPrimrecApproximation / e1) ^ (10 / 11 : ℝ) * N ^ (10 / 11 : ℝ))) * fibreConstant := by
            gcongr
        _ = fibreConstant * (2 * (2 * (a + κ) / widthConst + 1) * (isPrimrecApproximation / e1) ^ (10 / 11 : ℝ)) *
            N ^ (10 / 11 : ℝ) := by ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith only [mul_nonneg hKfNonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (a + κ))
              (by linarith only [hThresholdOne] : (0 : ℝ) ≤ yThreshold))]
    · rw [not_le] at hYLarge
      have h1 : 2 * (a + κ) * yThreshold * fibreConstant ≤
          fibreConstant * (2 * (a + κ) * yThreshold + 2 * (2 * (a + κ) / widthConst + 1) * (isPrimrecApproximation / e1) ^ (10 / 11 : ℝ)) := by
        linarith only [mul_nonneg hKfNonneg hS0]
      calc (T.card : ℝ) ≤ ((T.image Prod.fst).card : ℝ) * fibreConstant := hCardLeImageMulFibre
        _ ≤ 2 * (a + κ) * Y * fibreConstant := by gcongr
        _ ≤ 2 * (a + κ) * yThreshold * fibreConstant := by gcongr
        _ ≤ _ := h1.trans (le_mul_of_one_le_right (by positivity) hOneLeNPow)

end ArithmeticCore.Deduction2.BinaryValues2.CuspRegionCount
