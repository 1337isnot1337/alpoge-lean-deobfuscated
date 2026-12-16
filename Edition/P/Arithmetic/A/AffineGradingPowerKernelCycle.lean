/- Reading edition
Computes powers of the grading 2^(−q) as powers of one half, and proves the kernel cycle
statement for twisted coordinate blocks.
-/

import P.Arithmetic.P.PlaceOrdersAndZeroCriteria
import P.Arithmetic.O.OrderedValuationComparison
import P.Arithmetic.D.DirectionalValuationGrowthAssembly
import P.Arithmetic.W.WronskPairAndDeterminantSymmetries

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem affineGrading_pow (q : ℝ) (n m : ℕ) (h : q * n = m) : twoPowNeg q ^ n = (1 / 2) ^ m := by
  rw [twoPowNeg, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]

theorem kernelCycle_holds : Statement2.SupportPointFromFlatComplex := by
  intro K F _ _ _ _ _ _ D a ζ B C X L i h2 hζ hD hC hS hM hB hCore6 hN hR hCBound hkSqMul hFAux hcyc
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hZetaPow : (algebraMap K F ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have hNormZeta : ‖ζ‖ = 1 := by
    have e := congrArg norm hζ
    rw [norm_pow, norm_neg, norm_one] at e
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by norm_num)).1 e
  have z0 : ζ ≠ 0 := fun z => by rw [z, norm_zero] at hNormZeta; exact zero_ne_one hNormZeta
  obtain ⟨p, q, ε, p0, q0, ε0, hPNeQ, e0, e1, hBThreeEq⟩ : ∃ (p q : Fin 4) (ε : K), p ≠ 0 ∧ q ≠ 0 ∧ ε ≠ 0 ∧
      ‖ε‖ = 1 ∧ OcticBounds.reorderCoordinates (algebraMap K F ζ) i a 0 = a 0 ∧
      OcticBounds.reorderCoordinates (algebraMap K F ζ) i a 1 = algebraMap K F ε * a p ∧
      OcticBounds.reorderCoordinates (algebraMap K F ζ) i a 3 = algebraMap K F ε * a q := by
    fin_cases i
    · exact ⟨1, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [OcticBounds.reorderCoordinates], by simp [OcticBounds.reorderCoordinates]⟩
    · exact ⟨2, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [OcticBounds.reorderCoordinates], by simp [OcticBounds.reorderCoordinates]⟩
    · exact ⟨3, 1, ζ, by decide, by decide, z0, hNormZeta, rfl, by simp [OcticBounds.reorderCoordinates], by simp [OcticBounds.reorderCoordinates]⟩
  set b := OcticBounds.reorderCoordinates (algebraMap K F ζ) i a with hb
  have hOctic : OcticBounds.NondegenerateSolution D b := by
    have h := (hCBound K F D (C.S C.root).projectedUnitValuation (C.S C.root).δ0 a (algebraMap K F ζ) (by simpa using (C.S C.root).small)
      (C.S C.root).generatorPencil2 hZetaPow hS (i, false)).1
    simpa [OcticBounds.selectedColumn, OcticBounds.homogeneous_vanish_of_generic] using h
  have hANe : ∀ j, a j ≠ 0 := hS.ne
  have hMapEpsNeZero : algebraMap K F ε ≠ 0 := (map_ne_zero _).2 ε0
  have hBRatio : b 1 / b 3 = a p * (a q)⁻¹ := by rw [e1, hBThreeEq, mul_div_mul_left _ _ hMapEpsNeZero, div_eq_mul_inv]
  obtain ⟨u, hu, hu0⟩ := PlaceOrders.exists_place_zero_of_wronsk_ne_zero hD (hOctic.ne 3) (hOctic.exists_nondegenerate_index 0 3 (by decide))
  have hValANe : ∀ (v : Valuation F Γ) j, v (a j) ≠ 0 := fun v j => (Valuation.ne_zero_iff v).2 (hANe j)
  have hUnitEps : u (algebraMap K F ε) = 1 := PlaceOrders.place_const_eq_one6 hu ε0
  have huZeroLtQ : u (a 0) < u (a q) := by
    have h := mul_lt_mul_right_of_ne_zero2 hu0 ((Valuation.ne_zero_iff u).2 (hOctic.ne 3))
    rw [← map_mul, div_mul_cancel₀ _ (hOctic.ne 3), one_mul, e0, hBThreeEq, map_mul, hUnitEps, one_mul] at h
    exact h
  have hq : u (a q) = maxCoordValuation u a := (max_eq_right huZeroLtQ.le).symm.trans (hM u hu 0 q q0.symm)
  have hp : u (a p) = maxCoordValuation u a := by
    have h := hM u hu 0 p p0.symm
    rcases le_total (u (a 0)) (u (a p)) with z | z
    · rwa [max_eq_right z] at h
    · rw [max_eq_left z] at h; exact absurd (h.trans hq.symm) huZeroLtQ.ne
  have huRatioOne : u (a p * (a q)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, hp, ← hq, mul_inv_cancel₀ (hValANe u q)]
  have huZeroLtP : u (a 0) < u (a p) := hp ▸ hq ▸ huZeroLtQ
  have hRatioGtOne : ∀ j, u (a 0) < u (a j) → 1 < u (a j * (a 0)⁻¹) := fun j h => by
    have := mul_lt_mul_right_of_ne_zero2 h (inv_ne_zero (hValANe u 0))
    rwa [mul_inv_cancel₀ (hValANe u 0), ← map_inv₀, ← map_mul] at this
  obtain ⟨c, huc⟩ := PlaceOrders.exists_const_sub_lt_one_of_nontrivial_place hC hu (div_ne_zero (hOctic.ne 0) (hOctic.ne 3)) hu0 huRatioOne.le
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, huRatioOne] at huc
    exact lt_irrefl _ huc
  have hAMem : ∀ j, a j ∈ B := fun j => hB ⟨j, j, Or.inl rfl⟩
  obtain ⟨x, d, hMarks⟩ := hCore6.marks u hu (by
    rcases lt_or_ge (u (a 0)) 1 with z | z
    · exact ⟨a 0, hAMem 0, (PlaceOrders.order_pos_of_val_lt_one hu (hANe 0) z).ne'⟩
    · exact ⟨a q, hAMem q, (PlaceOrders.order_neg_of_one_lt_val hu (hANe q) (z.trans_lt huZeroLtQ)).ne⟩)
  set w := (C.S x).w d with hw
  have ha : ∀ j, a j ∈ OcticBounds.comparisonList D ((C.S x).δ d) a (algebraMap K F ζ) := fun j => by
    first
    | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨j, rfl⟩)))
    | simp [OcticBounds.comparisonList]
  have mem : ∀ j k, a j * (a k)⁻¹ ∈ OcticBounds.pairing_radical_bound D ((C.S x).δ d) a (algebraMap K F ζ) := fun j k =>
    PlaceOrders.ratio_mem_closure (by norm_num) (ha j) (ha k)
  have hValRatio : w (a p * (a q)⁻¹) = w (algebraMap K F c) := (hMarks.1 _ (mem p q)).2 c c0 huc
  have signedEncodedMonomial : ∀ j, u (a 0) < u (a j) → w (a 0) < w (a j) := fun j h => by
    have h1 : 1 < w (a j * (a 0)⁻¹) := lt_of_not_ge fun z => (not_le.2 (hRatioGtOne j h)) ((hMarks.1 _ (mem j 0)).1 z)
    have := mul_lt_mul_right_of_ne_zero2 h1 (hValANe w 0)
    rwa [one_mul, map_mul, map_inv₀, inv_mul_cancel_right₀ (hValANe w 0)] at this
  have hwEpsOne : w (algebraMap K F ε) = 1 := by
    rw [hw, dirValuation_eq_base_of_order_zero (C.S x) d ((C.S x).const d ε)]
    refine le_antisymm ?_ ?_
    · simpa using ((hN x) ε 1).2 (by rw [hPNeQ, norm_one])
    · simpa using ((hN x) 1 ε).2 (by rw [hPNeQ, norm_one])
  have hB0LtB1 : w (b 0) < w (b 1) := by rw [e0, e1, map_mul, hwEpsOne, one_mul]; exact signedEncodedMonomial p huZeroLtP
  have hB0LtB3 : w (b 0) < w (b 3) := by rw [e0, hBThreeEq, map_mul, hwEpsOne, one_mul]; exact signedEncodedMonomial q huZeroLtQ
  have hWTwoEq : w 2 = (C.S x).projectedUnitValuation 2 := by
    rw [hw]; exact dirValuation_eq_base_of_order_zero (C.S x) d (by have h := (C.S x).const d 2; rwa [map_ofNat] at h)
  have hWTwoLt : w 2 < 1 := by rw [hWTwoEq]; simpa using (C.S x).small
  have hApprox : OcticBounds.AdmissiblePairBounds D w ((C.S x).δ d) b X := ((hFAux x).1.2.2.2 d).1
  have hL : w 2 * OcticBounds.pairNormalizedMinorBound D w b ^ 2 ≤ X := by rw [hWTwoEq, hw, (hFAux x).2.2.1 d]; exact hcyc x
  obtain ⟨f1, f2⟩ := ordered_valuation_comparison hWTwoLt hOctic hB0LtB1 hB0LtB3 hApprox hL
  have hwBThreeNeZero : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hOctic.ne 3)
  have hwBOneEq : w (b 1) = w (algebraMap K F c) * w (b 3) := by
    rw [← hValRatio, e1, hBThreeEq, map_mul, map_mul, map_mul, hwEpsOne, one_mul, one_mul, map_inv₀, inv_mul_cancel_right₀ (hValANe w q)]
  have hValCLt : w (algebraMap K F c) < 1 := lt_of_mul_lt_mul_right2 (by rw [one_mul, ← hwBOneEq]; exact f1)
  have hTwoLeC : w 2 ≤ w (algebraMap K F c) ^ 4 := by
    refine le_of_mul_le_mul_left_ne_zero (c := w (b 3) ^ 4) ?_ (pow_ne_zero 4 hwBThreeNeZero)
    calc w (b 3) ^ 4 * w 2 = w 2 * w (b 3) ^ 4 := mul_comm _ _
      _ ≤ w (b 1) ^ 4 := f2
      _ = w (b 3) ^ 4 * w (algebraMap K F c) ^ 4 := by rw [hwBOneEq, mul_pow, mul_comm]
  have wι : w (algebraMap K F c) = (C.S x).projectedUnitValuation (algebraMap K F c) := by
    rw [hw]; exact dirValuation_eq_base_of_order_zero (C.S x) d ((C.S x).const d c)
  have hNormCLt : ‖c‖ < 1 := by
    by_contra z
    push_neg at z
    have := ((hN x) 1 c).2 (by rwa [norm_one])
    simp only [map_one] at this
    rw [← wι] at this
    exact (lt_irrefl _ (hValCLt.trans_le this))
  have hNormTwoLeCPow : ‖(2 : K)‖ ≤ ‖c ^ 4‖ := ((hN x) 2 (c ^ 4)).1 (by
    rw [map_ofNat, ← hWTwoEq, map_pow, map_pow, ← wι]; exact hTwoLeC)
  rw [h2, norm_pow] at hNormTwoLeCPow
  have exists_split_char : twoPowNeg (1 / 4) ^ 4 = 1 / 2 := by rw [affineGrading_pow (1 / 4) 4 1 (by norm_num), pow_one]
  refine ⟨u, c, hu, hu0, by show u (b 1 / b 3 - algebraMap K F c) < 1; rw [hBRatio]; exact huc, le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg c) (exists_split_char ▸ hNormTwoLeCPow),
    hNormCLt.le⟩

end ArithmeticCore.GaussNorm
