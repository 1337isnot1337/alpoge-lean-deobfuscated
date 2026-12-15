/- Reading edition
Combines a local absolute value criterion with a height bound on auxiliary coordinate data
to show the weighted mass of a locally integral point minus one is at most E divided by
the degree.
-/

module
public import P.Consequences.W.WeierstrassAuxiliarySystemBounds
public import P.Consequences.W.WeightedMassPlaceSumBound

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds

theorem weightedMass_sub_one_le_of_bound (hloc : EllipticLocalEstimates) {F : Type} [Field F] [NumberField F]
    {a b c x y : F} {E : ℝ} (hc : c ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hReduction : y ^ 2 = x ^ 3 + a * x + b)
    (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0) (hx1 : x + 1 ≠ 0) (hy1 : y + 1 ≠ 0)
    (hint : ∀ w : FinitePlace F, w 6 = 1 → w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 →
      w x ≤ 1)
    (hUpper : CorrectedPlaceLogSumBound (curveParamValues a b c) (curvePointValues a x y) (curveDerivationValues a x y) E) :
    weightedPointHeight2 a b x - 1 ≤ E / finrank ℚ F := by
  classical
  have h6 : (6 : F) ≠ 0 := by norm_num
  set S : Finset F := (Finset.univ.image (curveParamValues a b c)).filter (· ≠ 0) with hS4
  have hS : ∀ s ∈ S, s ≠ 0 := fun s hs => (Finset.mem_filter.1 hs).2
  have hMemS : ∀ j, curveParamValues a b c j ≠ 0 → curveParamValues a b c j ∈ S := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩
  have hunit : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) → ∀ j, w (curveParamValues a b c j) ≤ 1 := by
    intro w hw j
    by_cases hj : curveParamValues a b c j = 0
    · rw [hj, map_zero]; exact zero_le_one
    · exact (hw _ (hMemS j hj)).le
  have hGood : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) →
      w 6 = 1 ∧ w a ≤ 1 ∧ w b ≤ 1 ∧ w x ≤ 1 ∧ w (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
    intro w hw
    have hSix2 : w 6 = 1 := by simpa [curveParamValues] using hw _ (hMemS 3 (by simp [curveParamValues]))
    have hCoeffEq7 : w c = 1 := by simpa [curveParamValues] using hw _ (hMemS 2 (by simpa [curveParamValues] using hc))
    have hDisc2 : w (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
      simpa [curveParamValues] using hw _ (hMemS 4 (by simpa [curveParamValues] using hΔ))
    have hFactorEq2 : w a ≤ 1 := by simpa [curveParamValues] using hunit w hw 0
    have hIdentity5 : w b ≤ 1 := by simpa [curveParamValues] using hunit w hw 1
    exact ⟨hSix2, hFactorEq2, hIdentity5, hint w hSix2 hCoeffEq7 hFactorEq2 hIdentity5 hDisc2, hDisc2⟩
  obtain ⟨p, q, hq, hle⟩ := weightedMass_le_placeLogSum hloc S hS hReduction hx hy hdy hGood
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hNonzero : ∀ i, auxRatios a x y i ≠ 0 := by
    intro i; fin_cases i <;> simp [auxRatios, hx, hy, hdy, hx1, hy1, h2, h6]
  have hIndexJ := hUpper (fun v _ => coordinateIndex2 (p v)) (fun w _ => coordinateIndex2 (q w))
    (fun v => by rw [determinant_eq_reciprocal_values]; exact hNonzero _)
    (fun w => by rw [determinant_eq_reciprocal_values]; exact hNonzero _)
  have hfin : ∀ w : FinitePlace F, ¬ ((∀ j, curveParamValues a b c j ≠ 0 → w (curveParamValues a b c j) = 1) ∧
      ∃ _ : Unit, w (curvePointValues a x y (coordinateIndex2 (q w))) ≠ 1) := by
    rintro w ⟨imported_bound_spec, -, hs⟩
    apply hs
    rw [pointValues_comp_index_eq]
    refine hq w fun t ht => ?_
    obtain ⟨htLower, hPos12⟩ := Finset.mem_filter.1 ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 htLower
    exact imported_bound_spec j hPos12
  simp only [hfin, determinant_eq_reciprocal_values, ite_false, sub_zero] at hIndexJ
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  calc weightedPointHeight2 a b x - 1 ≤ _ := hle
    _ ≤ E / finrank ℚ F := by rw [Curves2.normalizedPlaceLogSum]; gcongr

end ArithmeticResults.Integral
