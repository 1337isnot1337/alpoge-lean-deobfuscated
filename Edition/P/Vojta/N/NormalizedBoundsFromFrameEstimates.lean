/- Reading edition
Combines frame covers, leading system estimates, finite tuple height bounds and coordinate
vanishing to obtain normalized bounds for each admissible choice of leading coordinates.
-/

module
public import P.Vojta.B.BlockHeightBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.CenteredGaussianCombinations
open WeightedHeightBounds StatementData NumberField Height MvPolynomial Module System

theorem log_abs_discr_nonneg36 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero (K := F))
  exact_mod_cast h

theorem normalized_bounds_of_frame_estimates : normalizedBoundFromFrameEstimates := by
  intro cast_val_of_dvd slot_optional_label_card_le frames importedMixedShimuraHeightsProof euler S lead hl ε hε
  obtain ⟨k, M, hcov⟩ := cast_val_of_dvd S lead hl
  choose G hG using fun j => frames S lead (M j) ε hε
  choose squareSite hCf using hG
  obtain ⟨e, H, hH, hUpper, hPoint4⟩ := hcov G
  obtain ⟨c, hc⟩ := slot_optional_label_card_le S lead hl
  refine ⟨e, fun d => ∑ j, |squareSite j d| + |c| * d, ?_⟩
  intro F _ _ x v hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, hUpper, hx⟩
  right
  obtain ⟨j, z, hContainsBounded2, hZero2, hzx⟩ := hPoint4 F x v hyp hn hx
  obtain ⟨a, b, ha, hb, hLabelBound⟩ := hc F x v hyp hn
  have hfr := hCf j (finrank ℚ F) F rfl x v z hyp hn hContainsBounded2 hZero2 hzx a b ha hb
  have hVal2 : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dif_pos h
  have hBase4 : z.val 1 = 1 := by
    rw [hVal2 1 z.A.one_mem]
    exact map_one z.φ
  have hy : logHeight (fun i => z.val ((M j).P.x i)) ≤ ∑ b, blockLogHeight S.β x b := by
    refine importedMixedShimuraHeightsProof (S.σ ⊕ S.ν) S.B F S.β x (M j).P.M _ ?_ ?_ ?_
    · simp only [(M j).P.x_zero, hBase4]
    · intro i
      rcases (M j).hCoordOrOne i with h | ⟨l, h⟩
      · left
        simp only [h, hBase4]
      · right
        obtain ⟨hl', hφ⟩ := hzx l
        exact ⟨l, by simp only [h, hVal2 _ hl', hφ]⟩
    · intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
      · push_neg at hs
        exact absurd (euler S F x v hyp l hs) hxl
  have hL := log_abs_discr_nonneg36 F
  have h1 : squareSite j (finrank ℚ F) ≤ ∑ i, |squareSite i (finrank ℚ F)| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (squareSite i (finrank ℚ F)))
      (Finset.mem_univ j))
  have h2 : c * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)
  have h3 : 0 ≤ |c| * (finrank ℚ F : ℝ) := mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h5 := mul_nonneg h3 hL
  have h6 := mul_le_mul_of_nonneg_left hy hε.le
  simp only [rhs]
  nlinarith

end ArithmeticCore.V.CenteredGaussianCombinations
