/- Reading edition
Combines fixed curve height estimates, unbounded rational points and root field
discriminant bounds to rule out discriminant coefficients below one in two genus ranges.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

theorem log_abs_discr_nonneg53 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

theorem height_bound_of_coefficient_gap {b b' c L h H d r : ℝ} (hb' : 0 ≤ b') (hb1 : b' < 1)
    (hbLeMax : b ≤ b') (hL : 0 ≤ L) (hLLe11 : L ≤ (2 * d - 2) * h + d ^ 2) (hRankPos4 : 1 ≤ d) (hdr : d ≤ r)
    (hr : 2 ≤ r) (hh : 0 ≤ h) (hLinearBound4 : (2 * r - 2) * h ≤ b * L + c) (hDegEq21 : r * h = d * H)
    (hH : 0 ≤ H) : (1 - b') * H ≤ r * (r ^ 2 + |c|) := by
  have h1 : b * L ≤ b' * L := mul_le_mul_of_nonneg_right hbLeMax hL
  have h2 : (2 * d - 2) * h ≤ (2 * r - 2) * h := mul_le_mul_of_nonneg_right (by linarith) hh
  have h3 : d ^ 2 ≤ r ^ 2 := by nlinarith
  have h4 : b' * L ≤ b' * ((2 * r - 2) * h + r ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hb'
  have h5 : (1 - b') * ((2 * r - 2) * h) ≤ r ^ 2 + |c| := by
    have : b' * r ^ 2 ≤ r ^ 2 := by nlinarith
    have := le_abs_self c
    nlinarith
  have hHLe12 : H ≤ r * h := by rw [hDegEq21]; nlinarith
  have h7 : r * h ≤ (2 * r - 2) * h * r := by nlinarith
  have hpos : 0 ≤ 1 - b' := by linarith
  calc (1 - b') * H ≤ (1 - b') * (r * h) := mul_le_mul_of_nonneg_left hHLe12 hpos
    _ ≤ (1 - b') * ((2 * r - 2) * h * r) := mul_le_mul_of_nonneg_left h7 hpos
    _ = r * ((1 - b') * ((2 * r - 2) * h)) := by ring
    _ ≤ r * (r ^ 2 + |c|) := mul_le_mul_of_nonneg_left h5 (by linarith)

theorem no_subunit_discr_bound_genus_two (fix : FixedCurveHeightDiscriminantBound) (padded : ExplicitHyperellipticGoodReduction) (exists_large_value : UnboundedRationalPointHeights)
    (rootField : RationalRootFieldHeightFormula) (coeffBound13 : DiscriminantBoundOfGeneratorHeight) (extraInput3 : QuadraticDiscriminantHeightBound) {a b B : ℝ} (hb : b < 1) :
    ¬ WeightedDifferentialHeightBound 2 2 a b B := by
  intro hF
  obtain ⟨c, hc⟩ := fix 1 2 (X ^ 6 - 2) 6 a b B (by norm_num) padded.1 hF
  have hbNe : 0 ≤ max b 0 := le_max_right _ _
  have hMaxLtOne : max b 0 < 1 := max_lt hb one_pos
  have hbLeMax : b ≤ max b 0 := le_max_left _ _
  obtain ⟨⟨u, v, hvNe12, hWitness, hsq, hM⟩, -⟩ := exists_large_value ((3 + 2 * |c|) / (1 - max b 0))
  obtain ⟨F, hField5, iN, θ, hθ, hgen, hHeight27, hh⟩ := rootField u 2 two_pos
  have hvNeZero5 : (v : F) ≠ 0 := by exact_mod_cast hvNe12
  have heq : (v : F) ^ 2 = aeval θ (X ^ 6 - 2 : ℤ[X]) := by
    have hHLe12 : θ ^ 6 = (u : F) ^ 3 := by rw [← hθ]; ring
    have hCastEq := congrArg (fun q : ℚ => (q : F)) hWitness
    push_cast at hCastEq
    rw [map_sub, map_pow, aeval_X, map_ofNat, hHLe12, hCastEq]
  have key := hc F θ v hHeight27 hvNeZero5 heq
  have hL := log_abs_discr_nonneg53 F
  have hRankPos4 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hc' := le_abs_self c
  have hc0 := abs_nonneg c
  have hpos : 0 < 1 - max b 0 := by linarith
  have hM' : 3 + 2 * |c| ≤ (1 - max b 0) * logHeight₁ u := by
    rw [div_le_iff₀ hpos] at hM; linarith
  have hu0 : 0 ≤ logHeight₁ u := zero_le_logHeight₁ u
  have hbL : b * Real.log |(NumberField.discr F : ℝ)| ≤
      max b 0 * Real.log |(NumberField.discr F : ℝ)| := mul_le_mul_of_nonneg_right hbLeMax hL
  simp only [Nat.cast_one, one_mul] at key
  rcases (by omega : finrank ℚ F = 1 ∨ finrank ℚ F = 2) with hd | hd
  · have hD := coeffBound13 F θ hgen
    rw [hd] at hD hh
    have hD' : Real.log |(NumberField.discr F : ℝ)| ≤ 1 := by
      have h' := hD
      simp only [Nat.cast_one, mul_one, sub_self, zero_mul, zero_add, one_pow] at h'
      exact h'
    have hh' : 2 * logHeight₁ θ = logHeight₁ u := by
      have h' := hh; push_cast at h'; linarith
    have : max b 0 * Real.log |(NumberField.discr F : ℝ)| ≤ max b 0 :=
      mul_le_of_le_one_right hbNe hD'
    have : max b 0 * logHeight₁ u ≥ 0 := mul_nonneg hbNe hu0
    nlinarith
  · have hD := extraInput3 F θ u hgen hθ hsq hd
    rw [hd] at hh
    have hh' : logHeight₁ θ = logHeight₁ u := by
      have h' := hh; push_cast at h'; linarith
    have : max b 0 * Real.log |(NumberField.discr F : ℝ)| ≤ max b 0 * (logHeight₁ u + 2) :=
      mul_le_mul_of_nonneg_left hD hbNe
    nlinarith

theorem no_subunit_discr_bound_odd_genus (fix : FixedCurveHeightDiscriminantBound) (padded : ExplicitHyperellipticGoodReduction) (exists_large_value : UnboundedRationalPointHeights)
    (rootField : RationalRootFieldHeightFormula) (coeffBound13 : DiscriminantBoundOfGeneratorHeight) {a b B : ℝ} (hb : b < 1) (r : ℕ) (hr : 2 ≤ r) :
    ¬ WeightedDifferentialHeightBound (2 * r - 1) r a b B := by
  intro hF
  have he : 2 * r - 1 = (2 * r - 2) + 1 := by omega
  rw [he] at hF
  have hG := padded.2 r (by omega)
  rw [he] at hG
  obtain ⟨c, hc⟩ := fix (2 * r - 2) r (quarticPolynomial2.comp (X ^ r)) (930 * r) a b B (by omega) hG hF
  have hbNe : 0 ≤ max b 0 := le_max_right _ _
  have hMaxLtOne : max b 0 < 1 := max_lt hb one_pos
  have hbLeMax : b ≤ max b 0 := le_max_left _ _
  obtain ⟨-, z, v, hvNe12, hWitness, hM⟩ := exists_large_value (((r : ℝ) * ((r : ℝ) ^ 2 + |c|) + 1) / (1 - max b 0))
  obtain ⟨F, hField5, iN, θ, hθ, hgen, hHeight27, hh⟩ := rootField z r (by omega)
  have hvNeZero5 : (v : F) ≠ 0 := by exact_mod_cast hvNe12
  have heq : (v : F) ^ 2 = aeval θ (quarticPolynomial2.comp (X ^ r)) := by
    rw [aeval_comp, map_pow, aeval_X, hθ, ← eq_ratCast (algebraMap ℚ F) z,
      aeval_algebraMap_apply, ← hWitness, map_pow, eq_ratCast]
  have key := hc F θ v hHeight27 hvNeZero5 heq
  have hcast : (((2 * r - 2 : ℕ)) : ℝ) = 2 * (r : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at key
  have hRankPos4 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hpos : 0 < 1 - max b 0 := by linarith
  have hM' : (r : ℝ) * ((r : ℝ) ^ 2 + |c|) + 1 ≤ (1 - max b 0) * logHeight₁ z := by
    rw [div_le_iff₀ hpos] at hM; linarith
  have := height_bound_of_coefficient_gap hbNe hMaxLtOne hbLeMax (log_abs_discr_nonneg53 F)
    (coeffBound13 F θ hgen) (by exact_mod_cast hRankPos4) (by exact_mod_cast hHeight27) (by exact_mod_cast hr)
    (zero_le_logHeight₁ θ) key hh (zero_le_logHeight₁ z)
  linarith

theorem discr_sharpness_from_root_fields : SecondSharpnessFromRootFields := by
  intro fix padded exists_large_value rootField coeffBound13 extraInput3 b hb a B
  exact ⟨no_subunit_discr_bound_genus_two fix padded exists_large_value rootField coeffBound13 extraInput3 hb,
    fun r hr => no_subunit_discr_bound_odd_genus fix padded exists_large_value rootField coeffBound13 hb r hr⟩

end ArithmeticCore.MilnorWood2.Algebra3
