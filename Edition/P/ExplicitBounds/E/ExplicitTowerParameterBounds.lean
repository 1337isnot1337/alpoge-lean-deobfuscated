/- Reading edition
Combines admissible arithmetic data for elements bounded at infinite places with height
and radical estimates to establish the stated tower parameter bounds.
-/

import P.ExplicitBounds.I.IntegralRelationsFromFactorizations
import P.ExplicitBounds.B.BoundedIntegralBezoutIdentity
import P.ExplicitBounds.A.AssignmentNormBoundsFromHeightGap
import P.ExplicitBounds.I.IntegralAssignmentHeightBounds
import P.ExplicitBounds.B.BalancingAlgebraicIntegerPowers
import P.ExplicitBounds.A.ArchimedeanHeightNormalization
import P.ExplicitBounds.I.IdealRadicalsOfFractionCoordinates
import P.ExplicitBounds.S.SmallIntegralFractionCoordinates
import P.ExplicitBounds.B.BoundedPowerFactorization
import P.ExplicitBounds.A.ArithmeticEncodingAndHeightEstimates

section

noncomputable section

namespace ArithBounds.NumberFieldReduction2

open NumberField Module

private theorem exists_admissible_data {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    {X : F} (hXZero : X ≠ 0) (hX1 : X ≠ 1)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) :
    ∃ R : IntegralRelationData F r, R.AdmissibleBounds X := by
  obtain ⟨a, c, hc, hac, quarterMin, hDistLe6, scaleK, hnc, hgcd⟩ :=
    exists_bounded_fraction_coordinates X (3 * finrank ℚ F + 1) (by positivity) hX
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have ha : a ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hXZero hcF (by simpa using hac.symm)
  have hb : c - a ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    exact hX1 (mul_right_cancel₀ hcF (by rw [← hac, one_mul]))
  have hMemRadical := sum_idealLogRadical_le_fraction a c ha hc hb
  rw [hac, mul_div_cancel_right₀ _ hcF] at hMemRadical
  obtain ⟨ua, hAtom, a₂, hna, hUnitA, hFactorEq2, hDecompA, hRemA⟩ := exists_splitting_of_ker_le_range r hr a ha
  obtain ⟨ub, nb, b₂, hnb, hUnitB, hIdentity5, hDecompB, hRemB⟩ := exists_splitting_of_ker_le_range r hr (c - a) hb
  obtain ⟨hHeight5, hNormHeight2, c₂, hTransform3, sc₁, hCoeffEq7, sc₂, sc₃⟩ := exists_splitting_of_ker_le_range r hr c hc
  obtain ⟨ζ, α, haStep, hsa, eα, approxA⟩ := exists_balancing_factors r (by omega) a ha
  obtain ⟨ξ, β, hbStep, hsb, eβ, hApprox5⟩ := exists_balancing_factors r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, hBezout3, logMZeroLe, heightSZeroLe⟩ := exists_bounded_bezout_identity a c hc
  exact ⟨⟨a, c, ua, ub, hHeight5, hAtom, nb, hNormHeight2, a₂, b₂, c₂, ζ, α, ξ, β, haStep, hbStep, s₀, t₀, M₀, hFactorEq2, hIdentity5, hCoeffEq7, eα,
      eβ, hBezout3, hc, hna, hnb, hTransform3, hsa, hsb, hM⟩,
    { hX := hac, ha, hb, quarterMin, hDistLe6, scaleK, hNormHeight2 := hnc, gcd := hgcd, radius2 := hMemRadical.trans (by gcongr)
      haStep := ⟨hUnitA, hDecompA, hRemA⟩, hbStep := ⟨hUnitB, hDecompB, hRemB⟩, sc := ⟨sc₁, sc₂, sc₃⟩, approxA, hApprox5, logMZeroLe, heightSZeroLe }⟩

private theorem bounds_of_admissible_data {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    (δ : ℝ) (X : F) (R : IntegralRelationData F r) (hR : R.AdmissibleBounds X)
    (hGapLe : δ * StatementData.ht X - (7 * finrank ℚ F + 5) ≤ StatementData.ht X - StatementData.logarithmicRadical2 X)
    (hPowLe : (heightThreshold3 (finrank ℚ F) r : ℝ) * ArithmeticCore.HeightElimination.lD2 F ≤ StatementData.ht X) :
    ArithmeticCore.HeightElimination.FactorizationData (finrank ℚ F) r δ (StatementData.ht X) (heightThreshold3 (finrank ℚ F) r * ArithmeticCore.HeightElimination.lD2 F)
        (relationAssignment R) := by
  obtain ⟨imported_bound_spec, hGeomLe, hunit, hUpper⟩ := assignment_logHouse_bounds r hr X R hR hPowLe
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := assignment_norm_bounds_of_height_gap r hr δ X R hR hGapLe hPowLe
  exact ⟨aeval_relation_eq_zero R, ⟨hc, hm⟩, imported_bound_spec, hGeomLe, hunit, hUpper, hnc, hlo, hhi⟩

private theorem five_le_tower_param (d r : ℕ) : 5 ≤ heightThreshold3 d r := by
  have := Nat.one_le_pow 3 (d + 1) d.succ_pos
  unfold heightThreshold3 bezoutConstant
  linarith [Nat.zero_le ((d + 1) * r ^ 4)]

theorem tower_param_bounds : ArithmeticCore.HeightElimination.factorizationStatement heightThreshold3 := by
  intro F _ _ d r hd hr δ x hDeltaNonneg hδ1 _ _ hMemRadical hPowLe
  subst hd
  have h5 : (5 : ℝ) ≤ heightThreshold3 (finrank ℚ F) r * ArithmeticCore.HeightElimination.lD2 F :=
    (Nat.cast_le.2 (five_le_tower_param _ r)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_lD F))
  obtain ⟨X, hXZero, hX1, hX, hxMem, hGapLe⟩ :=
    exists_archimedean_normalization x δ hDeltaNonneg.le hδ1 hMemRadical (h5.trans hPowLe)
  obtain ⟨R, hR⟩ := exists_admissible_data r hr hXZero hX1 hX
  exact ⟨StatementData.ht X, relationAssignment R, hxMem, bounds_of_admissible_data r hr _ X R hR hGapLe (hPowLe.trans hxMem)⟩

end ArithBounds.NumberFieldReduction2
