import P.Arithmetic.S.SectorPackingReductionFramework

/-!
# A quadratic sector form becomes linear along a family of rays

Fix a sector of positive slope `α`. In the degree-at-most-one case the
horizontal rays already give the required witnesses. For a squared linear
form `(p*x + q*y)^2` with `p > 0` and `p + q*α < 0`, use the invertible
change `(x,y) = (-q*t + h, p*t)`. Then `p*x + q*y = p*h`, independent
of `t`. Along each ray with fixed `h > 0` and `t > 0`, the upper sector
inequality has positive slack:

`α*(-q*t + h) - p*t = -(p + q*α)*t + α*h > 0`.

The resulting polynomial has degree at most one in the ray parameter.
These are only the ray-family ingredients. The collision criterion,
the lattice count, and the final rationality of the slope are not proved here.

Source: Levent Alpöge, Anonymous and Claude, project-07, P.M60291,
lines 10–20, 22–36 and 38–73. The source's three private lemmas keep their
types. This adaptation separates the inverse coordinate maps, the
normal form of the squared term, and the sector membership of each ray.
The reversible reading is
`Edition/P/Arithmetic/Q/QuadraticSectorPackingClassification.lean`.
Its original import P.M50596 is the sector interface used here;
P.M88718 supplies the binary polynomial and ray-family definitions.
-/

noncomputable section

namespace PolynomialValuesTeaching

open MvPolynomial ArithmeticCore.Deduction2.BinaryValues2
open ArithmeticCore.Deduction2.sourceSectorPacking

-- Project 07 · P.M60291 · lines 10–20 · w369867 · adapted
/-- Squaring only the second variable adds no degree in the first variable. -/
theorem firstDegreeLeOneWithSecondSquare (a b e g : ℚ) :
    (C a * X 1 ^ 2 + C b * X 0 + C e * X 1 + C g : BinaryPolynomial2).degreeOf 0 ≤ 1 := by
  have addPreservesBound {left right : BinaryPolynomial2} (first : left.degreeOf 0 ≤ 1)
      (second : right.degreeOf 0 ≤ 1) : (left + right).degreeOf 0 ≤ 1 :=
    (degreeOf_add_le _ _ _).trans (max_le first second)
  have squareInSecond : (C a * X 1 ^ 2 : BinaryPolynomial2).degreeOf 0 ≤ 1 := by
    refine (degreeOf_C_mul_le _ _ _).trans ?_
    (rw [degreeOf_X_pow_of_ne _ (by decide)]; decide)
  have linearInFirst : (C b * X 0 : BinaryPolynomial2).degreeOf 0 ≤ 1 := by
    refine (degreeOf_C_mul_le _ _ _).trans ?_
    simp
  have linearInSecond : (C e * X 1 : BinaryPolynomial2).degreeOf 0 ≤ 1 := by
    refine (degreeOf_C_mul_le _ _ _).trans ?_
    (rw [degreeOf_X_of_ne (by decide)]; decide)
  have constant : (C g : BinaryPolynomial2).degreeOf 0 ≤ 1 := by
    (rw [degreeOf_C]; decide)
  exact addPreservesBound
    (addPreservesBound (addPreservesBound squareInSecond linearInFirst) linearInSecond) constant

-- Project 07 · P.M60291 · lines 22–36 · w878715 · adapted
/-- For a fixed positive height, move out on its horizontal ray beyond height / α. -/
theorem linearRaysOfSmallFirstDegree {f : BinaryPolynomial2} {α : ℝ}
    (positiveSlope : 0 < α) (firstDegree : f.degreeOf 0 ≤ 1) :
    HasLinearRayFamily f (slopeSector α) := by
  refine ⟨AlgEquiv.refl, 0, ?_, ?_, ?_⟩
  · simp [automorphismPointMap, ev]
  · simpa using firstDegree
  · intro height heightPositive
    obtain ⟨threshold, thresholdBeyondEdge⟩ := exists_rat_gt ((height : ℝ) / α)
    refine ⟨threshold, fun parameter afterThreshold => ?_⟩
    have thresholdRise : (height : ℝ) < (threshold : ℝ) * α :=
      (div_lt_iff₀ positiveSlope).mp thresholdBeyondEdge
    have parameterLarger : (threshold : ℝ) < (parameter : ℝ) := by exact_mod_cast afterThreshold
    have belowUpperEdge : (height : ℝ) ≤ α * (parameter : ℝ) := by
      rw [mul_comm α]
      exact (thresholdRise.trans (mul_lt_mul_of_pos_right parameterLarger positiveSlope)).le
    simpa [automorphismPointMap, ev, slopeSector] using
      (show 0 ≤ height ∧ (height : ℝ) ≤ α * (parameter : ℝ) from
        ⟨heightPositive.le, belowUpperEdge⟩)

-- Extracted from project-07 · P.M60291 · lines 41–55.
/-- The point map is `(-q*t + h, p*t)`, with inverse `(y/p, x + q*y/p)`. -/
private theorem invertibleRayCoordinates (p q : ℚ) (pNonzero : p ≠ 0) :
    ∃ σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2,
      σ (X 0) = -(C q) * X 0 + X 1 ∧ σ (X 1) = C p * X 0 := by
  have inverseScalar : C p⁻¹ * C p = (1 : BinaryPolynomial2) := by
    rw [← C_mul, inv_mul_cancel₀ pNonzero, C_1]
  let forward : BinaryPolynomial2 →ₐ[ℚ] BinaryPolynomial2 :=
    aeval ![-(C q) * X 0 + X 1, C p * X 0]
  let backward : BinaryPolynomial2 →ₐ[ℚ] BinaryPolynomial2 :=
    aeval ![C p⁻¹ * X 1, X 0 + C (q * p⁻¹) * X 1]
  -- The two compositions fix the algebra generators X 0 and X 1.
  have forwardAfterBackward : forward.comp backward = AlgHom.id ℚ BinaryPolynomial2 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [forward, backward]
      (simp; linear_combination X 0 * inverseScalar)
    · simp only [forward, backward]
      (simp; linear_combination C q * X 0 * inverseScalar)
  have backwardAfterForward : backward.comp forward = AlgHom.id ℚ BinaryPolynomial2 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [forward, backward]
      (simp; ring)
    · simp only [forward, backward]
      (simp; linear_combination X 1 * inverseScalar)
  let σ : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2 :=
    AlgEquiv.ofAlgHom forward backward forwardAfterBackward backwardAfterForward
  exact ⟨σ, by simp [σ, forward], by simp [σ, forward]⟩

-- Project 07 · P.M60291 · lines 38–73 · w867440 · adapted
/-- When the linear form changes sign between the two edges, its level lines
give the rays on which the square is constant. -/
theorem linearRaysOfNegativeUpperEdge {α : ℝ} {c p q d e g : ℚ}
    (positiveSlope : 0 < α) (positiveP : 0 < p) (negativeUpperEdge : (p : ℝ) + q * α < 0) :
    HasLinearRayFamily (C c * (C p * X 0 + C q * X 1) ^ 2 + C d * X 0 + C e * X 1 + C g)
      (slopeSector α) := by
  obtain ⟨shear, shearFirst, shearSecond⟩ := invertibleRayCoordinates p q positiveP.ne'
  have mapCoefficient (r : ℚ) : shear (C r) = C r := shear.commutes r

  -- Cancel the first variable before expanding any squares.
  have linearFormInSecond : shear (C p * X 0 + C q * X 1) = C p * X 1 := by
    simp only [map_add, map_mul, shearFirst, shearSecond, mapCoefficient]
    ring
  have squareInSecond :
      shear (C c * (C p * X 0 + C q * X 1) ^ 2) = C (c * p ^ 2) * X 1 ^ 2 := by
    rw [map_mul, map_pow, linearFormInSecond, mapCoefficient]
    simp only [map_mul, map_pow]
    ring
  have normalForm :
      shear (C c * (C p * X 0 + C q * X 1) ^ 2 + C d * X 0 + C e * X 1 + C g) =
        C (c * p ^ 2) * X 1 ^ 2 + C (e * p - d * q) * X 0 + C d * X 1 + C g := by
    simp only [map_add]
    rw [squareInSecond]
    simp only [map_mul, map_sub, shearFirst, shearSecond, mapCoefficient]
    ring
  have pointMap (parameter height : ℚ) :
      automorphismPointMap shear (parameter, height) = (-q * parameter + height, p * parameter) := by
    simp [automorphismPointMap, ev, shearFirst, shearSecond]

  refine ⟨shear, 0, ?_, ?_, ?_⟩
  · change automorphismPointMap shear ((0 : ℚ), (0 : ℚ)) = ((0 : ℚ), (0 : ℚ))
    simpa using pointMap 0 0
  · rw [normalForm]
    exact firstDegreeLeOneWithSecondSquare _ _ _ _
  · intro height heightPositive
    refine ⟨0, fun parameter parameterPositive => ?_⟩
    rw [pointMap]
    change 0 ≤ p * parameter ∧
      ((p * parameter : ℚ) : ℝ) ≤ α * ((-q * parameter + height : ℚ) : ℝ)
    refine ⟨(mul_pos positiveP parameterPositive).le, ?_⟩
    have parameterPositiveReal : (0 : ℝ) < parameter := by exact_mod_cast parameterPositive
    have heightPositiveReal : (0 : ℝ) < height := by exact_mod_cast heightPositive
    push_cast
    -- The upper edge has two positive contributions to its slack.
    have edgeSlack :
        α * (-(q : ℝ) * (parameter : ℝ) + (height : ℝ)) - (p : ℝ) * (parameter : ℝ) =
          -((p : ℝ) + q * α) * (parameter : ℝ) + α * (height : ℝ) := by ring
    have slackPositive :
        0 < α * (-(q : ℝ) * (parameter : ℝ) + (height : ℝ)) - (p : ℝ) * (parameter : ℝ) := by
      rw [edgeSlack]
      exact add_pos (mul_pos (neg_pos.mpr negativeUpperEdge) parameterPositiveReal)
        (mul_pos positiveSlope heightPositiveReal)
    exact (sub_pos.mp slackPositive).le

end PolynomialValuesTeaching
