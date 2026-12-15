import Mathlib.Analysis.Complex.HasPrimitives

/-!
# A primitive on a right half-plane

The primitive is a wedge integral from one fixed real basepoint. To compute
its derivative at a given point, choose a tangent disk containing that point.
The disk gives a second wedge integral, based at its center. The two
integrals differ by a constant: changing between real basepoints changes
only the horizontal segment. The disk center is fixed while differentiating.

Source · project-zeros · P.M53963 · lines 11–62. All three source theorem
types are retained.
-/

namespace ERHPrimitiveTeaching

open Complex Metric Filter Topology

-- Project zeros · P.M53963 · lines 11–17 · adapted
/-- The disk with real center `center` tangent to the boundary lies on the right. -/
theorem realTangentDiskSubsetHalfPlane {boundary center : ℝ} :
    ball (center : ℂ) (center - boundary) ⊆ {point : ℂ | boundary < point.re} := by
  intro point inDisk
  have normLtRadius : ‖point - (center : ℂ)‖ < center - boundary := by
    rw [mem_ball, dist_eq] at inDisk
    exact inDisk
  have horizontalLeNorm : |point.re - center| ≤ ‖point - (center : ℂ)‖ := by
    simpa only [sub_re, ofReal_re] using abs_re_le_norm (point - (center : ℂ))
  have leftwardDisplacement : center - point.re < center - boundary :=
    lt_of_le_of_lt (by linarith [neg_abs_le (point.re - center)])
      (horizontalLeNorm.trans_lt normLtRadius)
  change boundary < point.re
  linarith

-- Project zeros · P.M53963 · lines 19–32 · adapted
/-- The source's explicit choice of real center puts the point strictly in the disk. -/
theorem halfPlanePointInTangentDisk {boundary : ℝ} {point : ℂ}
    (inside : boundary < point.re) :
    point ∈ ball ((point.re + point.im ^ 2 / (point.re - boundary) + 1 : ℝ) : ℂ)
      (point.re + point.im ^ 2 / (point.re - boundary) + 1 - boundary) := by
  let gap := point.re - boundary
  let padding := point.im ^ 2 / gap + 1
  let center := point.re + point.im ^ 2 / gap + 1
  have gapPositive : 0 < gap := sub_pos.mpr inside
  have paddingPositive : 0 < padding :=
    add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) gapPositive.le) zero_lt_one
  have radiusEq : center - boundary = gap + padding := by
    dsimp only [center, gap, padding]
    ring
  have radiusPositive : 0 < center - boundary := by
    rw [radiusEq]
    exact add_pos gapPositive paddingPositive
  have horizontal : point.re - center = -padding := by
    dsimp only [center, padding]
    ring
  have gapTimesPadding : gap * padding = point.im ^ 2 + gap := by
    dsimp only [padding]
    rw [mul_add, mul_one, mul_comm gap (point.im ^ 2 / gap),
      div_mul_cancel₀ _ gapPositive.ne']
  -- The squared radius is larger than the squared distance by an explicit
  -- positive quantity. This explains the choice of padding.
  have squaredSlack :
      (center - boundary) ^ 2 - ((point.re - center) ^ 2 + point.im ^ 2) =
        gap ^ 2 + 2 * gap + point.im ^ 2 := by
    rw [radiusEq, horizontal]
    calc
      (gap + padding) ^ 2 - ((-padding) ^ 2 + point.im ^ 2) =
          gap ^ 2 + 2 * (gap * padding) - point.im ^ 2 := by ring
      _ = gap ^ 2 + 2 * gap + point.im ^ 2 := by rw [gapTimesPadding]; ring
  have squaredDistanceLt : (point.re - center) ^ 2 + point.im ^ 2 < (center - boundary) ^ 2 := by
    apply sub_pos.mp
    rw [squaredSlack]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (sq_nonneg gap) (mul_pos (by norm_num) gapPositive))
      (sq_nonneg point.im)
  have normSqLt : Complex.normSq (point - (center : ℂ)) < (center - boundary) ^ 2 := by
    simpa only [Complex.normSq_apply, sub_re, ofReal_re, sub_im, ofReal_im, sub_zero, pow_two]
      using squaredDistanceLt
  change point ∈ ball (center : ℂ) (center - boundary)
  rw [mem_ball, dist_eq, Complex.norm_def, ← Real.sqrt_sq radiusPositive.le]
  exact Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) normSqLt

-- Project zeros · P.M53963 · lines 46–53 · adapted
/-- The real segment lies in the half-plane even if its endpoints are reversed. -/
private theorem integrableOnRealSegment {integrand : ℂ → ℂ} {boundary start finish : ℝ}
    (holomorphic : DifferentiableOn ℂ integrand {point : ℂ | boundary < point.re})
    (startInside : boundary < start) (finishInside : boundary < finish) :
    IntervalIntegrable (fun x : ℝ => integrand (x : ℂ)) MeasureTheory.volume start finish := by
  have segmentInside : Set.MapsTo (fun x : ℝ => (x : ℂ)) (Set.uIcc start finish)
      {point : ℂ | boundary < point.re} := by
    intro x inSegment
    change boundary < x
    rcases Set.mem_uIcc.1 inSegment with forward | backward
    · exact startInside.trans_le forward.1
    · exact finishInside.trans_le backward.1
  exact (holomorphic.continuousOn.comp continuous_ofReal.continuousOn segmentInside).intervalIntegrable

-- Project zeros · P.M53963 · lines 46–62 · adapted
/-- Changing a real basepoint adds only a real-axis integral independent of
the target. The vertical segment is unchanged. -/
private theorem wedgeIntegralFromRealBasepoint {integrand : ℂ → ℂ}
    {boundary anchor center : ℝ} {target : ℂ}
    (holomorphic : DifferentiableOn ℂ integrand {point : ℂ | boundary < point.re})
    (anchorInside : boundary < anchor) (centerInside : boundary < center)
    (targetInside : boundary < target.re) :
    wedgeIntegral (anchor : ℂ) target integrand =
      (∫ x : ℝ in anchor..center, integrand (x : ℂ)) +
        wedgeIntegral (center : ℂ) target integrand := by
  simp only [wedgeIntegral, ofReal_re, ofReal_im, ofReal_zero, zero_mul, add_zero]
  rw [← add_assoc, intervalIntegral.integral_add_adjacent_intervals
    (integrableOnRealSegment holomorphic anchorInside centerInside)
    (integrableOnRealSegment holomorphic centerInside targetInside)]

-- Project zeros · P.M53963 · lines 34–62 · adapted
/-- One fixed wedge integral is a primitive on the whole half-plane. -/
theorem existsPrimitiveOnRightHalfPlane {integrand : ℂ → ℂ} {boundary : ℝ}
    (holomorphic : DifferentiableOn ℂ integrand {point : ℂ | boundary < point.re}) :
    ∃ primitive : ℂ → ℂ, ∀ point : ℂ, boundary < point.re →
      HasDerivAt primitive (integrand point) point := by
  let anchor := boundary + 1
  have anchorInside : boundary < anchor := by dsimp only [anchor]; linarith
  refine ⟨fun target => wedgeIntegral (anchor : ℂ) target integrand, ?_⟩
  intro point inside
  let center := point.re + point.im ^ 2 / (point.re - boundary) + 1
  have pointInDisk : point ∈ ball (center : ℂ) (center - boundary) :=
    halfPlanePointInTangentDisk inside
  have centerInside : boundary < center :=
    sub_pos.mp (lt_of_le_of_lt dist_nonneg (mem_ball.mp pointInDisk))
  have holomorphicOnDisk : DifferentiableOn ℂ integrand (ball (center : ℂ) (center - boundary)) :=
    holomorphic.mono realTangentDiskSubsetHalfPlane
  have derivativeFromCenter :
      HasDerivAt (fun target => wedgeIntegral (center : ℂ) target integrand) (integrand point) point :=
    holomorphicOnDisk.isConservativeOn.hasDerivAt_wedgeIntegral
      holomorphicOnDisk.continuousOn pointInDisk
  have halfPlaneOpen : IsOpen {target : ℂ | boundary < target.re} :=
    isOpen_lt continuous_const continuous_re
  have derivativeWithCorrection :=
    derivativeFromCenter.const_add (∫ x : ℝ in anchor..center, integrand (x : ℂ))
  refine derivativeWithCorrection.congr_of_eventuallyEq ?_
  filter_upwards [halfPlaneOpen.mem_nhds inside] with target targetInside
  exact wedgeIntegralFromRealBasepoint holomorphic anchorInside centerInside targetInside

end ERHPrimitiveTeaching
