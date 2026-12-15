/- Reading edition
Combines the full-range eighth moment bound, the epsilon count conversion, the iterated
integral form, and the growth lift estimate into a cubic exponential sum moment bound
governed by a growth function.
-/

module
public import P.Arithmetic.C.CubicVinogradovEighthMomentStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SumCubeCounting
open MeasureTheory ArithmeticCore.V.Vojta

namespace CubicMomentGrowthBound

theorem constant_at_reciprocal_simplify (G : ℕ → ℕ) (n : ℕ) :
    (28 / ((1 / ((n : ℝ) + 1)) * Real.log 2) + 3) ^ 7 *
        max ((G ⌈1 / ((1 / ((n : ℝ) + 1)) / 2)⌉₊ : ℕ) : ℝ) 0 =
      (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ) := by
  have h1 : 1 / ((1 / ((n : ℝ) + 1)) / 2) = ((2 * n + 2 : ℕ) : ℝ) := by
    push_cast; field_simp
  have h2 : 28 / ((1 / ((n : ℝ) + 1)) * Real.log 2) = 28 * (n + 1) / Real.log 2 := by
    field_simp
  rw [h1, Nat.ceil_natCast, h2, max_eq_left (Nat.cast_nonneg _)]

end CubicMomentGrowthBound

theorem cubic_moment_growth_bound_holds (hK : FullRangeEighthMomentBound) (hR : EpsilonCountBound) (hT : IteratedIntegralForm)
    (hC : LiftSeventhPowerBound) : CubicMomentGrowthBound := by
  intro G G' hG hGMemR n N hN a
  have hbound := hK _ (hR G hGMemR)
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have h := hbound _ hε N hN a
  simp only at h
  rw [CubicMomentGrowthBound.constant_at_reciprocal_simplify] at h
  rw [hT]
  refine h.trans ?_
  unfold coeffL2NormSq
  gcongr
  exact hC G G' hG n

end ArithmeticCore.IntegralPointCounting2.SumCubeCounting
