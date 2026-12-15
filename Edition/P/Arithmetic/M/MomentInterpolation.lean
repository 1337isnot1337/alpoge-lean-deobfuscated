/- Reading edition
Bounds p-th moments of sphere exponential sums by the fourth moment times a power of the
sup bound, which comes from Cauchy–Schwarz with the number of sphere points.
-/

module
public import P.Arithmetic.S.SphereExponentialSumMoments
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.LevelBounds
open UnitAddTorus MeasureTheory ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

namespace MomentInterpolation

theorem continuous_exponential_sum (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : Continuous (sphereFourierSum d n a) := by
  unfold sphereFourierSum
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (mFourier x).continuous

theorem norm_sphere_fourier_sum_sq_le (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ‖sphereFourierSum d n a t‖ ^ 2 ≤ (spherePoints d n).card * sphereL2NormSq d n a := by
  have h1 : ‖sphereFourierSum d n a t‖ ≤ ∑ x ∈ spherePoints d n, ‖a x‖ := by
    unfold sphereFourierSum
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (((mFourier x).norm_coe_le_norm t).trans_eq mFourier_norm)
  have h2 := sq_sum_le_card_mul_sum_sq (s := spherePoints d n) (f := fun x => ‖a x‖)
  calc ‖sphereFourierSum d n a t‖ ^ 2 ≤ (∑ x ∈ spherePoints d n, ‖a x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := by simpa [sphereL2NormSq] using h2

theorem norm_rpow_le_sup_mul_fourth (p : ℝ) (hp : 4 ≤ p) (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ‖sphereFourierSum d n a t‖ ^ p ≤
      ((spherePoints d n).card * sphereL2NormSq d n a) ^ ((p - 4) / 2) * ‖sphereFourierSum d n a t‖ ^ (4 : ℝ) := by
  set r := ‖sphereFourierSum d n a t‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hq : 0 ≤ (p - 4) / 2 := by linarith
  have hsplit : r ^ p = (r ^ (2 : ℝ)) ^ ((p - 4) / 2) * r ^ (4 : ℝ) := by
    rw [← Real.rpow_mul hr0, ← Real.rpow_add' hr0 (by linarith)]
    congr 1
    ring
  rw [hsplit]
  gcongr
  rw [Real.rpow_two]
  exact norm_sphere_fourier_sum_sq_le d n a t

end MomentInterpolation

open MomentInterpolation in
theorem moment_interpolation_holds : MomentInterpolation := by
  intro p hp d n a
  have hc := continuous_exponential_sum d n a
  have hint : Integrable fun t => ‖sphereFourierSum d n a t‖ ^ (4 : ℝ) :=
    (hc.norm.rpow_const fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity)
    (hint.const_mul _) (Filter.Eventually.of_forall fun t => norm_rpow_le_sup_mul_fourth p hp d n a t)

end ArithmeticCore.IntegralPointCounting2.LevelBounds
