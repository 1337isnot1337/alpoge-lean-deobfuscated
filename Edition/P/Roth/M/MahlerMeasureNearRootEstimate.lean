/- Reading edition
Bounds the absolute value of an integer polynomial at a complex point using its distance
from a root, degree bound and Mahler measure.
-/

module
public import P.Roth.P.PolynomialApproximationEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open Polynomial

private theorem norm_eval_le_mul_mahler_measure (q : ℂ[X]) (a : ℂ) :
    ‖q.eval a‖ ≤ (1 + ‖a‖) ^ q.natDegree * q.mahlerMeasure := by
  rw [eval_eq_sum_range]
  calc ‖∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * a ^ i‖
      ≤ ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i * a ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1),
          ((q.natDegree.choose i : ℝ) * q.mahlerMeasure) * ‖a‖ ^ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (norm_coeff_le_choose_mul_mahlerMeasure i q) (by positivity)
    _ = (1 + ‖a‖) ^ q.natDegree * q.mahlerMeasure := by
        rw [add_comm 1 ‖a‖, add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [one_pow, mul_one]
        ring

theorem norm_aeval_le_dist_mul_mahler : EvaluationBoundNearRoot := by
  intro k P hk a β hβ
  have he : ∀ x : ℂ, Polynomial.aeval x P = (P.map (Int.castRingHom ℂ)).eval x := fun x => by
    rw [aeval_def, eval_map, algebraMap_int_eq]
  rw [he] at hβ ⊢
  set p := P.map (Int.castRingHom ℂ) with hp
  set q := p /ₘ (X - C β) with hq
  have hfac : (X - C β) * q = p := mul_divByMonic_eq_iff_isRoot.mpr hβ
  have hRealization : p.eval a = (a - β) * q.eval a := by
    rw [← hfac, eval_mul, eval_sub, eval_X, eval_C]
  have hM : q.mahlerMeasure ≤ p.mahlerMeasure := by
    rw [← hfac, mahlerMeasure_mul, mahlerMeasure_X_sub_C]
    exact le_mul_of_one_le_left (mahlerMeasure_nonneg _) (le_max_left _ _)
  have hdeg : q.natDegree ≤ k := by
    rw [hq, natDegree_divByMonic p (monic_X_sub_C β)]
    exact (Nat.sub_le _ _).trans (natDegree_map_le.trans hk)
  have h1 := le_max_left 1 ‖a‖
  have h2 := le_max_right 1 ‖a‖
  have hPowBound8 : (1 + ‖a‖) ^ q.natDegree ≤ (2 * max 1 ‖a‖) ^ k :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ (by linarith) hdeg)
  rw [hRealization, norm_mul]
  calc ‖a - β‖ * ‖q.eval a‖ ≤ ‖a - β‖ * ((1 + ‖a‖) ^ q.natDegree * q.mahlerMeasure) :=
        mul_le_mul_of_nonneg_left (norm_eval_le_mul_mahler_measure q a) (norm_nonneg _)
    _ ≤ ‖a - β‖ * ((2 * max 1 ‖a‖) ^ k * p.mahlerMeasure) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hPowBound8 hM (mahlerMeasure_nonneg _) (by positivity))
          (norm_nonneg _)
    _ = ‖a - β‖ * 2 ^ k * max 1 ‖a‖ ^ k * p.mahlerMeasure := by
        rw [mul_pow]
        ring

end ArithmeticCore.Roth2.Subspace2
