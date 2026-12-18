/- Reading edition
Proves an imported Taylor log ratio identity by comparing coefficients zero and
one of a Hasse derivative expansion. The coefficient one formula uses the imported
logarithmic derivative at zero, under a nonzero constant coefficient hypothesis.
Warning: the imported statement is not in this file, so the logarithmic ratio
conclusion cannot be checked from this file alone.
-/

import P.ExplicitBounds.P.PowerSeriesRootBoundFramework

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelPolynomials
open Polynomial ProjectiveEstimates.LevelBounds

private lemma taylor_eval_add {R : Type} [CommRing R] (g : R[X]) (a y : R) :
    g.eval (a + y) = ∑ k ∈ Finset.range (g.natDegree + 1), (hasseDeriv k g).eval a * y ^ k := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
  simp only [taylor_coeff]

private lemma coeff_one_mul_pow {L : Type} [Field L] (c y : PowerSeries L) (k : ℕ)
    (hy : PowerSeries.coeff 0 y ≠ 0) (hc : PowerSeries.coeff 0 c = 0 → c = 0) :
    PowerSeries.coeff 1 (c * y ^ k) =
      (k : L) * (PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k) * logDerivAtZero y +
        PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k * logDerivAtZero c := by
  by_cases h0 : PowerSeries.coeff 0 c = 0
  · simp [hc h0]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hy h0
    simp only [logDerivAtZero, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow, map_pow,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rcases k with _ | k
    · field_simp
      simp
    · field_simp
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem taylor_log_ratio_identity : TaylorLogRatioIdentity := by
  intro L _ g a y hg hy hc
  have hsum := taylor_eval_add g a y
  rw [hg] at hsum
  constructor
  · have h := congrArg (PowerSeries.coeff 0) hsum
    simpa [map_sum, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h.symm
  · have h := congrArg (PowerSeries.coeff 1) hsum
    rw [map_zero, map_sum] at h
    simp_rw [coeff_one_mul_pow _ _ _ hy (hc _)] at h
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact h.symm

end ArithBounds.ProjectiveEstimates.LevelPolynomials
