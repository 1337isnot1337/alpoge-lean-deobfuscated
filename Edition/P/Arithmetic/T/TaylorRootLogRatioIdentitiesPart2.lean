/- Reading edition
Extracts the constant and linear coefficients of a Taylor expansion at a power series root
to derive two vanishing sums involving logarithmic derivatives.
-/

module
public import P.Arithmetic.P.PowerSeriesRootBoundAssemblyPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open Polynomial ArithmeticCore.One

private lemma eval_add_eq_sum_hasse_deriv {R : Type} [CommRing R] (g : R[X]) (a y : R) :
    g.eval (a + y) = ∑ k ∈ Finset.range (g.natDegree + 1), (hasseDeriv k g).eval a * y ^ k := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
  simp only [taylor_coeff]

private lemma coeff_one_mul_pow_eq_log_deriv {L : Type} [Field L] (c y : PowerSeries L) (k : ℕ)
    (hy : PowerSeries.coeff 0 y ≠ 0) (hc : PowerSeries.coeff 0 c = 0 → c = 0) :
    PowerSeries.coeff 1 (c * y ^ k) =
      (k : L) * (PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k) * logDerivativeAtZero y +
        PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k * logDerivativeAtZero c := by
  by_cases h0 : PowerSeries.coeff 0 c = 0
  · simp [hc h0]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hy h0
    simp only [logDerivativeAtZero, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow, map_pow,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rcases k with _ | k
    · field_simp
      simp
    · field_simp
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem taylor_log_ratio_identity : TranslatedRootLogDerivIdentity := by
  intro L _ g a y hg hy hc
  have hsum := eval_add_eq_sum_hasse_deriv g a y
  rw [hg] at hsum
  constructor
  · have h := congrArg (PowerSeries.coeff 0) hsum
    simpa [map_sum, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h.symm
  · have h := congrArg (PowerSeries.coeff 1) hsum
    rw [map_zero, map_sum] at h
    simp_rw [coeff_one_mul_pow_eq_log_deriv _ _ _ hy (hc _)] at h
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact h.symm

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
