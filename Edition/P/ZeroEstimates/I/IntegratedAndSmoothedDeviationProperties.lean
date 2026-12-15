/- Reading edition
Establishes Lipschitz regularity and the Laplace transform for the integrated prime
deviation, plus finite additivity, finite-support exponential convergence, and a
quartic-kernel difference approximation for the smoothed deviation.
-/

module

public import P.ZeroEstimates.I.IntegratedDeviationLaplaceIdentities
public import P.ZeroEstimates.K.KernelIntegrabilityAndFiniteSumLinearity
public import P.ZeroEstimates.Q.QuarticKernelBoundAndFinitePrimeSums

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology NumberField


theorem exists_lipschitz_integratedDeviation {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ L : NNReal, LipschitzOnWith L (integratedDeviation a α) (Set.Ici 0) :=
  ⟨2, (lipschitz_integrated_deviation ha ha' hα hα').lipschitzOnWith⟩

theorem laplace_integratedDeviation {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (integratedDeviation a α t : ℂ) * Complex.exp (-s * t) =
      1 / s * (((s + 1) ^ 2)⁻¹ *
        ∑' p : Nat.Primes, (a p * Real.log p : ℂ) * (p : ℂ) ^ (-(s + 1)) - α / s) := by
  rw [laplace_integratedDeviation2 ha ha' hs, laplace_weightedPrimeSum_sub_const ha ha' hs,
    laplace_logWeightedPrimeSum ha ha' (w := s + 1)
      (by simp only [Complex.add_re, Complex.one_re]; linarith)]

theorem smoothedDeviation_diff_approx_kernel {a : ℕ → ℝ} {α : ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ C : ℝ, ∀ x x' : ℝ, 1 ≤ x → x ≤ x' →
      |smoothedDeviation a α (Real.log x') - smoothedDeviation a α (Real.log x) -
          ((∑' p : Nat.Primes, a p * Real.log p *
              (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x')) -
            4 * α * Real.log (x' / x))| ≤ C / x := by
  refine ⟨0, fun x x' hx hxx => ?_⟩
  rw [smoothedDeviation_sub_eq_primeSum ha ha' hα hα' hx hxx, sub_self, abs_zero, zero_div]

theorem smoothedDeviation_sum {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ} {α : ι → ℝ}
    (ha : ∀ i p, 0 ≤ a i p) (ha' : ∀ i p, a i p ≤ 1) (hα : ∀ i, 0 ≤ α i) (hα' : ∀ i, α i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    smoothedDeviation (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) t =
      ∑ i ∈ s, smoothedDeviation (a i) (α i) t := by
  have hL : ∀ i, LipschitzWith 2 (integratedDeviation (a i) (α i)) := fun i =>
    lipschitz_integrated_deviation (ha i) (ha' i) (hα i) (hα' i)
  unfold smoothedDeviation
  rw [show integratedDeviation (fun p => ∑ i ∈ s, a i p) (∑ i ∈ s, α i) =
      fun v => ∑ i ∈ s, integratedDeviation (a i) (α i) v from
    funext fun v => integratedDeviation_sum s a α v]
  exact expKernelTransform_sum s (fun k => by fin_cases k <;> norm_num) hL ht

theorem smoothedDeviation_limit_of_fin_supp {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (ha' : ∀ p, a p ≤ 1) (hfin : (Function.support a).Finite) :
    ∃ ℓ C : ℝ, ∀ t : ℝ, 1 ≤ t → |smoothedDeviation a 0 t - ℓ| ≤ C * t * rexp (-t) := by
  set s := hfin.toFinset
  refine ⟨smoothedDeviation a 0 0 + ∑ n ∈ s, (if n.Prime then
      a n * (Real.log n * (quarticKernelIntegral (1 / n) / 1)) else 0),
    5 * ∑ n ∈ s, Real.log n, fun t ht => ?_⟩
  have hTNonneg : 0 ≤ t := by linarith
  have hOneToExpBound := smoothedDeviation_sub_eq_primeSum ha ha' le_rfl zero_le_one (x := 1) (x' := rexp t)
    le_rfl (Real.one_le_exp hTNonneg)
  rw [Real.log_one, Real.log_exp] at hOneToExpBound
  have hPrimeSum : ∑' p : Nat.Primes, a p * Real.log p * (quarticKernelIntegral (1 / p) / 1 -
      quarticKernelIntegral (rexp t / p) / rexp t) =
      ∑ n ∈ s, if n.Prime then a n * (Real.log n * (quarticKernelIntegral (1 / n) / 1 -
        quarticKernelIntegral (rexp t / n) / rexp t)) else 0 := by
    rw [← tsum_primes_eq_finset_sum hfin]
    exact tsum_congr fun p => by ring
  have key : ∀ n : ℕ, (if n.Prime then a n * (Real.log n * (quarticKernelIntegral (1 / n) / 1 -
      quarticKernelIntegral (rexp t / n) / rexp t)) else 0) =
      (if n.Prime then a n * (Real.log n * (quarticKernelIntegral (1 / n) / 1)) else 0) -
      (if n.Prime then a n * (Real.log n * (quarticKernelIntegral (rexp t / n) / rexp t))
        else 0) := fun n => by
    split_ifs
    · ring
    · ring
  rw [hPrimeSum, Finset.sum_congr rfl fun n _ => key n, Finset.sum_sub_distrib] at hOneToExpBound
  have hS : smoothedDeviation a 0 t - (smoothedDeviation a 0 0 + ∑ n ∈ s,
      (if n.Prime then a n * (Real.log n * (quarticKernelIntegral (1 / n) / 1)) else 0)) =
      -∑ n ∈ s, (if n.Prime then
        a n * (Real.log n * (quarticKernelIntegral (rexp t / n) / rexp t)) else 0) := by
    linarith
  rw [hS, abs_neg, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have he : 0 < rexp t := Real.exp_pos t
  split_ifs with hn
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.one_lt.le
    have hy0 : 0 ≤ rexp t / n := div_nonneg he.le (by linarith)
    have hExpDivNLeExp : rexp t / n ≤ rexp t := div_le_self he.le hn1
    have hk := abs_quarticKernelIntegral_le            hy0 hExpDivNLeExp hTNonneg
    rw [abs_mul, abs_mul, abs_div, abs_of_pos he, abs_of_nonneg hl, Real.exp_neg]
    have hAbsALeOne : |a n| ≤ 1 := by rw [abs_of_nonneg (ha n)]; exact ha' n
    calc |a n| * (Real.log n * (|quarticKernelIntegral (rexp t / n)| / rexp t))
        ≤ 1 * (Real.log n * ((4 + t) / rexp t)) := by
          gcongr
      _ ≤ 5 * Real.log n * t * (rexp t)⁻¹ := by
          rw [one_mul, div_eq_mul_inv]
          have hi : 0 ≤ (rexp t)⁻¹ := inv_nonneg.mpr he.le
          nlinarith [mul_nonneg hl hi]
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl) hTNonneg) (Real.exp_pos _).le

end ZeroEstimates
