/- Reading edition
Expresses the Laplace transform of the smoothed kernel transform on the open strip 0 < Re
s < 1 as a three-pole partial fraction combination and records simple pole analyticity
away from the pole.
-/

module

public import P.ZeroEstimates.P.PrimeSumIntegralComparison
public import P.ZeroEstimates.N.NonnegativeLaplaceAbscissaExtension
public import P.ZeroEstimates.R.RiemannZetaRealRayNonvanishing

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem one_two_three_pos : ∀ k, 0 < (![1, 2, 3] : Fin 3 → ℝ) k := by
  intro k
  fin_cases k <;> norm_num

theorem laplace_smoothed_kernel_transform {L : NNReal} (hL : LipschitzOnWith L logPrimeErrorPrimitive (Ici 0))
    {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    ∫ t in Ioi (0 : ℝ), (smoothedKernelTransform t : ℂ) * Complex.exp (-s * t) =
      12 * ((∫ t in Ioi (0 : ℝ), (logPrimeErrorPrimitive t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (logPrimeErrorPrimitive t : ℂ) * Complex.exp (-1 * t)) / (1 - s) -
        24 * ((∫ t in Ioi (0 : ℝ), (logPrimeErrorPrimitive t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (logPrimeErrorPrimitive t : ℂ) * Complex.exp (-2 * t)) / (2 - s) +
        12 * ((∫ t in Ioi (0 : ℝ), (logPrimeErrorPrimitive t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (logPrimeErrorPrimitive t : ℂ) * Complex.exp (-3 * t)) / (3 - s) := by
  have hsr : ∀ k, s ≠ ((![1, 2, 3] : Fin 3 → ℝ) k : ℂ) := by
    intro k hk
    have h2 := congrArg Complex.re hk
    fin_cases k <;> simp at h2 <;> linarith
  have h1 := laplace_exp_kernel_sum (a := ![12, -24, 12]) one_two_three_pos hL hs hsr
  simp only [Fin.sum_univ_three] at h1
  simp only [smoothedKernelTransform]
  rw [h1]
  simp
  ring

theorem analytic_at_const_div_sub {a k s : ℂ} (hs : k - s ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => a / (k - z)) s :=
  analyticAt_const.div (analyticAt_const.sub analyticAt_id) hs

end ZeroEstimates
