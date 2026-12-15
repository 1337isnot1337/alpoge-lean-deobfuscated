/- Reading edition
Defines the kernel (1−max(1−y,0)⁴)/y and its integral, and formulates gap conditions
bounding kernel‑weighted prime log sums by 4·log(x′/x) plus a power‑saving error, plus a
smoothed transform.
-/

module

public import P.ZeroEstimates.I.IntegratedPrimeSumError
public import P.ZeroEstimates.F.FiniteExponentialKernelTransforms

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

noncomputable def quarticKernel (y : ℝ) : ℝ :=
  (1 - (max (1 - y) 0) ^ 4) / y

noncomputable def quarticKernelIntegral (y : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..y, quarticKernel u

def PrimeKernelDifferenceBound (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    ∑ p ∈ S, Real.log p *
        (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') ≤
      4 * Real.log (x' / x) + C * x ^ (-δ)

def boxKernelGapTruncated (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x, ∃ Z ≥ x' ^ 2,
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (quarticKernelIntegral (x / p) / x - quarticKernelIntegral (x' / p) / x') ≤
      4 * Real.log (x' / x) + C * x ^ (-δ)

noncomputable def smoothedKernelTransform : ℝ → ℝ :=
  expKernelSumTransform ![12, -24, 12] ![1, 2, 3] logPrimeErrorPrimitive

end ZeroEstimates
