/- Reading edition
Defines explicit arithmetic exponents, step counts, logarithmic step sizes, and
prime-aligned or shifted extended grid points used to parameterize quantitative
number-field estimates.
-/

module

public import P.Zeta.Z.ZeroDensitySetupRecords

@[expose] public section

noncomputable section

namespace ZetaTheory.PrimeScaleAux

open ZeroEstimates

def primeBaseExponent (a : ℝ) (cH : ℕ) : ℝ := (a + 12) * cH + 10 * (a + 8)

def scaleBoundZ (d q₀ : ℕ) (x a : ℝ) : ℝ := (q₀ : ℝ) ^ (10 * d) * x ^ (4 * (a + 30))

def gridStepFactor (x a : ℝ) : ℕ := ⌈x ^ (2 * (a + 30))⌉₊

def primeLogSteps (x a : ℝ) (P : ℕ) : ℕ := ⌈Real.log P * x ^ (a + 30)⌉₊

def totalGridSteps (x a : ℝ) (q₀ P : ℕ) : ℕ := primeLogSteps x a P + ⌈3 * primeLogSteps x a P * Real.log q₀ / Real.log P⌉₊

def primeGridStep (x a : ℝ) (P : ℕ) : ℝ := Real.log P / (gridStepFactor x a * primeLogSteps x a P)

def scaledProductDivCube (h x : ℝ) (q₀ : ℕ) : ℝ := h * x / (q₀ : ℝ) ^ 3

def primeAlignedGrid (x a h : ℝ) (q₀ P : ℕ) (hβ : 0 < scaledProductDivCube h x q₀) (hη : 0 < primeGridStep x a P)
    (eta_le_one_div_fifty : primeGridStep x a P ≤ 1 / 50) : ExtendedGridPoint :=
  ⟨scaledProductDivCube h x q₀, primeGridStep x a P, gridStepFactor x a * totalGridSteps x a q₀ P, hβ, hη, eta_le_one_div_fifty⟩

def primePowerThreshold (lo : ℝ) (P : ℕ) : ℕ := ⌈Real.log (lo ^ 2) / Real.log P⌉₊

def shiftStepCount (x η' : ℝ) (q₀ : ℕ) : ℕ := ⌈Real.log ((q₀ : ℝ) ^ 2 / x) / η'⌉₊

def refinedGridPoint (x η' h : ℝ) (q₀ K₁ : ℕ) (hh : 0 < h) (hη : 0 < η') (eta_le_one_div_fifty : η' ≤ 1 / 50) : ExtendedGridPoint :=
  ⟨h * Real.exp (-(shiftStepCount x η' q₀ * η')), η', shiftStepCount x η' q₀ + K₁, mul_pos hh (Real.exp_pos _), hη, eta_le_one_div_fifty⟩

end ZetaTheory.PrimeScaleAux
