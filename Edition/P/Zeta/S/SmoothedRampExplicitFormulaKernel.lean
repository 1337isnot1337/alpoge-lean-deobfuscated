/- Reading edition
Defines a piecewise-linear ramp cutoff on [ξ, ξ+h], its Mellin-type kernel ((ξ+h)^{s+1} −
ξ^{s+1})/(h s(s+1)), and the smoothed explicit-formula integrand using logarithmic
derivatives.
-/

module

public import P.Zeta.C.ClassWeightedVonMangoldt
public import P.Zeta.F.FrobeniusLogDerivativeData
public import Mathlib.Analysis.Calculus.LogDeriv

@[expose] public section

namespace ZetaTheory

open Complex

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

noncomputable def rampCutoff (ξ h x : ℝ) : ℝ :=
  max 0 (min 1 ((ξ + h - x) / h))

noncomputable def rampMellinKernel (ξ h : ℝ) (s : ℂ) : ℂ :=
  (((ξ + h : ℝ) : ℂ) ^ (s + 1) - ((ξ : ℝ) : ℂ) ^ (s + 1)) / ((h : ℂ) * s * (s + 1))

noncomputable def LogDerivDecomposition.smoothedExplicitIntegrand (D : LogDerivDecomposition sh) (σ : G) (ξ h : ℝ) (s : ℂ) : ℂ :=
  (1 / ((Fintype.card G : ℂ) * (s - 1)) - ∑ k, D.coef σ k * logDeriv (D.fn k) s) *
    rampMellinKernel ξ h s

end ZetaTheory
