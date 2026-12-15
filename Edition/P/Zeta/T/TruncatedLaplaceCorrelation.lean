/- Reading edition
Defines the truncated Laplace transform of a function on [0,T] and a group-twisted
transform pairing values at z and −z, matching the Laplace transform of a shifted
autocorrelation sum.
-/

module

public import P.Zeta.L.LogDerivativePairingDefinitions
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums

@[expose] public section

namespace ZetaTheory.ExplicitFormula

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

noncomputable def truncatedLaplace (T : ℝ) (F : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (z * u)

noncomputable def shiftedCorrelation (T : ℝ) (F : G → ℝ → ℝ) (σ : G) (y : ℝ) : ℝ :=
  ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ (u - y) * F (σ * τ) u

noncomputable def twistedCorrelationTransform (T : ℝ) (F : G → ℝ → ℝ) (σ : G) (z : ℂ) : ℂ :=
  ∑ τ : G, truncatedLaplace T (F (σ * τ)) z * truncatedLaplace T (F τ) (-z)

end ZetaTheory.ExplicitFormula
