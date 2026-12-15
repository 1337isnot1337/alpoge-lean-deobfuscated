/- Reading edition
Constructs the bin-wise target approximant by defining bin scale parameters, selected
profiles, damped block functions, integral-matched bin coefficients, their finite sum over
R bins, and an auxiliary scaling constant.
-/

module

public import P.Zeta.T.TargetBlockApproximationDefinitions

@[expose] public section

namespace ZetaTheory.TargetApprox

variable {G : Type*} [Group G] [Fintype G]

noncomputable def binScale (ε T Δ : ℝ) (r : ℕ) : ℕ :=
  ⌈Real.exp (ε * T) * (2 * ε * T / (2 * ε * T + r * Δ)) * Real.exp ((r : ℝ) * Δ / 2) / ε⌉₊

noncomputable def binProfile (φ : G → ℕ → ℕ → ℕ → ℝ) (ε T Δ : ℝ) (τ : G) (r : ℕ) : ℕ → ℝ :=
  φ τ ⌊(r : ℝ) * Δ⌋₊ (binScale ε T Δ r)

noncomputable def binBlockFn (φ : G → ℕ → ℕ → ℕ → ℝ) (η β ε T Δ : ℝ) (τ : G) (r : ℕ) : ℝ → ℝ :=
  dampedBlockSum η β ((r : ℝ) * Δ) Δ (binProfile φ ε T Δ τ r)

noncomputable def binCoeff (φ : G → ℕ → ℕ → ℕ → ℝ) (η β ε T Δ γ : ℝ) (ψ : G → ℂ) (τ : G)
    (r : ℕ) : ℝ :=
  (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ (2 * ε * T) T τ u) /
    ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, binBlockFn φ η β ε T Δ τ r u

noncomputable def binApproximant (φ : G → ℕ → ℕ → ℕ → ℝ) (η β ε T Δ γ : ℝ) (ψ : G → ℂ) (R : ℕ) :
    G → ℝ → ℝ :=
  fun τ u => ∑ r ∈ Finset.range R, binCoeff φ η β ε T Δ γ ψ τ r * binBlockFn φ η β ε T Δ τ r u

noncomputable def approxScaleConst (ε T Δ c1 : ℝ) : ℝ :=
  Real.exp (ε * T) * c1 / (40 * Δ * ε)

end ZetaTheory.TargetApprox
