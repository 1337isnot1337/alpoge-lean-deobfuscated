/- Reading edition
Defines nonvanishing of Dirichlet L-functions to the right of the critical line with the
principal exception, and the critical strip formulation of GRH.
-/

module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

@[expose] public section

namespace ZeroEstimates

def dirichletZeroFreeRightHalfPlane : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
    χ.LFunction s ≠ 0

def GeneralizedRiemannHypothesis : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 0 < s.re → s.re < 1 →
    χ.LFunction s = 0 → s.re = 1 / 2

end ZeroEstimates
