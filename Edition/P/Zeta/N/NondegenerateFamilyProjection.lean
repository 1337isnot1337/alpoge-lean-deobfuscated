/- Reading edition
Shows that evaluating a nondegenerate finite family at any fixed index gives a
nondegenerate coordinate when the target is finite and nonempty.
-/

module

public import P.Zeta.B.BinomialShellPointDefinitions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.BinomialConeFamilies

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

theorem nondegenerate_coord12 {𝔅 Γ : Type} [Fintype 𝔅] [DecidableEq 𝔅] [Fintype Γ] [Nonempty Γ] {Z : SampleDomain → 𝔅 → Γ}
    (hDataZ : Uniform2 Z) (β : 𝔅) : Uniform2 fun ω => Z ω β :=
  ((nondegenerate_family_iff (E := fun α ω => Z ω α)).1 hDataZ).1 β

end ZetaTheory.GridApproximation.BinomialConeFamilies
