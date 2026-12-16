/- Reading edition
Defines an irreducible Chow form by requiring its zeros over algebraically closed
extensions to encode hyperplanes meeting the projective locus of the given point.
-/

import P.AdditionalResults.P.PolarizedDynamicsDivisorsAndOrbits
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField Filter ArithmeticBackground
noncomputable section
variable {k Ψ Ω L ι : Type} [Field k] [Field Ψ] [Field Ω] [Field L] [Fintype ι]

def ForAllHomogeneousData (Ψ : Type) [Field Ψ] [Algebra Ψ Ω] [Algebra Ψ L] (y : ι → Ω) (z : ι → L) : Prop :=
  ∀ (m : ℕ) (P : MvPolynomial ι Ψ), P.IsHomogeneous m → aeval y P = 0 → aeval z P = 0

def IsChowForm [Algebra Ψ Ω] (y : ι → Ω) (m : ℕ) (C : MvPolynomial (Fin (m + 1) × ι) Ψ) : Prop :=
  Irreducible C ∧ ∀ (L : Type) [Field L] [Algebra Ψ L] [IsAlgClosed L] (u : Fin (m + 1) × ι → L),
    aeval u C = 0 ↔ ∃ z : ι → L, z ≠ 0 ∧ ForAllHomogeneousData Ψ y z ∧ ∀ a, ∑ i, u (a, i) * z i = 0

end
end BoundContext
