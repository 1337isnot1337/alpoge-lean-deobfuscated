/- Reading edition
Defines the relative degree of a point in a polarized dynamical system over an
intermediate field as the supremum of field extension degrees over linear projections of
the base coordinates.
-/

import P.AdditionalResults.V.ValuationsFieldDegreesAndSpecialization
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext.PolarizedDynamicalSystem
open MvPolynomial IntermediateField Filter ArithmeticBackground
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] (S : PolarizedDynamicalSystem k) {Ω : Type} [Field Ω] [Algebra k Ω]

def degree4 (Ψ : IntermediateField k Ω) (y : S.ι → Ω) : ℕ := sSup {N | ∃ (m : ℕ) (u : Fin m → Ω), translateWitt Ψ (Set.range y) = m ∧
  (∀ a, u a ∈ Submodule.span k (Set.range fun i => y (.inl i))) ∧
    N = (Ψ ⊔ adjoin k (Set.range u)).relfinrank (Ψ ⊔ S.kerFixedField y)}
