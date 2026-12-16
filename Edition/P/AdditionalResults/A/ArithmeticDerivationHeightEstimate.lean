/- Reading edition
Formulates a height estimate for expressions built from derivations of algebraic
coordinate families, with an error depending on the number field degree and discriminant.
-/

import P.AdditionalResults.L.LogWronskianPlaceMassBounds

set_option autoImplicit false

noncomputable section
namespace SupplementaryConditions
open IntermediateField BoundContext ArithmeticBackground

def derivationHeightEstimate : Prop := ∀ (Ω B : Type) [Field Ω] [Algebra Qbar Ω] [Fintype B] (n : ℕ) (D : Fin n → Derivation Qbar Ω Ω)
  (y : Fin n → Ω) (u : B → Fin n → Ω), (∀ a b, D a (y b) = if a = b then 1 else 0) → (∀ β, logJacobianDet2 D (u β) ≠ 0) →
  (∀ β i, IsAlgebraic (adjoin Qbar (Set.range y)) (u β i)) → ∀ ε : ℝ, 0 < ε →
    (∀ β, logJacobianDet2 D (u β) ∈ Subfield.closure (Set.range (frameCoords y u))) ∧
    ∃ G : Finset Ω, (∀ g ∈ G, g ∈ Subfield.closure (Set.range (frameCoords y u))) ∧ ∃ C : ℕ, ∀ (F : Type) [Field F]
      [NumberField F] (z : ArithmeticCore.V.RationalPoint2 Ω F), (∀ g ∈ G, g ∈ z.A) → ∀ a b,
        weightedPlaceSum2 (fun w => Real.log (norm2 w)) (fun β => z.val (logJacobianDet2 D (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * Height.logHeight (fun o => z.val (frameCoords y u o)) +
            C * (Module.finrank ℚ F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr F : ℝ)|)

end SupplementaryConditions
