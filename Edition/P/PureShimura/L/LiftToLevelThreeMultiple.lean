/- Reading edition
Defines the condition that every point of a chart at level dividing 3M lifts to a chart at
level 3M through an over-map, for M coprime to p.
-/

import P.PureShimura.U.UnitPreservingTranslationConditions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.normProduct

variable {p : ℕ} [Fact p.Prime] {v : Place2 p} {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData}
def DimensionUltraproduct (𝒜 : ∀ M, Set (GaussianRayAgreement v C s M)) : Prop := ∀ L M, L ∣ 3 * M → M.Coprime p → ∀ b ∈ 𝒜 L, ∀ x' y E', b.On2 x' y E' →
  ∃ a ∈ 𝒜 (3 * M), ∃ x η c, (∃ E, a.On2 x y E) ∧ RingHom.comp x η = x' ∧ Over a b η c 1

end PureShimura2.normProduct
