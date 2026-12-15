/- Reading edition
States that generators of the coordinate ring together with an algebraic number land in a
field extension of bounded relative degree with bounded heights, uniformly over the data.
-/

import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.Z.ZilberPinkReductionStatementsPart3

set_option autoImplicit false
namespace PureShimuraBounds2.QuantitativeReduction
open PureShimura2 PureShimura2.TangentSymplecticCorrespondence PureShimuraBounds2.Y
def boundedGeneratorFieldStatement [TenVarPoly] : Prop := ∀ {D : Datum2} {C : D.ThetaFamilyData} (s : LatticeModel.TaggedSlotIndex) {K N} (g : normProduct.GlobalChartModel C s.s K N) [FiniteDimensional ℚ K] {ζ : ℂ}, IsAlgebraic ℚ ζ →
  let S := (Condition C).conj2 ((Condition s).conj2 ((Condition g).conj2 (Condition ζ)))
  ExponentVector S (affineLineGrading 1) Condition fun n : ℕ => ExponentVector S (affineLineGrading 1) Condition fun c : ℕ => ∃ r : Fin n → g.R,
    (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.On2 x y E → C.Support2 k y →
      C.HasIntegralHeightBound k y η → ∃ k' : H.ComplexSubfield, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
        ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ HasBoundedDenominator2 (c * (η + 1)) (i.elim ζ (x ∘ r))
end PureShimuraBounds2.QuantitativeReduction
