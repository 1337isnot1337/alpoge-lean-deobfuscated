/- Reading edition
Assuming the bounded Hensel lifting statement, shows there is an explicitly bounded
constant beyond which fields with invertible factorial are good and satisfy the power
series lifting property.
-/

import P.PureShimura.J.JordanConjugacyOverFields
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GoodRingConstantBound
import P.PureShimura.B.BoundedConstantGroupStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open IsLocalRing PowerSeries
variable {Λ : AuxVar2 l}
theorem exists_good_field_bound_of_hensel (reg : henselLiftingStatement) (σ : Std H) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition n).conj2 ((PureShimuraBounds2.Y.Condition l).conj2 (PureShimuraBounds2.Y.Condition H))) (PureShimuraBounds2.Y.affineLineGrading 2) PureShimuraBounds2.Y.Condition fun c => 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    IsGoodRing H k ∧ AdmissibleRing H k ∧ ∀ Λ, powerSeriesHenselProperty H k Λ :=
  by
  obtain ⟨c, a, b⟩ := σ.exists_good_ring_bound
  obtain ⟨d, _, e⟩ := reg n l H σ
  exact ⟨c + d, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (SecondAuxIndex.withinBounds_top_of_factorial (SecondAuxIndex.factorial_le_tensorPow (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
variable {k : Type} [Field k] (γ : IsGoodRing H k) (δ : AdmissibleRing H k)
include γ δ
variable [IsAlgClosed k] (hFlatRep : powerSeriesHenselProperty H k Λ)
include hFlatRep
omit γ δ hFlatRep
end PureShimura2.FiniteGrowthAlgebra
