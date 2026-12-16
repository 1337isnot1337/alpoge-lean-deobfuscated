/- Reading edition
Derives the product datum bound from a generator input and growth function, then combines
it with the Lie, auxiliary and lifting inputs to prove the main statement unconditionally.
-/

import P.SpecialSubvarieties.B.BoundedDatumMonotonicityAndAssembly
import P.SpecialSubvarieties.P.ProductDatumHeightBounds

set_option autoImplicit false
namespace ShimuraComponentBounds.BoundedDatumAssembly
open PureShimura2 MixedShimura3
theorem ground_statement_of_decomposition (pd : LinearGroup.ProductDatumExists) (F : ℕ → ℕ) (g : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) : boundedProductDatum F := fun D D' R a b =>
  let ⟨E, e, h⟩ := pd D D'; ⟨E, e, h, isBoundedDatum_mono4 (ShimuraComponentBounds.DomainPointBounds.bounded_product_datum3 h a b) (PureShimuraBounds2.K.le_affineLineGrading_of_le (PureShimuraBounds2.K.scaleOfGrowthBound g a.1) (R + R) 1)⟩
theorem main_statement_of_inputs2 (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (l1 : SpecialSubvarietyAxioms) (hRelation3 : MixedShimura2.growthFunctionExists 8) (al : MixedCoordinateModels.SliceSubvarietyAndDimension 8)
    (fa : ∀ S, uniformKernelLevelBound S → ∀ g M, ZilberPink3.logT 8 g M → ∀ i : LayeredIndex g M, Nonempty (QuasiperiodicLift S i)) : BranchAssembly :=
  main_of_inputs_and_product_bound a x y l1 hRelation3 al fa (ground_statement_of_decomposition y.pd)
end ShimuraComponentBounds.BoundedDatumAssembly
