/- Reading edition
Defines a staged hypothesis block whose components successively supply ground data, local
rings, models, pairings and positivity, and shows it yields the full bundle of final
conclusions.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements

namespace ArithmeticCore.ValuedFunctionFields

structure PermutationEigenspaceBound : Prop where
  saturated_of_lift_base : FunctionFieldInputs
  degreeSub : FunctionFieldInputs → NormMeanDegreeAxioms
  ground : FunctionFieldInputs → NormMeanDegreeAxioms → GaussPointProperties
  loc : GlobalGeometryInputs → LocalModelInputs
  forms2 : GlobalGeometryInputs → LocalModelInputs → MainInputs2 ∧ (ImportedModelsCofinite → MainResults)
  construct : GlobalGeometryInputs → LocalModelInputs → MainInputs2 → ModelProperties ∧ BooleanVertexApprox ∧ (TransitivityStatement → ImportedModelsCofinite → SplitModelsExist)
  nodal : GlobalGeometryInputs → LocalModelInputs → MainInputs2 → ModelProperties → TransitivityStatement ∧ ImportedModelsCofinite
  trace : FunctionFieldInputs → NormMeanDegreeAxioms → ModelProperties → Approximation3 → SplitSectionDimension → MainResults → ImportedModelsCofinite → SplitModelsExist →
    DerivationLiftProperty ∧ DerivationValuationProperty ∧ DerivationNormBound ∧ DeltaQuadraticGrowth
  height : FunctionFieldInputs → NormMeanDegreeAxioms → ModelProperties → Approximation3 → MainResults → SplitModelsExist → DeltaQuadraticGrowth → HeightGrowthBounds
  taylorGaussNorm : FunctionFieldInputs → NormMeanDegreeAxioms → ModelProperties → BooleanVertexApprox → Approximation3 → MainResults → DerivationLiftProperty → DeltaQuadraticGrowth → HeightGrowthBounds → WittWeightAtLeast
  age : FunctionFieldInputs → NormMeanDegreeAxioms → ModelProperties → TransitivityStatement → SplitModelsExist → Approximation3 → MainResults → DerivationLiftProperty → DerivationNormBound →
    DerivationValuationProperty → DeltaQuadraticGrowth → HeightGrowthBounds → WittWeightAtLeast → Count2
  pair : FunctionFieldInputs → NormMeanDegreeAxioms → MainResults → DerivationLiftProperty → HeightGrowthBounds → Count2 → Core
  field : FunctionFieldInputs → DerivationLiftProperty → (Core → IntegralityCriterion) ∧ ModuliFieldBound ∧ GenericCurvesExist

structure GeometricResults : Prop where
  bound : IntegralityCriterion
  base11 : ModuliFieldBound
  lattice5 : GenericCurvesExist
  stability_of_bounds : SplitModelsExist
  connected : TransitivityStatement
  elimination4 : MainResults
  pairing : DerivationLiftProperty
  extension10 : DeltaQuadraticGrowth
  positivity : HeightGrowthBounds
  slope : WittWeightAtLeast
  forms2 : Approximation3
  kernel2 : SplitSectionDimension
  model : ModelProperties
  nodal : ImportedModelsCofinite

theorem PermutationEigenspaceBound.geometric_results (h : PermutationEigenspaceBound) : GeometricResults :=
  have c := h.saturated_of_lift_base
  have a := h.degreeSub c
  have G : GlobalGeometryInputs := ⟨c, a, h.ground c a⟩
  have K := h.loc G
  have W := (h.forms2 G K).1
  have S := h.construct G K W
  have n := h.nodal G K W S.1
  have b := (h.forms2 G K).2 n.2
  have s := S.2.2 n.1 n.2
  have t := h.trace c a S.1 W.forms2 W.kernel2 b n.2 s
  have p := h.height c a S.1 W.forms2 b s t.2.2.2
  have l := h.taylorGaussNorm c a S.1 S.2.1 W.forms2 b t.1 t.2.2.2 p
  have f := h.field c t.1
  ⟨f.1 (h.pair c a b t.1 p (h.age c a S.1 n.1 s W.forms2 b t.1 t.2.2.1 t.2.1 t.2.2.2 p l)), f.2.1, f.2.2, s, n.1, b,
    t.1, t.2.2.2, p, l, W.forms2, W.kernel2, S.1, n.2⟩

end ArithmeticCore.ValuedFunctionFields
