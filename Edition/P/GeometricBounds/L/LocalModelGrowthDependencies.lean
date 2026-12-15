/- Reading edition
Defines the hypotheses for analytic models, marked section coordinates, valuation
thresholds and integral models, then combines these intermediate results into a local
model growth statement.
-/

import P.GeometricBounds.M.MarkedModelSpecializationAndScaling

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2
open Genus2.LocalModelGrowth

structure IsChartAtlas : Prop where
  hDiscCompat : DiscAndPullbackCompatibility
  cells : Genus2.LaurentFiltrations.CellDecomposition
  hPointEval : PointEvaluationProperties2
  hMarked5 : MarkedSectionAndScalingProperties
  nonempty_data : MeromorphicGermFieldExists
  exists_setup : MeromorphicGermFieldProperties
  exists_step : LogGrowthOfLift
  local_family : FiniteTypeHolomorphicRealization
  basis_change_specialises : BasisChangeSpecialises
  filtration_spec : CompleteFamilyStable

def AnalyticModelFromInputs : Prop := IsChartAtlas → AnalyticModelFromGerm

def MarkedBaseChangeFromInputs : Prop := IsChartAtlas → MarkedSectionBaseChange

def SectionCoordinatesFromBaseChange : Prop := IsChartAtlas → MarkedSectionBaseChange → SectionFamilyCoordinateProperties

def ScalingThresholdFromCoordinates : Prop := IsChartAtlas → SectionFamilyCoordinateProperties → SectionScalingValuationThreshold

def IntegralModelFromInputs : Prop := IsChartAtlas → IntegralModelFromScalingThreshold

def UnitScaleModelFromInputs : Prop := IsChartAtlas → GoodIntegralModelAtUnitScale

def LocalModelGrowthAssembly : Prop := IsChartAtlas → AnalyticModelFromGerm → MarkedSectionBaseChange → SectionFamilyCoordinateProperties → SectionScalingValuationThreshold → IntegralModelFromScalingThreshold →
    GoodIntegralModelAtUnitScale → ModelGrowthFromLocalMap

structure AuxiliaryParameterEstimates : Prop where
  base_finite : AnalyticModelFromInputs
  sep_closure : MarkedBaseChangeFromInputs
  galois_action : SectionCoordinatesFromBaseChange
  fixed_field : ScalingThresholdFromCoordinates
  norm_map2 : IntegralModelFromInputs
  trace_map : UnitScaleModelFromInputs
  model_growth_from_local_map : LocalModelGrowthAssembly

theorem AuxiliaryParameterEstimates.top (h : AuxiliaryParameterEstimates) (localInputs : IsChartAtlas) : ModelGrowthFromLocalMap := by
  have base_finite : AnalyticModelFromGerm := h.base_finite localInputs
  have sep_closure : MarkedSectionBaseChange := h.sep_closure localInputs
  have galois_action : SectionFamilyCoordinateProperties := h.galois_action localInputs sep_closure
  have fixed_field : SectionScalingValuationThreshold := h.fixed_field localInputs galois_action
  have norm_map2 : IntegralModelFromScalingThreshold := h.norm_map2 localInputs
  have trace_map : GoodIntegralModelAtUnitScale := h.trace_map localInputs
  have model_growth_from_local_map : ModelGrowthFromLocalMap := h.model_growth_from_local_map localInputs base_finite sep_closure galois_action fixed_field
    norm_map2 trace_map
  exact model_growth_from_local_map

end ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2
