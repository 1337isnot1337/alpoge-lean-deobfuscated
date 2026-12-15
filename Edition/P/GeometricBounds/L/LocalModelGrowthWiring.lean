/- Reading edition
Defines the implication interfaces connecting meromorphic germ, ramified splitting,
basis-change descent, specialization, section-family, scaling-size, and valuation-model
steps, and wires the bundled components to deduce the local-map model growth statement.
-/

import P.GeometricBounds.L.LocalModelGrowthInterfaces

namespace ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth
open LaurentFiltrations (CellDecomposition)
open RootMonodromy (monicPolynomialRootFacts puiseuxRootParametrization)

def LogGrowthValuationStep : Prop := MeromorphicGermFieldProperties → LogGrowthOfLift

def FiniteExtensionSplitStep : Prop := monicPolynomialRootFacts → puiseuxRootParametrization → MeromorphicGermFieldProperties → FiniteExtensionRamifies

def BasisChangeDescentStep : Prop := CellDecomposition → BasisChangeSpecialises

def FiniteSpecializationStep : Prop := CellDecomposition → MeromorphicGermFieldProperties → FiniteTypeHolomorphicRealization → BasisChangeSpecialises → ImportedModelRealization

def SectionFamilyExistenceStep : Prop := CellDecomposition → FiniteExtensionRamifies → CompleteFamilyStable

def SectionFamilyFormsStep : Prop := CellDecomposition → CompleteFamilyStable → Approximation3

def ScalingSizeBoundStep : Prop := Approximation3 → Size2

def ScaledValuationModelStep : Prop := CellDecomposition → ScaledIntegralModelExists

def IntegralValuationModelStep : Prop := CellDecomposition → GrowthGivesSmoothReduction

def AssemblyFromGeometricEstimates : Prop := DiscAndPullbackCompatibility → CellDecomposition → MeromorphicGermFieldExists → MeromorphicGermFieldProperties → LogGrowthOfLift → ImportedModelRealization → CompleteFamilyStable → Approximation3 → Size2 → ScaledIntegralModelExists → GrowthGivesSmoothReduction → ModelGrowthFromLocalMap

structure AuxiliaryParameterEstimates : Prop where
  universalCover : MeromorphicGermFieldExists
  germFacts2 : MeromorphicGermFieldProperties
  logGrowth : LogGrowthValuationStep
  hGenusPair : FiniteExtensionSplitStep
  sectionGerm : FiniteTypeHolomorphicRealization
  basisChange2 : BasisChangeDescentStep
  finiteSpecialization : FiniteSpecializationStep
  completeFamily : SectionFamilyExistenceStep
  forms2 : SectionFamilyFormsStep
  size : ScalingSizeBoundStep
  hCellCondition : ScaledValuationModelStep
  hCellCompat : IntegralValuationModelStep
  model_growth_from_local_map : AssemblyFromGeometricEstimates

theorem model_growth_of_auxiliary_bundle (hDiscCompat : DiscAndPullbackCompatibility) (cells : CellDecomposition) (hCells : monicPolynomialRootFacts) (puiseux_root_parametrization : puiseuxRootParametrization) (h : AuxiliaryParameterEstimates) :
    ModelGrowthFromLocalMap := by
  have universalCover : MeromorphicGermFieldExists := h.universalCover
  have germFacts2 : MeromorphicGermFieldProperties := h.germFacts2
  have logGrowth : LogGrowthOfLift := h.logGrowth germFacts2
  have hGenusPair : FiniteExtensionRamifies := h.hGenusPair hCells puiseux_root_parametrization germFacts2
  have sectionGerm : FiniteTypeHolomorphicRealization := h.sectionGerm
  have basisChange2 : BasisChangeSpecialises := h.basisChange2 cells
  have finiteSpecialization : ImportedModelRealization := h.finiteSpecialization cells germFacts2 sectionGerm basisChange2
  have completeFamily : CompleteFamilyStable := h.completeFamily cells hGenusPair
  have forms2 : Approximation3 := h.forms2 cells completeFamily
  have size : Size2 := h.size forms2
  have hCellCondition : ScaledIntegralModelExists := h.hCellCondition cells
  have hCellCompat : GrowthGivesSmoothReduction := h.hCellCompat cells
  have model_growth_from_local_map : ModelGrowthFromLocalMap := h.model_growth_from_local_map hDiscCompat cells universalCover germFacts2 logGrowth finiteSpecialization completeFamily forms2 size hCellCondition hCellCompat
  exact model_growth_from_local_map

end ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth
