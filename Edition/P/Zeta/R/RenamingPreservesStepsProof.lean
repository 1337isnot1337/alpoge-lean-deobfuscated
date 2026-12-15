/- Reading edition
Proves that renamings act additively on filtrations and preserve step cancellation for
gradings whose up and down parts they fix.
-/

module

public import P.Zeta.S.SwapRenamingOrbitInterfaces
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.Auxiliary.E.EquivariantModelPermutationAction
public import P.Auxiliary.D.DimensionPreservingHomTransfer
public import P.Auxiliary.F.FiltrationConeAndOppositePairs

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (ResidueClosureModel)

theorem renaming_preserves_steps : RenamingPreservesAddAndCancellation := by
  intro p _ _ W h
  refine ⟨fun x y => EquivariantModel.actOn_add _ h x y, fun n x hu hd hx => ?_⟩
  have hEquivImage := FiniteRankModel.mapFiltration_cancelsOnSteps_iff _ (W.hActDim h Unit) n.of_equiv2 hx
  change Filtration2.CancelsOnSteps (h • n.up) (h • n.down2) (h • x) at hEquivImage
  rwa [hu, hd] at hEquivImage

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
