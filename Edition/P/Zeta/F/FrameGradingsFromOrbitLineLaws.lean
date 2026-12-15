/- Reading edition
Combines realization, renaming, base, congruence, pullback, cancellation, approximation,
extension, digit shear and grading statements to prove that admissible schemes admit frame
gradings from orbit lines.
-/

module

public import P.Zeta.F.FrameCombinationLawStatements
public import P.Zeta.T.TransportedGradingSpecifications
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

theorem scheme_combination_exists_of_realization_laws (data : RealizationExistenceOfOrbitLines) (hColumnData : CoordinateRenamingSpec) (move : RealizedLineCompatibilityOfRenaming) (base : RealizedCombinationIdentity)
    (congr : RealizedCombinationCongruence) (hEquivariant : RealizedCombinationRenaming) (names : IntegralMatrixBasisRealization) (pull : RealizedCombinationIntegralPullback) (eval_pairing_cancels : TransportedGradingStepCancellation)
    (hTransported : TransportedGradingTorusLimit) (remove_basic_tensor : CommonGradingForExtendedFamilies) (shearMatrix : SchemeShearInvariance) (second : CompatibleGradingForLinearCombination) (hFiltrationRenaming : CoordinateHyperplaneValueAndSupport)
    (grading_rep : CompatibleGradingRenaming) : SchemeCombinationExistenceOfOrbitLines := by
  intro _ moveInput lines p _ _ W _ D S U lam m hU hI ok
  have hMoved : RealizedLineRenamingCompatibility := move moveInput
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨realizedCombination R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base hColumnData p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a hDataZ hPullInput hw
    exact pull hColumnData hMoved names p W D S U lam m hU hI ok R Z L w a hDataZ hPullInput hw
  · intro A σ _ _ _ Z w a g hDataZ hw
    exact hEquivariant hColumnData hMoved p W D S U lam m hU hI ok R Z w a g hDataZ hw
  · intro A σ _ _ _ Z w w' a hDataZ hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a hDataZ hw hc
  · intro A _ _ Z l hDataZ
    have e0 : (1 : LinearGroup p m).1 (basisVector 0) = basisVector 0 := rfl
    have e1 : modularAction (1 : LinearGroup p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, rename2 (coordinateRenaming m Z) (coordForm (Function.Embedding.refl ℕ) ((1 : LinearGroup p m).1 (basisVector (positiveIndexEmbedding A k)))) = Z k :=
      hColumnData p m Z hDataZ
    exact ⟨_, eval_pairing_cancels p W D S U lam m hU hI ok R Z _ 1 l hDataZ e0 e1 spec,
      hTransported hColumnData hMoved p W D S U lam m hU hI ok R Z _ 1 l hDataZ e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' hDataZ hZ'
    exact remove_basic_tensor hColumnData hMoved eval_pairing_cancels hTransported hFiltrationRenaming grading_rep p W D S U lam m hU hI ok R Z Z' hDataZ hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact shearMatrix p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second hColumnData hMoved eval_pairing_cancels hTransported hFiltrationRenaming grading_rep p W D S U lam m hU hI ok R ι i l c hc

end ZetaTheory.WittFrameConstruction.WittCoordinates2
