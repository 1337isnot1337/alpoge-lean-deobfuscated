/- Reading edition
Proves the coordinate renaming specification. Uniform coordinate forms are renamed
to the given tagged coordinate functions. Warning:
`nondegenerate_coord_forms_of_embedding` and `same_law_of_nondegenerate` concern
uniformity. `WittCoordinates2` and `rename2` carry archive suffixes.
-/

module

public import P.Zeta.O.OrbitLineAndTaggedTransportStatements
public import P.PrimeCoordinates.S.SignedCoordinateSumPolarCone
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (LevelVector LinearGroup basisVector)

theorem coordinate_renaming_spec : CoordinateRenamingSpec := by
  intro p _ _ m A _ _ Z hZSpec
  have names : PrimeCoordinates.Uniform2 fun ω k =>
      coordForm (Function.Embedding.refl ℕ) (basisVector (positiveIndexEmbedding A k) : LevelVector p m) ω :=
    PrimeCoordinates.ShearSymmetry.nondegenerate_coord_forms_of_embedding (Function.Embedding.refl ℕ) (1 : LinearGroup p m) (positiveIndexEmbedding A)
  obtain ⟨g, hg⟩ := PrimeCoordinates.conj' names.1 hZSpec.1 (PrimeCoordinates.Locality.same_law_of_nondegenerate names hZSpec)
  have ex : ∃ g : finiteRenamingGroup, ∀ k, rename2 g (coordForm (Function.Embedding.refl ℕ) (basisVector (positiveIndexEmbedding A k) : LevelVector p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold coordinateRenaming
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end ZetaTheory.WittFrameConstruction.WittCoordinates2
