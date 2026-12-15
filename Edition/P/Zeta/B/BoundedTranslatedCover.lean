/- Reading edition
States a bounded cover property for frame combination data with compatible filtrations on
admissible windows, under hypotheses matching generators with extended representations.
-/

module
public import P.Zeta.T.TranslationSectionSpecification
public import P.Zeta.R.ReversedConeWitness
public import P.Zeta.R.ReversedBoundedCover

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.ReversedGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells ZetaTheory.ProjectiveLineShells.SectionConstruction2

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))}
  {φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) {ξ : WittMatrixFiltrationFamily W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem exists_bounded_translated_cover (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hX : ∀ N, isTame N → FiniteRankModel.mapFiltration φ (hφ Unit) (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) (hc : IsTruncatedAntitone (m + 1) c)
    {η : FrobeniusProjectiveFiltration p W.M} (hη : SectionSpec S ι hφ (X := X) (U := U) ξ c η) (hfc : isModuliDominated p (windowProfileFamily2 c U)) :
    ∀ y, IsTruncatedAntitone (m + 1) y → isModuliDominated p (windowProfileFamily2 y U) → isGapBounded p (indicatorWeight U) (windowProfileFamily2 y U) →
      tableGram p (m + 1) (windowProfileFamily2 y U) (windowProfileFamily2 c U) ≤
        ProjectiveFiltration.localPairing OnePoint.infty (infinityShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => basisCoordForms (m := m) ι r α ω)) η := by
  intro y hy hfy hgy
  obtain ⟨w, hsplit, hSplitAux, hSplitBound⟩ :=
    ReversedCone.exists_reversed_cone_witness S ι hφ hU hUI ok hX hc hfc hy hfy hgy
  have hcst := ReversedCone.bounded_cover_reversed S ι hφ hU hUI ok hξ hX hc hη hSplitAux
  have hInfinityEstimate := ProjectiveFiltration.local_pairing_add_limit_le η OnePoint.infty (indexTwistedGrading hφ (X := X) r).down2 w
  rw [hη.hLocalRelation, ← hsplit, hcst] at hInfinityEstimate
  linarith

end ZetaTheory.ProjectiveLineShells.ReversedGram
