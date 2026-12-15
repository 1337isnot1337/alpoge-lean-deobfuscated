/- Reading edition
Defines realized orbit line data, an index-shifting tagging embedding, tagged Witt rows, a
renaming element realizing coordinate data, and the frame combination summing weighted
line points.
-/

module

public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.CoordinateModels.M.MeasurableFunctionalCalculus

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

structure OrbitLineRealization (S : Scheme2 D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : FiniteRankModel.{0} (PrimeFieldClosure p)
  X : TorusOrbits m Ω (logInner p (indicatorWeight U) (indicatorWeight U))
  φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel
  hφ : FiniteRankModel.PreservesDim φ
  val : ∀ N, isTame N → mapFilt hφ (X.ζ N) = S.extendedRep (indicatorWeight U) lam (Function.Embedding.refl ℕ) N
  Λ : OrbitLines X

def positiveIndexEmbedding (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def embedWittRow {A : Type} [Fintype A] (r : A → WittRing2 p) : WittCoordinateVector p := ∑ k, Finsupp.single (positiveIndexEmbedding A k) (r k)

open Classical in
def coordinateRenaming {A : Type} [Fintype A] (m : ℕ) (Z : A → SampleDomain → ZMod (p ^ (m + 1))) : finiteRenamingGroup :=
  if h : ∃ g : finiteRenamingGroup, ∀ k, rename2 g (coordForm (Function.Embedding.refl ℕ) (basisVector (positiveIndexEmbedding A k) : LevelVector p m)) = Z k then h.choose else 1

def realizedCombination {S : Scheme2 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : OrbitLineRealization S U lam m) : WittMatrixFiltrationFamily W (m + 1) :=
  fun {_ _} _ _ Z w a => coordinateRenaming m Z • PrimeCoordinates.coneSum Finset.univ fun α => PrimeCoordinates.coneSum Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • mapFilt R.hφ (R.Λ.line (embedWittRow (w α)) ((j : ℕ) + 1))

def renamedCoordGrading {S : Scheme2 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : OrbitLineRealization S U lam m) (h : finiteRenamingGroup) (a : ℕ) : GradingRep W.M :=
  GradingRep.map (R.hφ.comp (W.hActDim h)) (R.X.coordGrading a)

end ZetaTheory.WittFrameConstruction.WittCoordinates2
