/- Reading edition
Defines the propositional interfaces about coordinate swaps, lifted actions, fresh
coordinates fixed by renamings, supported basis lines, supported Teichmüller words, step
cancellation and renaming compatibility used to transfer orbit point laws.
-/

module

public import P.Zeta.T.TeichmullerExpansionStatement
public import P.Zeta.F.FiltrationAndTorusRenamingStatements
public import P.Zeta.L.LineLawAndSwapGenerator
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

def SwappedOrbitLineLaw : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ) (Λ : OrbitLines X) (s : LinearGroup p m) (i : ℕ)
  (v : WittCoordinateVector p) (j : ℕ), IsBasisSwap s i → v 0 = 0 → v i = 0 → v.IsPrimitive3 → j ≤ m + 1 →
  X.Over {N | compatibleAt 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (linearCombo (basisVector i) (m + 1 - j))) ⊞₂ X.ζ (toFamily2 (basisVector i)) =
      X.a s • Λ.pt ((p : WittRing2 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (toFamily2 (basisVector i))

def ExistsBasisSwap : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : LinearGroup p m, IsBasisSwap s i

def LiftedGeneratorActionLaws : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : LinearGroup p m) (v : WittCoordinateVector p) (i : ℕ), v 0 = 0 →
  g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 → v.IsPrimitive3 →
  (liftedGeneratorAction g v) 0 = 0 ∧ (liftedGeneratorAction g v).IsPrimitive3 ∧ ((∀ l, v l ≠ 0 → g.1 (basisVector l) i = 0) → (liftedGeneratorAction g v) i = 0) ∧
    ∀ c : WittRing2 p, liftedGeneratorAction g (c • v) = c • liftedGeneratorAction g v

def ExistsFreshFixedCoordinate : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (m : ℕ) (ι : ℕ ↪ ℕ) (h : finiteRenamingGroup) (L : Finset ℕ),
  ∃ i ∉ L, rename2 h (coordForm ι (basisVector i : LevelVector p m)) = coordForm ι (basisVector i) ∧ ∀ x : W.M.F, PrimeCoordinates.SupportedOn {pairIndex p m ι i} x → h • x = x

def BasisLinesSupported : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : Scheme2 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (indicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    PrimeCoordinates.SupportedOn {pairIndex p m ι i} (S.extendedRep (indicatorWeight U) lam ι (linearCombo (basisVector i : LevelVector p m) k)) ∧
      PrimeCoordinates.SupportedOn {pairIndex p m ι i} (S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector i : LevelVector p m)))

def PrimitiveLinearComboRenaming : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : Scheme2 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (indicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : finiteRenamingGroup) (a a' : LevelVector p m) (j : ℕ), IsPrimitive2 a → IsPrimitive2 a' → j ≤ m + 1 → rename2 h (coordForm ι a) = coordForm ι a' →
    h • S.extendedRep (indicatorWeight U) lam ι (linearCombo a j) = S.extendedRep (indicatorWeight U) lam ι (linearCombo a' j)

def SupportedTeichmullerWordApproximation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : WittCoordinateVector p),
  ∃ u : List (LevelVector p m × PrimeFieldClosure p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 = (p : ZMod (p ^ (m + 1))) ^ c • basisVector k) ∧
    (wordSum u).CompatibleOrder (m + 1) w

def SupportedWordsOfTeichmullerExpansion : Prop := teichmullerExpansionModPow → SupportedTeichmullerWordApproximation

def TensorPowRenamingOfCoordinateRenaming : Prop := CoordinateHyperplaneValueAndSupport → PrimitiveLinearComboRenaming → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : Scheme2 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (indicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ)
  (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ), (∀ N, isTame N → mapFilt hφ (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) →
  ∀ (h : finiteRenamingGroup) (g s : LinearGroup p m) (i E : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)), IsBasisSwap s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ rename2 h (coordForm ι l.1) = coordForm ι (g.1 l.1)) →
    rename2 h (coordForm ι (basisVector i : LevelVector p m)) = coordForm ι (basisVector i) → (∀ x : W.M.F, PrimeCoordinates.SupportedOn {pairIndex p m ι i} x → h • x = x) →
    h • mapFilt hφ (X.a s • X.scale2 E u) = mapFilt hφ (X.a s • X.scale2 E (u.map fun l => (g.1 l.1, l.2)))

def OrbitPointRenamingOfApproximation : Prop := ControlledLimitLaws → SupportedTeichmullerWordApproximation → TensorPowRenamingOfCoordinateRenaming → CoordinateHyperplaneValueAndSupport → PrimitiveLinearComboRenaming → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : Scheme2 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (indicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ)
  (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ), (∀ N, isTame N → mapFilt hφ (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) →
  ∀ (O : OrbitPoints X) (h : finiteRenamingGroup) (g s : LinearGroup p m) (i : ℕ) (w : WittCoordinateVector p), IsBasisSwap s i → i ≠ 0 → w 0 = 0 → w i = 0 →
    g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (basisVector l) i = 0 ∧ rename2 h (coordForm ι (basisVector l : LevelVector p m)) = coordForm ι (g.1 (basisVector l))) →
    rename2 h (coordForm ι (basisVector i : LevelVector p m)) = coordForm ι (basisVector i) → (∀ x : W.M.F, PrimeCoordinates.SupportedOn {pairIndex p m ι i} x → h • x = x) →
    h • mapFilt hφ (X.a s • O.pt w) = mapFilt hφ (X.a s • O.pt (liftedGeneratorAction g w))

def CompatibleMapFiltCancellation : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : Scheme2 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (indicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ)
  (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ), (∀ N, isTame N → mapFilt hφ (X.ζ N) = S.extendedRep (indicatorWeight U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : GradingRep W.M), X.Over {N | compatibleAt 1 i N} y → PrimeCoordinates.SupportedOn {pairIndex p m ι i} n.up →
    PrimeCoordinates.SupportedOn {pairIndex p m ι i} n.down2 → n.CancelsOnSteps (mapFilt hφ y)

def RenamingPreservesAddAndCancellation : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (h : finiteRenamingGroup),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : GradingRep W.M) (x : W.M.F), h • n.up = n.up → h • n.down2 = n.down2 → n.CancelsOnSteps x → n.CancelsOnSteps (h • x)

def BasisLineShiftCancellation : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : Scheme2 D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (indicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : GradingRep W.M, PrimeCoordinates.SupportedOn {pairIndex p m ι i} n.up → PrimeCoordinates.SupportedOn {pairIndex p m ι i} n.down2 →
      n.CancelsOnSteps x ∧ n.CancelsOnSteps y) →
    (x ⊞₂ S.extendedRep (indicatorWeight U) lam ι (linearCombo (basisVector i : LevelVector p m) k)) ⊞₂ S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector i : LevelVector p m)) =
      (y ⊞₂ S.extendedRep (indicatorWeight U) lam ι (linearCombo (basisVector i : LevelVector p m) k)) ⊞₂ S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector i : LevelVector p m)) → x = y

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
