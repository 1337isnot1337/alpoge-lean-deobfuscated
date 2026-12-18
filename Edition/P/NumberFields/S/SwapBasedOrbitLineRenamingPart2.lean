/- Reading edition
Defines conditions for transporting orbit lines and points under swaps and renamings using
fresh coordinates, supported Teichmüller words and filtration cancellation.
-/

import P.NumberFields.T.TruncatedTeichmullerExpansionPart2
import P.NumberFields.C.CoordinateAndColumnTorusRenamingPart2
import P.NumberFields.W.WittOrbitLineLawAndSwapsPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

def SwappedLineLaw : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ) (Λ : WittOrbitLines X) (s : LinearGroup p m) (i : ℕ)
  (v : WittCoordinates3 p) (j : ℕ), IsSwapGenerator s i → v 0 = 0 → v i = 0 → v.IsPrimitive3 → j ≤ m + 1 →
  X.Over {N | compatibleAt 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (cyclicSubmodule (basisVector i) (m + 1 - j))) ⊞₂ X.ζ (spanSingleton (basisVector i)) =
      X.a s • Λ.pt ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (spanSingleton (basisVector i))

def SwapGeneratorExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : LinearGroup p m, IsSwapGenerator s i

def LiftedActionBasicProperties : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : LinearGroup p m) (v : WittCoordinates3 p) (i : ℕ), v 0 = 0 →
  g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 → v.IsPrimitive3 →
  (liftedGeneratorAction g v) 0 = 0 ∧ (liftedGeneratorAction g v).IsPrimitive3 ∧ ((∀ l, v l ≠ 0 → g.1 (basisVector l) i = 0) → (liftedGeneratorAction g v) i = 0) ∧
    ∀ c : ResidueClosureWittVectors p, liftedGeneratorAction g (c • v) = c • liftedGeneratorAction g v

def FreshCoordinateFixedByRenaming : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (m : ℕ) (ι : ℕ ↪ ℕ) (h : finiteRenamingGroup) (L : Finset ℕ),
  ∃ i ∉ L, rename2 h (coordForm ι (basisVector i : LevelVector p m)) = coordForm ι (basisVector i) ∧ ∀ x : W.M.F, PrimeCoordinates.SupportedOn {pairIndex p m ι i} x → h • x = x

def BasisLinesSupported : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : WindowWeightScheme D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (identityIndicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    PrimeCoordinates.SupportedOn {pairIndex p m ι i} (S.extendedRep (identityIndicatorWeight U) lam ι (cyclicSubmodule (basisVector i : LevelVector p m) k)) ∧
      PrimeCoordinates.SupportedOn {pairIndex p m ι i} (S.extendedRep (identityIndicatorWeight U) lam ι (spanSingleton (basisVector i : LevelVector p m)))

def RenamingLineCompatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : WindowWeightScheme D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (identityIndicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : finiteRenamingGroup) (a a' : LevelVector p m) (j : ℕ), IsPrimitive2 a → IsPrimitive2 a' → j ≤ m + 1 → rename2 h (coordForm ι a) = coordForm ι a' →
    h • S.extendedRep (identityIndicatorWeight U) lam ι (cyclicSubmodule a j) = S.extendedRep (identityIndicatorWeight U) lam ι (cyclicSubmodule a' j)

def SupportedTeichmullerWords : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : WittCoordinates3 p),
  ∃ u : List (LevelVector p m × PrimeFieldClosure p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 = (p : ZMod (p ^ (m + 1))) ^ c • basisVector k) ∧
    (teichmullerWordSum u).CompatibleOrder (m + 1) w

def SupportedWordApproximation : Prop := teichmullerExpansionModPow → SupportedTeichmullerWords

def SwapRenamingWordCompatibility : Prop := CoordinateFiltrationRenaming → RenamingLineCompatibility → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : WindowWeightScheme D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (identityIndicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ)
  (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ), (∀ N, isTame N → mapFilt hφ (X.ζ N) = S.extendedRep (identityIndicatorWeight U) lam ι N) →
  ∀ (h : finiteRenamingGroup) (g s : LinearGroup p m) (i E : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)), IsSwapGenerator s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ rename2 h (coordForm ι l.1) = coordForm ι (g.1 l.1)) →
    rename2 h (coordForm ι (basisVector i : LevelVector p m)) = coordForm ι (basisVector i) → (∀ x : W.M.F, PrimeCoordinates.SupportedOn {pairIndex p m ι i} x → h • x = x) →
    h • mapFilt hφ (X.a s • X.levelOrbitPoint E u) = mapFilt hφ (X.a s • X.levelOrbitPoint E (u.map fun l => (g.1 l.1, l.2)))

def RenamingOrbitPointCompatibility : Prop := FiltrationApproximationLaws → SupportedTeichmullerWords → SwapRenamingWordCompatibility → CoordinateFiltrationRenaming → RenamingLineCompatibility → ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : WindowWeightScheme D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (identityIndicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ)
  (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ), (∀ N, isTame N → mapFilt hφ (X.ζ N) = S.extendedRep (identityIndicatorWeight U) lam ι N) →
  ∀ (O : WittOrbitPoints X) (h : finiteRenamingGroup) (g s : LinearGroup p m) (i : ℕ) (w : WittCoordinates3 p), IsSwapGenerator s i → i ≠ 0 → w 0 = 0 → w i = 0 →
    g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (basisVector l) i = 0 ∧ rename2 h (coordForm ι (basisVector l : LevelVector p m)) = coordForm ι (g.1 (basisVector l))) →
    rename2 h (coordForm ι (basisVector i : LevelVector p m)) = coordForm ι (basisVector i) → (∀ x : W.M.F, PrimeCoordinates.SupportedOn {pairIndex p m ι i} x → h • x = x) →
    h • mapFilt hφ (X.a s • O.pt w) = mapFilt hφ (X.a s • O.pt (liftedGeneratorAction g w))

def SupportedStepCancellation : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : WindowWeightScheme D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (identityIndicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ)
  (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ), (∀ N, isTame N → mapFilt hφ (X.ζ N) = S.extendedRep (identityIndicatorWeight U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : GradingRep W.M), X.Over {N | compatibleAt 1 i N} y → PrimeCoordinates.SupportedOn {pairIndex p m ι i} n.up →
    PrimeCoordinates.SupportedOn {pairIndex p m ι i} n.down2 → n.CancelsOnSteps (mapFilt hφ y)

def RenamingPreservesSteps : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (h : finiteRenamingGroup),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : GradingRep W.M) (x : W.M.F), h • n.up = n.up → h • n.down2 = n.down2 → n.CancelsOnSteps x → n.CancelsOnSteps (h • x)

def ShiftedLineCancellation : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : WindowWeightScheme D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (identityIndicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : GradingRep W.M, PrimeCoordinates.SupportedOn {pairIndex p m ι i} n.up → PrimeCoordinates.SupportedOn {pairIndex p m ι i} n.down2 →
      n.CancelsOnSteps x ∧ n.CancelsOnSteps y) →
    (x ⊞₂ S.extendedRep (identityIndicatorWeight U) lam ι (cyclicSubmodule (basisVector i : LevelVector p m) k)) ⊞₂ S.extendedRep (identityIndicatorWeight U) lam ι (spanSingleton (basisVector i : LevelVector p m)) =
      (y ⊞₂ S.extendedRep (identityIndicatorWeight U) lam ι (cyclicSubmodule (basisVector i : LevelVector p m) k)) ⊞₂ S.extendedRep (identityIndicatorWeight U) lam ι (spanSingleton (basisVector i : LevelVector p m)) → x = y

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
