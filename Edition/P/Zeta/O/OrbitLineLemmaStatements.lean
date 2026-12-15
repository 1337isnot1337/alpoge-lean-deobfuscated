/- Reading edition
Defines statements on zero-error approximation, shift cancellation, closure of over-sets
under limits, Teichmüller word approximation, orbit point invariance, line law moves, swap
behavior, and a primitive closure criterion.
-/

module

public import P.Zeta.L.LineLawAndSwapGenerator
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

def ControlledApproxZeroEq : Prop := ∀ (L : Type) [CompleteValuedLattice L] (x y : Filtration2 L), ControlledApprox x y 0 → x = y

def OriginLineCancellation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | compatibleAt 1 0 N} x → X.Over {N | compatibleAt 1 0 N} y →
  ControlledApprox ((x ⊞₂ X.ζ (linearCombo (basisVector 0) k)) ⊞₂ X.ζ (toFamily2 (basisVector 0))) ((y ⊞₂ X.ζ (linearCombo (basisVector 0) k)) ⊞₂ X.ζ (toFamily2 (basisVector 0))) c → ControlledApprox x y c

def OverClosedUnderLimits : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ) (𝒩 : Set (Condition p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → IsControlledLimit p x y → X.Over 𝒩 y

def WordApproximationAwayFromOrigin : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : WittCoordinateVector p), w 0 = 0 →
  ∃ u : List (LevelVector p m × PrimeFieldClosure p), (∀ l ∈ u, l.1 0 = 0) ∧ (wordSum u).CompatibleOrder (m + 1) w

def OrbitPointCongruenceOfWordApproximation : Prop := ControlledLimitLaws → WordApproximationAwayFromOrigin → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ) (O : OrbitPoints X) (w w' : WittCoordinateVector p),
  w 0 = 0 → w' 0 = 0 → w.CompatibleOrder (m + 1) w' → O.pt w = O.pt w'

def LineLawOnPrimitiveLifts : Prop := ControlledLimitLaws → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ) (O : OrbitPoints X) (a : LevelVector p m) (j : ℕ),
  a 0 = 0 → IsPrimitive2 a → j ≤ m + 1 → SatisfiesOrbitLineLaw O (liftLevelVector a) j (X.ζ (linearCombo a j))

def LineLawGeneratorEquivariance : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ) (O : OrbitPoints X) (g : LinearGroup p m) (v : WittCoordinateVector p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 → SatisfiesOrbitLineLaw O v j y → SatisfiesOrbitLineLaw O (liftedGeneratorAction g v) j (X.a g • y)

def LineLawTorusLimit : Prop := ControlledLimitLaws → OriginLineCancellation → OverClosedUnderLimits → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ) (O : OrbitPoints X) (a : ℕ) (t : (PrimeFieldClosure p)ˣ)
  (v : WittCoordinateVector p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → SatisfiesOrbitLineLaw O v j y →
  ∃ y', SatisfiesOrbitLineLaw O (v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a)) j y' ∧
    IsControlledLimit p (fun D => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit2 D t)) • y) y'

def SwapFixesDisjointIntegralLine : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ) (g : LinearGroup p m) (i : ℕ) (a : LevelVector p m) (j : ℕ),
  a 0 = 0 → a i = 0 → IsBasisSwap g i → X.a g • X.ζ (linearCombo a j) = X.ζ (linearCombo a j)

def SwapCommutesWithCoordinateStabilizer : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : LinearGroup p m) (i : ℕ), IsBasisSwap s i → g.1 (basisVector 0) = basisVector 0 →
  g.1 (basisVector i) = basisVector i → modularAction g (hyp 1 0) = hyp 1 0 → modularAction g (hyp 1 i) = hyp 1 i → s * g = g * s

def SwapFixedTorusLimit : Prop := ControlledLimitLaws → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : TorusOrbits m Ω κ) (s : LinearGroup p m) (i a : ℕ) (t : (PrimeFieldClosure p)ˣ) (y y' : Ω.F),
  IsBasisSwap s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  IsControlledLimit p (fun D => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit2 D t)) • y) y' → X.a s • y' = y'

def PrimitiveVectorInductionAwayFromFinset : Prop := WittMatrixGenerationModPow → DetOneFrameExtension → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (WittCoordinateVector p)),
  (∀ a : LevelVector p m, IsPrimitive2 a → (∀ f ∈ F, a f = 0) → liftLevelVector a ∈ C) →
  (∀ v v' : WittCoordinateVector p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.CompatibleOrder (m + 1) v' → v' ∈ C) →
  (∀ (g : LinearGroup p m) (v : WittCoordinateVector p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (basisVector f) = basisVector f ∧ modularAction g (hyp 1 f) = hyp 1 f) → liftedGeneratorAction g v ∈ C) →
  (∀ (a : ℕ) (t : (PrimeFieldClosure p)ˣ) (v : WittCoordinateVector p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a) ∈ C) →
  ∀ v : WittCoordinateVector p, v.IsPrimitive3 → (∀ f ∈ F, v f = 0) → v ∈ C

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
