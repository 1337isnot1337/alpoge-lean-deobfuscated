/- Reading edition
Defines approximation, cancellation and closure conditions for extending the orbit line
law from primitive level vectors to primitive Witt vectors under coordinate
transformations.
-/

import P.NumberFields.W.WittOrbitLineLawAndSwapsPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

def ZeroDistanceEq : Prop := ∀ (L : Type) [CompleteValuedLattice L] (x y : Filtration2 L), ControlledApprox x y 0 → x = y

def ShiftCancellation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | compatibleAt 1 0 N} x → X.Over {N | compatibleAt 1 0 N} y →
  ControlledApprox ((x ⊞₂ X.ζ (cyclicSubmodule (basisVector 0) k)) ⊞₂ X.ζ (spanSingleton (basisVector 0))) ((y ⊞₂ X.ζ (cyclicSubmodule (basisVector 0) k)) ⊞₂ X.ζ (spanSingleton (basisVector 0))) c → ControlledApprox x y c

def OverClosedUnderLimits : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ) (𝒩 : Set (Condition p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → HasGeometricApproximation p x y → X.Over 𝒩 y

def TeichmullerWordApprox : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : WittCoordinates3 p), w 0 = 0 →
  ∃ u : List (LevelVector p m × PrimeFieldClosure p), (∀ l ∈ u, l.1 0 = 0) ∧ (teichmullerWordSum u).CompatibleOrder (m + 1) w

def OrbitPointCompatInvariance : Prop := FiltrationApproximationLaws → TeichmullerWordApprox → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ) (O : WittOrbitPoints X) (w w' : WittCoordinates3 p),
  w 0 = 0 → w' 0 = 0 → w.CompatibleOrder (m + 1) w' → O.pt w = O.pt w'

def OrbitLineBaseCase : Prop := FiltrationApproximationLaws → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ) (O : WittOrbitPoints X) (a : LevelVector p m) (j : ℕ),
  a 0 = 0 → IsPrimitive2 a → j ≤ m + 1 → lineLawHolds O (liftLevelVector a) j (X.ζ (cyclicSubmodule a j))

def LineLawGeneratorMove : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ) (O : WittOrbitPoints X) (g : LinearGroup p m) (v : WittCoordinates3 p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 → lineLawHolds O v j y → lineLawHolds O (liftedGeneratorAction g v) j (X.a g • y)

def LineLawTorusMove : Prop := FiltrationApproximationLaws → ShiftCancellation → OverClosedUnderLimits → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ) (O : WittOrbitPoints X) (a : ℕ) (t : (PrimeFieldClosure p)ˣ)
  (v : WittCoordinates3 p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → lineLawHolds O v j y →
  ∃ y', lineLawHolds O (v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a)) j y' ∧
    HasGeometricApproximation p (fun D => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • y) y'

def SwapFixesLineZeta : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ) (g : LinearGroup p m) (i : ℕ) (a : LevelVector p m) (j : ℕ),
  a 0 = 0 → a i = 0 → IsSwapGenerator g i → X.a g • X.ζ (cyclicSubmodule a j) = X.ζ (cyclicSubmodule a j)

def SwapCommutation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : LinearGroup p m) (i : ℕ), IsSwapGenerator s i → g.1 (basisVector 0) = basisVector 0 →
  g.1 (basisVector i) = basisVector i → modularAction g (hyp 1 0) = hyp 1 0 → modularAction g (hyp 1 i) = hyp 1 i → s * g = g * s

def SwapFixesTorusLimit : Prop := FiltrationApproximationLaws → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ) (s : LinearGroup p m) (i a : ℕ) (t : (PrimeFieldClosure p)ˣ) (y y' : Ω.F),
  IsSwapGenerator s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  HasGeometricApproximation p (fun D => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • y) y' → X.a s • y' = y'

def PrimitiveClosureCriterion : Prop := WittMatrixGenerationModPow → WittFrameCompletion → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (WittCoordinates3 p)),
  (∀ a : LevelVector p m, IsPrimitive2 a → (∀ f ∈ F, a f = 0) → liftLevelVector a ∈ C) →
  (∀ v v' : WittCoordinates3 p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.CompatibleOrder (m + 1) v' → v' ∈ C) →
  (∀ (g : LinearGroup p m) (v : WittCoordinates3 p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (basisVector f) = basisVector f ∧ modularAction g (hyp 1 f) = hyp 1 f) → liftedGeneratorAction g v ∈ C) →
  (∀ (a : ℕ) (t : (PrimeFieldClosure p)ˣ) (v : WittCoordinates3 p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a) ∈ C) →
  ∀ v : WittCoordinates3 p, v.IsPrimitive3 → (∀ f ∈ F, v f = 0) → v ∈ C

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
