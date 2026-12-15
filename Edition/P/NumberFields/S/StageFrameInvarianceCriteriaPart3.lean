/- Reading edition
Defines Witt shear matrices and identity rows together with continuity, approximate
comparison, frame reduction, and identity frame invariance statements.
-/

import P.NumberFields.W.WittDualityAndLatticeComparisonReductionsPart3

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.E.UniformDimensionBounds ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (ResidueClosureModel)

section JetIndex
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def wittShearMatrix (dep : ι → ℕ) (y : ι → ResidueClosureWittVectors p) : Matrix (G.IsPlaneNorm dep) (G.IsPlaneNorm dep) (ResidueClosureWittVectors p) :=
  Matrix.of (G.survives dep y fun a => Pi.single a 1)

def identityFrameRows (dep : ι → ℕ) : G.IsPlaneNorm dep → G.IsPlaneNorm dep → ResidueClosureWittVectors p := fun a => Pi.single a 1
end JetIndex

def WittShearFrameLaws : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] {ι A : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → ResidueClosureWittVectors p) (w : G.IsPlaneNorm dep → A → ResidueClosureWittVectors p),
    IsFrame2 (wittShearMatrix dep y) ∧ Matrix.of (G.survives dep y w) = wittShearMatrix dep y * Matrix.of w

def FiltrationEvalLeftContinuity : Prop := ∀ {α L : Type} [CompleteValuedLattice L] (x : LatticeExpression α) (f : α → Filtration2 L) (b : α → ℝ),
  Tendsto (fun ε => ValuedLattice.val (x.eval fun a => (f a).step (b a - ε))) (𝓝[>] 0)
    (𝓝 (ValuedLattice.val (x.eval fun a => (f a).step (b a))))

def ApproximateEvalInvariance : Prop := ∀ {α L : Type} [CompleteValuedLattice L] (x : LatticeExpression α) (f g : α → Filtration2 L) (b : α → ℝ),
  (∀ ε > 0, ∃ Θ : LatticeHom L L, (∀ u, ValuedLattice.val (Θ u) = ValuedLattice.val u) ∧
    x.everyAtom fun a => ∀ c, Θ ((f a).step c) ≤ (g a).step (c - ε) ∧ (g a).step c ≤ Θ ((f a).step (c - ε))) →
  ValuedLattice.val (x.eval fun a => (f a).step (b a)) = ValuedLattice.val (x.eval fun a => (g a).step (b a))

def StageReductionToIdentityFrame : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n)
  (ξ : WittFrameCombination W n) (κ : ℝ) (l : ℝ≥0) {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  (dep : ι → ℕ) (Z : A → SampleDomain → ZMod (p ^ n)) (w : G.IsPlaneNorm dep → A → ResidueClosureWittVectors p) (σ : ℝ) (x : LatticeExpression (G.StageDatum dep (ι → ResidueClosureWittVectors p))),
    AuxiliaryEstimates ζ ξ κ l → Uniform2 (fun ω α => Z α ω) → IsFrame2 (Matrix.of w) →
    ∃ E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n), Uniform2 (fun ω α => E α ω) ∧
      ValuedLattice.val (x.eval (stageSubmodule2 ξ Z w σ)) = ValuedLattice.val (x.eval (stageSubmodule2 ξ E (identityFrameRows dep) σ))

def IdentityFrameInvariance : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n)
  (ξ : WittFrameCombination W n) (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (E E' : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n)) (σ : ℝ) (x : LatticeExpression (G.StageDatum dep (ι → ResidueClosureWittVectors p))),
    AuxiliaryEstimates ζ ξ κ l → Uniform2 (fun ω α => E α ω) → Uniform2 (fun ω α => E' α ω) →
    ValuedLattice.val (x.eval (stageSubmodule2 ξ E (identityFrameRows dep) σ)) = ValuedLattice.val (x.eval (stageSubmodule2 ξ E' (identityFrameRows dep) σ))

end ArithmeticCore.NumberFields.CMFieldProperties2
