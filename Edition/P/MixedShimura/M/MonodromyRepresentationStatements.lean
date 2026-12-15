/- Reading edition
Defines the coordinate algebra of a monodromy representation, invariant means, monodromy
spans and the Hodge matrix, then states constancy, projection and span results with their
reductions from analytic inputs.
-/

import Mathlib
import P.MixedShimura.L.LiftGrowthAndSubharmonicConstancy
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def coordinateAlgebra {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* SubFamily g) : Subalgebra ℚ (Γ → ℚ) :=
  Algebra.adjoin ℚ (Set.range fun (x : hNLeMul3 g × hNLeMul3 g) γ => ((π γ).1 x.1 x.2 : ℚ))
def Preliminaries2 {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* SubFamily g) : Prop := ∀ 𝓕 : Set (Γ → ℚ), 𝓕.Finite → 𝓕 ⊆ coordinateAlgebra π →
  ∃ (s : Finset Γ) (t : Γ → ℚ), ∑ δ ∈ s, t δ = 1 ∧ ∀ f ∈ 𝓕, ∀ γ, ∑ δ ∈ s, t δ * f (γ * δ) = ∑ δ ∈ s, t δ * f δ
def InMonodromySpan {g : ℕ} {Γ : Type} [Group Γ] (π : Γ →* SubFamily g) (R : Type) [Field R] (a : MatrixFamily g R) : Prop :=
  ∃ (s : Finset Γ) (t : Γ → R), a = ∑ γ ∈ s, t γ • (repMatrix R (π γ) - 1) ∧
    ∀ b : MatrixFamily g R, a * b - b * a = ∑ γ ∈ s, t γ • (conjAction3 R (π γ) b - b)
def hodgeMatrix {g : ℕ} (v : Point3 g) : MatrixFamily g ℝ := -(Matrix.J (Fin g) ℝ * imagPartMatrix v)
def frameZeroSet {p : Type} (A : Matrix p p ℤ) : Matrix p p ℝ := A.map (Int.cast : ℤ → ℝ)

def StandardRepresentations : Prop := ∀ g : ℕ, (∃ R : EquivariantPositiveMetric g (hNLeMul3 g), (∀ γ, R.ρ γ = γ.1) ∧ (∀ a, R.rep2 a = a) ∧ ∀ v, evalAtMatrix R.Hp (imagPartMatrix v) = hodgeMatrix v) ∧
  ∃ R : EquivariantPositiveMetric g Unit, (∀ γ, R.ρ γ = 1) ∧ ∀ a, R.rep2 a = 0
def StandardRepsFromInputs : Prop := hNeg → hOneLeJ → hJCube → hMeetDist → StandardRepresentations
def uniformHeightOrSubspace : Prop := ∀ (g : ℕ) (p q : Type) [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] (R : EquivariantPositiveMetric g p),
  (∀ R' : EquivariantPositiveMetric g q, (∃ Z : EquivariantPositiveMetric g (p ⊕ q), (∀ γ, Z.ρ γ = fromBlocks (R.ρ γ) 0 0 (R'.ρ γ)) ∧
      ∀ a, Z.rep2 a = fromBlocks (R.rep2 a) 0 0 (R'.rep2 a)) ∧
    ∃ Z : EquivariantPositiveMetric g (p × q), ∀ γ, Z.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R'.ρ γ)) ∧
  ∃ Z : EquivariantPositiveMetric g (p × q), (∀ γ, Z.ρ γ = blockDiagonal fun _ => R.ρ γ) ∧ (∀ a, Z.rep2 a = blockDiagonal fun _ => R.rep2 a) ∧
    ∀ A, evalAtMatrix Z.Hp A = blockDiagonal fun _ => evalAtMatrix R.Hp A
def FinalTheoremReduction : Prop := hJCube → uniformHeightOrSubspace
def boundedFrameRescaling : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* SubFamily g) (𝓕 : Set (Γ → ℚ)), 𝓕.Finite → 𝓕 ⊆ coordinateAlgebra π →
  ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (R : EquivariantPositiveMetric g p), ∀ f ∈ 𝓕, ∃ a : p → p → ℚ,
    ∀ γ, f γ = ∑ i, ∑ j, a i j * (R.ρ (π γ) i j : ℚ)
def MatrixCoefficientsFromInputs : Prop := StandardRepresentations → uniformHeightOrSubspace → boundedFrameRescaling
def mainStatement : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e))
  (Γ : Subgroup (SubFamily G)), IsEquivariantSheetCover h S Γ → IsPreconnected S → ∀ φ : ParameterFiberPair G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ β : ℂ → ParameterFiberPair G d e, AnalyticAt ℂ β 0 → (∀ᶠ t in 𝓝 0, β t ∈ S) → fderiv ℝ (fun t => φ (β t)) 0 1 = 0) →
    ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def ConstancyFromCoverInputs : Prop := IdentityPrincipleOnCover → mainStatement
def tripleNormLimit : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e))
  (Γ : Subgroup (SubFamily G)), IsEquivariantSheetCover h S Γ → IsConnected S → ∀ (g : ℕ) (X : PeriodicAnalyticData S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : EquivariantPositiveMetric g p) (K : Submodule ℚ (p → ℚ)),
    (∀ γ : Γ, ∀ x ∈ K, (R.ρ (X.π γ)).map (Int.cast : ℤ → ℚ) *ᵥ x ∈ K) → ∃ P : Matrix p p ℝ, P * P = P ∧
      (∀ y, P *ᵥ y = y ↔ y ∈ Submodule.span ℝ ((fun (x : p → ℚ) i => (x i : ℝ)) '' (K : Set (p → ℚ)))) ∧
      (∀ q ∈ S, (evalAtMatrix R.Hp (imagPartMatrix (X.pr q.2.1)) * P).IsSymm) ∧ ∀ γ : Γ, P * frameZeroSet (R.ρ (X.π γ)) = frameZeroSet (R.ρ (X.π γ)) * P
def RepresentationProjectionFromInputs : Prop := hNeg → MatrixInvDetDerivative → hJCube → IntegralLatticeBasisExists → LatticeSpanProperty → mainStatement → tripleNormLimit
def MonodromyHasMeans : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e))
  (Γ : Subgroup (SubFamily G)), IsEquivariantSheetCover h S Γ → IsConnected S → ∀ (g : ℕ) (X : PeriodicAnalyticData S Γ g), Preliminaries2 X.π
def MonodromyMeansFromInputs : Prop := uniformHeightOrSubspace → boundedFrameRescaling → tripleNormLimit → MonodromyHasMeans
def PeriodDifferenceInMonodromySpan : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e))
  (Γ : Subgroup (SubFamily G)), IsEquivariantSheetCover h S Γ → IsConnected S → ∀ (g : ℕ) (X : PeriodicAnalyticData S Γ g) (p : Type) [Fintype p]
    [DecidableEq p] (R : EquivariantPositiveMetric g p), ∀ q ∈ S, ∀ q' ∈ S, R.rep2 (imagPartMatrix (X.pr q.2.1) - imagPartMatrix (X.pr q'.2.1)) ∈
      Submodule.span ℝ (Set.range fun γ : Γ => frameZeroSet (R.ρ (X.π γ)) - 1)
def PeriodDifferenceSpanFromInputs : Prop := StandardRepresentations → uniformHeightOrSubspace → LatticeSpanProperty → PeriodDifferenceInMonodromySpan
def ApproximationRationality : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e))
  (Γ : Subgroup (SubFamily G)), IsEquivariantSheetCover h S Γ → IsConnected S → ∀ (g : ℕ) (X : PeriodicAnalyticData S Γ g),
    (∀ q ∈ S, ∀ q' ∈ S, InMonodromySpan X.π ℝ (imagPartMatrix (X.pr q.2.1) - imagPartMatrix (X.pr q'.2.1))) ∧
    ∀ 𝔫, MinimalLieAlgebraData ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → ∀ a ∈ 𝔫, InMonodromySpan X.π ℚ a
def otherPrimeFamilyFromInputs : Prop := AdjointRepresentationExists → StandardRepresentations → uniformHeightOrSubspace → RealSpanRationalCriterion → PeriodDifferenceInMonodromySpan → ApproximationRationality
def TorsionPoints2 : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* SubFamily g), ∀ f ∈ coordinateAlgebra π, (fun γ => f γ⁻¹) ∈ coordinateAlgebra π ∧
  (∀ δ δ', (fun γ => f (δ * γ * δ')) ∈ coordinateAlgebra π) ∧ ∃ (n : ℕ) (u w : Fin n → Γ → ℚ),
    (∀ k, u k ∈ coordinateAlgebra π ∧ w k ∈ coordinateAlgebra π) ∧ ∀ γ δ, f (γ * δ) = ∑ k, u k γ * w k δ
def FreezeCoefficientsInModule : Prop := ∀ (g : ℕ) (Γ : Type) [Group Γ] (π : Γ →* SubFamily g) (𝒩 : Submodule ℚ (Γ → ℚ)) (ι : Type) [Fintype ι]
  (m t : ι → Γ → ℚ), (∀ f ∈ coordinateAlgebra π, ∀ n ∈ 𝒩, f * n ∈ 𝒩) → (∀ n ∈ 𝒩, ∀ δ, (fun γ => n (γ * δ)) ∈ 𝒩) →
    (∀ a, m a ∈ coordinateAlgebra π ∧ ∀ δ, (fun γ => t a (γ * δ) - t a γ) ∈ 𝒩) → (fun γ => ∑ a, m a γ * t a γ) ∈ 𝒩 →
    ∀ δ, (fun γ => ∑ a, m a δ * t a γ) ∈ 𝒩
def FreezeCoefficientsFromAlgebra : Prop := TorsionPoints2 → FreezeCoefficientsInModule
def MonodromyNormalizesLieAlgebra : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e))
  (Γ : Subgroup (SubFamily G)), IsEquivariantSheetCover h S Γ → IsConnected S → ∀ (g : ℕ) (X : PeriodicAnalyticData S Γ g) 𝔫,
    MinimalLieAlgebraData ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 → (∀ a ∈ 𝔫, a ∈ minimalBreakpoints (𝔫 : Set (MatrixFamily g ℚ))) ∧
      ∀ γ : Γ, ∀ a ∈ 𝔫, conjAction3 ℚ (X.π γ) a ∈ 𝔫
def MonodromyNormalizesFromInputs : Prop := hOneLeJ → hJCube → RealSpanLieClosure → hHost → MinimalLieSubalgebraCriterion → MonodromyNormalizesLieAlgebra

end MixedShimura2.AnalyticUniformization
