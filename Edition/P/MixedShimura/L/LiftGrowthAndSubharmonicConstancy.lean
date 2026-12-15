/- Reading edition
Defines analytic lifts with exponential growth and sublinear growth, and states finiteness
of lift families, constancy of plurisubharmonic invariants, descent of invariant functions
and growth bounds with their reductions.
-/

import Mathlib
import P.Siegel.L.LieAlgebraBoundAssembly
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Lift {G : ℕ} {d e : Type} [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e))
    (β : ℂ → ParameterFiberPair G d e) : Prop where
  hAnalytic2 : AnalyticOnNhd ℂ β upperHalf
  mem : ∀ u ∈ upperHalf, β u ∈ S
  pairModel_property : ∃ C : ℝ, ∀ u ∈ upperHalf, ‖(β u).1‖ ≤ C * Real.exp (C * u.im) ∧
    ‖MvPolynomial.eval (β u).1 h‖⁻¹ ≤ C * Real.exp (C * u.im)
def IsSublinearGrowth (φ : ℂ → ℝ) : Prop := ∀ ε > 0, ∃ Y : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → Y ≤ u.im → φ u ≤ ε * u.im
def ExpGrowthBounded (F : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖ ≤ C * Real.exp (C * u.im)

def FiniteLiftFamily : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e))
  (Γ : Subgroup (SubFamily G)), IsEquivariantSheetCover h S Γ → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f upperHalf →
    (∀ u ∈ upperHalf, MvPolynomial.eval (f u) h ≠ 0) → ∃ 𝓑 : Set (ℂ → StepFiber G e), 𝓑.Finite ∧
      (∀ β ∈ 𝓑, AnalyticOnNhd ℂ β upperHalf ∧ ∀ u ∈ upperHalf, (f u, β u) ∈ S) ∧
      ∀ u ∈ upperHalf, ∀ q, (f u, q) ∈ S → ∃ γ ∈ Γ, ∃ β ∈ 𝓑, q = actFiber γ (β u)
def FiniteLiftFamilyFromInputs : Prop := ActionCocycleIdentities → AnalyticLiftingUpperHalfPlane → FiniteLiftFamily
def SubharmonicConstancy2 : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e))
  (Γ : Subgroup (SubFamily G)), IsEquivariantSheetCover h S Γ → IsPreconnected S → ∀ φ : ParameterFiberPair G d e → ℝ, (∀ p ∈ S, AnalyticAt ℝ φ p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, φ (p.1, actFiber γ p.2) = φ p) →
    (∀ (β : ℂ → ParameterFiberPair G d e) (u : ℂ), AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → 0 ≤ laplacian2 (fun t => φ (β t)) u) →
    (∀ β, Lift h S β → IsSublinearGrowth fun u => φ (β u)) → ∀ p ∈ S, ∀ q ∈ S, φ p = φ q
def SubharmonicConstancyFromInputs : Prop := recursive_bound_spec → IdentityPrincipleOnCover → OperatorAnticommutators → FiniteLiftFamily → SubharmonicConstancy2
def RationalImageAndCanonicalHeightBound : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (f : (d → ℂ) → ℂ), h ≠ 0 →
  AnalyticOnNhd ℂ f {w | MvPolynomial.eval w h ≠ 0} →
    (∀ a : ℂ → d → ℂ, AnalyticOnNhd ℂ a upperHalf → (∀ u ∈ upperHalf, MvPolynomial.eval (a u) h ≠ 0) →
      (∃ C : ℝ, ∀ u ∈ upperHalf, ‖a u‖ ≤ C * Real.exp (C * u.im) ∧
        ‖MvPolynomial.eval (a u) h‖⁻¹ ≤ C * Real.exp (C * u.im)) → ExpGrowthBounded fun u => f (a u)) →
    ∃ (N : ℕ) (P : MvPolynomial d ℂ), ∀ w, MvPolynomial.eval w h ≠ 0 →
      MvPolynomial.eval w h ^ N * f w = MvPolynomial.eval w P
def UniformizationReduction : Prop := PolynomialComplementConnected → RationalImageAndCanonicalHeightBound
def InvariantFunctionDescends : Prop := ∀ (G : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G d e))
  (Γ : Subgroup (SubFamily G)), IsEquivariantSheetCover h S Γ → ∀ F : ParameterFiberPair G d e → ℂ, (∀ p ∈ S, AnalyticAt ℂ F p) →
    (∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, actFiber γ p.2) = F p) → (∀ β, Lift h S β → ExpGrowthBounded fun u => F (β u)) →
    isAlgebraicOver S Prod.fst F
def InvariantDescentFromInputs : Prop := ActionCocycleIdentities → PolynomialComplementConnected → FiniteLiftFamily → RationalImageAndCanonicalHeightBound → InvariantFunctionDescends
def HarmonicRealPartSublinear : Prop := ∀ k : ℂ → ℂ, DifferentiableOn ℂ k upperHalf → (∃ C : ℝ, ∀ u ∈ upperHalf, |(k u).im| ≤ C * (1 + u.im)) →
  IsSublinearGrowth fun u => |(k u).re|
def HarmonicSublinearFromInputs : Prop := SchwarzPickUpperHalfPlane → HarmonicRealPartSublinear
def LiftGrowthBound : Prop := ∀ (g : ℕ) (β : ℂ → Point3 g), AnalyticOnNhd ℂ β upperHalf → Set.MapsTo β upperHalf (heightSubmodule g) →
  ∃ C : ℝ, ∀ u ∈ upperHalf, (∀ p, ‖β u p‖ ≤ C * ackermannBound2 u) ∧ ∀ i j, |imagPartMatrix (β u) i j| ≤ C * ackermannBound2 u
def LiftGrowthBoundFromInputs : Prop := hOneLeJ → hLambdaBounds → hJCube → SchwarzPickUpperHalfPlane → LiftGrowthBound
def LocalPosDefDerivativeProperty : Prop := ∀ (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] (H K : ℂ → Matrix p p ℝ)
  (y q : ℂ → Matrix p r ℝ) (u0 : ℂ), matrixAnalyticOn ℝ H {u0} → matrixAnalyticOn ℝ K {u0} → matrixAnalyticOn ℝ y {u0} → matrixAnalyticOn ℝ q {u0} →
    (∀ᶠ u in 𝓝 u0, (H u).PosDef ∧ ∀ w : ℂ, hNoPrimeFactor ℝ H u w = H u * hNoPrimeFactor ℝ K u (I * w) ∧
      H u * hNoPrimeFactor ℝ y u w = hNoPrimeFactor ℝ q u (I * w)) →
    0 ≤ laplacian2 (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 ∧
    (laplacian2 (fun u => Real.sqrt (1 + ((y u)ᵀ * H u * y u).trace)) u0 = 0 → hNoPrimeFactor ℝ y u0 1 = 0)
def HermitianLengthFromInputs : Prop := hNeg → LocalPosDefDerivativeProperty

end MixedShimura2.AnalyticUniformization
