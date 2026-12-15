/- Reading edition
Packages as propositions the monodromy integral bounds, degree inequalities, covering-lift
existence and continuity statements, and chart-based curve germ and obstruction results
used in the main argument.
-/

import P.GeometricBounds.M.MonodromyTowerHypotheses
import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly
import P.GeometricBounds.C.CanonicalWeightFromLocalEstimates

noncomputable section

open Set Filter Topology Metric

namespace ArithmeticCore.MilnorWood2.OrderedLevels
open Hyperbolic2 (ComplexVec normSq2)
open Order ArithmeticModel

def HasLocalMonodromyProperty {X Z : Type} [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] (π : Z → X) (σ : ℂ → X)
    (P : G → Prop) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
  (∀ θ ∈ Icc 0 (2 * Real.pi), π (γ θ) = σ (circleMap 0 r θ)) → ∀ g : G, γ (2 * Real.pi) = g • γ 0 → P g

def HasIteratedTranslation {G T : Type} [Group G] [MulAction G T] (c : T → T → ℝ) (m : ℝ) (g : G) : Prop :=
  ∃ l : ℕ, 0 < l ∧ ∃ b, ∀ t, c t (g ^ l • b) = c t b + l * m

def LoopMonodromyIntegralBound : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : BranchedDomain X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (x : ℝ → X) (η : ℝ → ℂ) (l m : ℝ), C.IsFiniteCover → IsPrincipalCoverOn G π C.Ω → ConnectionEstimates G C π c w μ a u → 0 < l →
  Continuous x → ContDiff ℝ 1 η → (∀ θ, x θ ∈ C.Ω ∧ C.p (x θ) 0 = η θ) → Function.Periodic x l →
  (∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 l) → (∀ θ ∈ Icc 0 l, π (γ θ) = x θ) → ∀ g : G, γ l = g • γ 0 → HasIteratedTranslation c m g) →
    |(∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m| ≤ ∫ θ in (0 : ℝ)..l, √(μ (x θ)) * ‖deriv η θ‖

def CuspMonodromySumBound : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : BranchedDomain X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ) (b : Option ℂ),
  C.IsFiniteCover → IsPrincipalCoverOn G π C.Ω → ConnectionEstimates G C π c w μ a u → C.HasCuspCharts β e σ r₀ →
  (∀ i, HasLocalMonodromyProperty G π (σ i) (HasIteratedTranslation c (m i))) → (∀ c, b = some c → c ∈ discriminantZeros C) → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |punctureCircleIntegral (fun t => ⇑(∑ᶠ x ∈ C.stableLead (point2 t), a x)) b r - ∑ i with β i = b, m i| ≤
      C.indexWeight * punctureCircleIntegral (fun t v => √(laplacian (fun t => ∑ᶠ x ∈ C.stableLead (point2 t), w x) t) * ‖v‖) b r

def MonodromyDegreeBound : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : BranchedDomain X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (δ : ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ), IsPositivitySetup G C π c s L →
  C.HasLogarithmicFiberSumGrowth L δ → C.HasCuspCharts β e σ r₀ → (∀ i, HasLocalMonodromyProperty G π (σ i) (HasIteratedTranslation c (m i))) → |∑ i, m i| ≤ 2 * δ

def DegreeDoublingBound : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : BranchedDomain X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (ψ L : X → ℝ), C.IsFiniteCover →
  IsPrincipalCoverOn G π C.Ω → OrderKernel c → (∀ (g : G) s t, c (g • s) (g • t) = c s t) → C.IsAdmissibleFunction ψ → C.IsAdmissibleFunction L →
  HasWeightedFiberBound C π s L → (∃ t ∉ discriminantZeros C, HasNonzeroLiftOnFiber C π s (point2 t)) →
  (∀ σ a, C.IsMeromorphicPuncturedDisk σ → HasLogGrowth σ ψ a → HasLocalMonodromyProperty G π σ (HasIteratedTranslation c (-a))) → C.degree3 ψ ≤ 2 * C.degree3 L

def DimensionGrowthGivesSection : Prop := ∀ (X : Type) [TopologicalSpace X] (A : TowerConstants2 X) (i k : ℕ) (V : BranchedDomain (A.recursiveStep i) k)
  (L : A.recursiveStep i → ℝ) (c : ℝ), V.IsConnectedFiniteCover → V.IsDifferenceOfLogWeights L → 0 < c →
  (∃ᶠ j in atTop, ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.exists_power_series_correction h)).boundedStepPoints (L ∘ A.exists_power_series_correction h))) →
    ∃ f : A.Z → ℂ, HasWeightedFiberBound V Quotient.mk'' f L ∧ ∃ z, Quotient.mk'' z ∈ V.Ω ∧ f z ≠ 0

def TrivialMonodromyPunctureLift : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (σ : ℂ → X) (r : ℝ), IsPrincipalCoverOn G π univ → ContinuousOn σ (ball 0 r \ {0}) →
  HasLocalMonodromyProperty G π σ (· = 1) → ∃ τ : ℂ → Z, ContinuousOn τ (ball 0 r \ {0}) ∧ ∀ s, π (τ s) = σ s

def ConvexDomainLiftExists : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (x : ℂ → X) (O W : Set ℂ), IsPrincipalCoverOn G π univ → IsOpen O → Convex ℝ O → W ⊆ O →
  (∀ h ∈ O, ∀ᶠ w in 𝓝[≠] h, w ∈ W) → ContinuousOn x W → (∀ h ∈ O \ W, HasLocalMonodromyProperty G π (fun s => x (h + s)) (· = 1)) →
    IsPreconnected W ∧ ∀ w z, π z = x w → ∃ τ : ℂ → Z, ContinuousOn τ W ∧ τ w = z ∧ ∀ s, π (τ s) = x s

def CoveringLiftEndpointContinuity : Prop := ∀ (P X Z : Type) [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Z]
  (π : Z → X) (W : Set (P × ℂ)) (τ : P × ℂ → Z), IsCoveringMap π → IsOpen W → ContinuousOn (π ∘ τ) W →
  (∀ p, (p, 0) ∈ W ∧ (p, 1) ∈ W ∧ IsPreconnected {l | (p, l) ∈ W} ∧ ContinuousOn (fun l => τ (p, l)) {l | (p, l) ∈ W}) →
  Continuous (fun p => τ (p, 0)) → Continuous fun p => τ (p, 1)

def MultivariableLiftExists : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (x : ComplexVec n → X) (O : Set (ComplexVec n)) (h : ComplexVec n → ℂ), IsPrincipalCoverOn G π univ → IsOpen O → Convex ℝ O →
  DifferentiableOn ℂ h O → ContinuousOn x {ζ ∈ O | h ζ ≠ 0} → (∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
    HasLocalMonodromyProperty G π (fun s => x (ζ + s • v)) (· = 1)) → IsPreconnected {ζ ∈ O | h ζ ≠ 0} ∧
    ∀ ζ z, π z = x ζ → ∃ τ : ComplexVec n → Z, ContinuousOn τ {ζ ∈ O | h ζ ≠ 0} ∧ τ ζ = z ∧ ∀ ξ, π (τ ξ) = x ξ

def IsAdmissibleAnalyticArc {X : Type} {n : ℕ} (T : LocalChart3 X n) (ζ : ℂ → ComplexVec n) : Prop :=
  AnalyticAt ℂ ζ 0 ∧ ζ 0 ∈ ball T.c (2 * T.r) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ T.regularLocus

def MonomialCurveGrowth : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (T : LocalChart3 X n) (θ : X → ℝ)
  (a : Fin n → ℕ) (ζ : ℂ → ComplexVec n), U.IsConnectedFiniteCover → T.Adapted2 U → T.HasBoundedLogDifference θ (fun ζ => (∏ i, ζ i ^ a i)⁻¹) → IsAdmissibleAnalyticArc T ζ →
    U.IsMeromorphicPuncturedDisk (T.ι ∘ ζ) ∧ HasLogGrowth (T.ι ∘ ζ) θ (-∑ i, a i * analyticOrderNatAt (fun s => ζ s i) 0)

def CurveGermFactorsThroughChart : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (T : Fin N → LocalChart3 X n),
  U.IsConnectedFiniteCover → IsAdaptedChartCover U T → ∃ h, U.IsRegularFunction h ∧ (∃ x ∈ U.Ω, h x ≠ 0) ∧ ∀ σ, U.IsMeromorphicPuncturedDisk σ →
    (∃ᶠ s in 𝓝[≠] (0 : ℂ), h (σ s) ≠ 0) →
      ∃ γ ζ, IsAdmissibleAnalyticArc (T γ) ζ ∧ ζ 0 ∈ closedBall (T γ).c (T γ).r ∧ σ =ᶠ[𝓝[≠] 0] (T γ).ι ∘ ζ

def LocalMonodromyConjugacy : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (A : TowerConstants2 X) (T : LocalChart3 X n)
  (θ : X → ℝ) (a : Fin n → ℕ), U.IsConnectedFiniteCover → T.Adapted2 U → T.HasBoundedLogDifference θ (fun ζ => (∏ i, ζ i ^ a i)⁻¹) → A.TrivialMonodromyIffZeroSlope U θ →
  ∀ basePoint32 ∈ ball T.c (2 * T.r), ∃ ρ > (0 : ℝ), ∃ m : (Fin n → ℕ) → A.G, ∀ ζ, IsAdmissibleAnalyticArc T ζ → ζ 0 ∈ ball basePoint32 ρ →
    A.EventuallyMonodromySatisfies (T.ι ∘ ζ) (IsConj (m fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0))

def EllipticObstructionFromCharts : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (A : TowerConstants2 X)
  (T : Fin N → LocalChart3 X n) (θ : X → ℝ) (a : Fin N → Fin n → ℕ), U.IsConnectedFiniteCover → IsAdaptedChartCover U T →
  (∀ γ, (T γ).HasBoundedLogDifference θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) → A.TrivialMonodromyIffZeroSlope U θ → A.HasGrowingSlopeGap U θ

def SectionsAbsorbedFromCharts : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (A : TowerConstants2 X)
  (T : Fin N → LocalChart3 X n) (θ κ Λ : X → ℝ) (a : Fin N → Fin n → ℕ), U.IsConnectedFiniteCover → IsAdaptedChartCover U T → ContinuousOn κ U.Ω →
  ContinuousOn Λ U.Ω → (∀ γ, ((T γ).HasBoundedLogDifference θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) ∧ (T γ).ExistsRegularLift Λ ∧
    (T γ).HasBoundedLogDifference κ fun ζ => (T γ).J ((T γ).ι ζ) / supportProduct (a γ) ζ) → A.TrivialMonodromyIffZeroSlope U θ → A.SectionsAbsorbedByShift U κ Λ

end ArithmeticCore.MilnorWood2.OrderedLevels
