/- Reading edition
Defines principal covers of configuration spaces, weighted holomorphic functions, and
differential estimates connecting local monodromy shifts to global bounds on curve
degrees.
-/

import P.GeometricBounds.W.WeightedExtensionAndPositivityInputs
import P.GeometricBounds.H.HolomorphicWeightsAndPlanarEstimates

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec normSq2)

section CountingBounds2
variable {X Z T : Type} {n d : ℕ}

structure IsPrincipalCoverOn [TopologicalSpace X] [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] (π : Z → X)
    (Ω : Set X) : Prop where
  covering : IsCoveringMapOn π Ω
  cont : ∀ g : G, Continuous fun z : Z => g • z
  inv : ∀ (g : G) z, π (g • z) = π z
  surj : ∀ x ∈ Ω, ∃ z, π z = x
  trans : ∀ z z', π z ∈ Ω → π z' = π z → ∃! g : G, g • z = z'

def IsSeparatedByAngle (S : Finset (Fin d)) (y : ComplexVec d) (φ : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, 0 < (Complex.exp (-φ * Complex.I) * (y j - y i)).re

def HasLocalMonodromyShift [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] [MulAction G T] (π : Z → X) (c : T → T → ℝ)
    (σ : ℂ → X) (m : ℝ) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
  (∀ θ ∈ Icc 0 (2 * Real.pi), π (γ θ) = σ (circleMap 0 r θ)) → ∀ g : G, γ (2 * Real.pi) = g • γ 0 →
    ∃ b, ∀ t, c t (g • b) = c t b + m

structure ConfigurationCoverSystem (d : ℕ) : Type 1 where
  G : Type
  [grp : Group G]
  E : Type
  [top : TopologicalSpace E]
  [act : MulAction G E]
  q : E → ComplexVec d
  principal : IsPrincipalCoverOn G q {y | Function.Injective y}
  N : ℕ → Subgroup G
  residual : IsResidualSequence N
  F : ℕ → ConfigurationCover d
  r : ∀ j, E → (F j).E
  quotient : ∀ j, Continuous (r j) ∧ Function.Surjective (r j) ∧ (∀ e, (F j).q (r j e) = q e) ∧
    ∀ (g : G) e, r j (g • e) = r j e → g ∈ N j
  T : Type
  [basePoint30 : MulAction G T]
  t₀ : T
  c : T → T → ℝ
  orderLaws : OrderKernel c
  compose2 : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  fix : ∀ S : Finset (Fin d), S.Nonempty → S ≠ Finset.univ → ∃ b : E × ℝ → T,
    (∀ x : E × ℝ, Function.Injective (q x.1) → IsSeparatedByAngle S (q x.1) x.2 → ∀ᶠ x' in 𝓝 x, b x' = b x) ∧
    (∀ (g : G) e φ, b (g • e, φ) = g • b (e, φ)) ∧ ∀ e φ t, c t (b (e, φ + 2 * Real.pi)) = c t (b (e, φ)) + 1

attribute [instance] ConfigurationCoverSystem.grp ConfigurationCoverSystem.top ConfigurationCoverSystem.act ConfigurationCoverSystem.basePoint30

def fiberNormSq (π : Z → X) (s : Z → ℂ) (x : X) : ℝ := ∑' z : π ⁻¹' {x}, ‖s z‖ ^ 2

def HasNonzeroLiftOnFiber (U : BranchedDomain X n) (π : Z → X) (s : Z → ℂ) (ξ : ComplexVec n) : Prop := ∀ x ∈ U.stableLead ξ, ∃ z, π z = x ∧ s z ≠ 0

def IsCompactAwayFromZeros (Δ : MvPolynomial (Fin n) ℂ) (K : Set (ComplexVec n)) : Prop := IsCompact K ∧ ∀ ξ ∈ K, MvPolynomial.eval ξ Δ ≠ 0

def point2 (t : ℂ) : ComplexVec 1 := fun _ => t

def discriminantZeros (C : BranchedDomain X 1) : Set ℂ := {b | MvPolynomial.eval (point2 b) C.Δ = 0}

variable [TopologicalSpace X] [TopologicalSpace Z]

def IsLocalSection2 (C : BranchedDomain X 1) (O : Set ℂ) (τ : ℂ → X) : Prop :=
  IsOpen O ∧ ContinuousOn τ O ∧ ∀ t ∈ O, τ t ∈ C.Ω ∧ C.p (τ t) = point2 t

def HasWeightedFiberBound (U : BranchedDomain X n) (π : Z → X) (s : Z → ℂ) (L : X → ℝ) : Prop := (U.pull π).IsRegularAlong s ∧ ∃ C : ℝ, ∀ x ∈ U.Ω,
  ∀ A : Finset Z, (∀ z ∈ A, π z = x) → ∑ z ∈ A, ‖s z‖ ^ 2 ≤ C * Real.exp (L x)

def ConfigurationCoverSystem.IsConfigurationPullback (A : ConfigurationCoverSystem d) (y : X → ComplexVec d) [MulAction A.G Z] (π : Z → X) (ι : Z → A.E) : Prop :=
  IsPrincipalCoverOn A.G π univ ∧ Continuous ι ∧ (∀ (g : A.G) z, ι (g • z) = g • ι z) ∧ ∀ z, A.q (ι z) = y (π z)

structure IsPositivitySetup (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : BranchedDomain X 1) (π : Z → X) (c : T → T → ℝ)
    (s : Z → ℂ) (L : X → ℝ) : Prop where
  patchState : C.IsFiniteCover
  principal : IsPrincipalCoverOn G π C.Ω
  orderLaws : OrderKernel c
  compose2 : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  hDense12 : HasWeightedFiberBound C π s L
  cont : ContinuousOn L C.Ω
  alive : ∀ ξ, HasNonzeroLiftOnFiber C π s ξ

structure IsEquivariantPotential (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : BranchedDomain X 1) (π : Z → X) (c : T → T → ℝ)
    (s : Z → ℂ) (t₀ : T) (u : Z → T → ℝ) : Prop where
  inv : ∀ (g : G) z b, π z ∈ C.Ω → u (g • z) (g • b) = u z b
  sub : ∀ z b b', π z ∈ C.Ω → u z b' - u z b =
    ∑' g : G, (c (g • t₀) b' - c (g • t₀) b) * (‖s (g⁻¹ • z)‖ ^ 2 / fiberNormSq π s (π z))
  smooth : ∀ O τ b, IsLocalSection2 (C.pull π) O τ → ContDiffOn ℝ 2 (fun t => u (τ t) b) O

structure ConnectionEstimates (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : BranchedDomain X 1) (π : Z → X)
    (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ) : Prop where
  inv : ∀ (g : G) z b, π z ∈ C.Ω → u (g • z) (g • b) = u z b
  shift : ∀ z b b' m, π z ∈ C.Ω → (∀ t, c t b' = c t b + m) → u z b' = u z b + m
  leaf : ∀ O τ, IsLocalSection2 (C.pull π) O τ → ContDiffOn ℝ 2 (fun t => w (π (τ t))) O ∧
    ContDiffOn ℝ 1 (fun t => a (π (τ t))) O ∧ (∀ b, ContDiffOn ℝ 1 (fun t => u (τ t) b) O) ∧ ∀ t ∈ O,
      μ (π (τ t)) = laplacian (fun t => w (π (τ t))) t ∧ 2 * Real.pi * |curl (fun t => a (π (τ t))) t| ≤ μ (π (τ t)) ∧
      ∀ b, ‖a (π (τ t)) + fderiv ℝ (fun t => u (τ t) b) t‖ ^ 2 ≤ μ (π (τ t))

end CountingBounds2

def SeparatedSubsetTransport : Prop := ∀ (d : ℕ) (B : PermutationLiftSystem d),
  ∃ K : {y : ComplexVec d // Function.Injective y} → {y : ComplexVec d // Function.Injective y} → B.G, HasWeightedTransitions K ∧
    ∀ S : Finset (Fin d), S.Nonempty → S ≠ Finset.univ → ∃ b : {y : ComplexVec d // Function.Injective y} × ℝ → B.T,
      (∀ x, IsSeparatedByAngle S x.1.1 x.2 → ∀ᶠ x' in 𝓝 x, b x' = K x.1 x'.1 • b x) ∧ ∀ y φ, b (y, φ + 2 * Real.pi) = B.z (b (y, φ))

def ConfigurationCoverSystemExistence : Prop := ∀ d : ℕ, Nonempty (ConfigurationCoverSystem (d + 2))

def MeromorphicMonodromyShift : Prop := ∀ (d : ℕ) (A : ConfigurationCoverSystem (d + 2)) (Y : ℂ → ComplexVec (d + 2)) (a : ℝ),
  (∀ i, MeromorphicAt (fun s => Y s i) 0) → (∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (Y s) ∧ Y s 0 = 0) →
  HasLogGrowth Y (fun y => Real.log (normSq2 y)) a → HasLocalMonodromyShift A.G A.q A.c Y (-a)

def ConfigurationCoverPullbacks : Prop := ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (y : X → ComplexVec d), Continuous y →
  (∀ x, Function.Injective (y x)) → (∀ (E : ConfigurationCover d) (n : ℕ) (U : BranchedDomain X n), U.IsCoveringOfDegree (E.proj y) E.deg) ∧
  ∀ A : ConfigurationCoverSystem d, ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MulAction A.G Z) (π : Z → X) (ι : Z → A.E),
    A.IsConfigurationPullback y π ι

def PrincipalCoverLocalSections : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : BranchedDomain X n) (π : Z → X), U.IsFiniteCover → IsPrincipalCoverOn G π U.Ω →
  (∀ O : Set (ComplexVec n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
    ∃ τ : Fin U.indexWeight → ComplexVec n → Z, (∀ i, (U.pull π).IsLocalSection O (τ i)) ∧
      ∀ ξ ∈ O, BijOn (fun i => π (τ i ξ)) univ (U.stableLead ξ)) ∧
  (∀ O τ, (U.pull π).IsLocalSection O τ → U.IsLocalSection O (π ∘ τ) ∧ (∀ g : G, (U.pull π).IsLocalSection O fun ξ => g • τ ξ) ∧
    ∀ ξ ∈ O, ∀ᶠ z in 𝓝[π ⁻¹' U.Ω] (τ ξ), τ (U.p (π z)) = z) ∧
  (∀ z, π z ∈ U.Ω → ∃ O τ, (U.pull π).IsLocalSection O τ ∧ U.p (π z) ∈ O ∧ τ (U.p (π z)) = z) ∧
  (∀ O τ O' τ' ξ, (U.pull π).IsLocalSection O τ → (U.pull π).IsLocalSection O' τ' → ξ ∈ O → ξ ∈ O' → π (τ' ξ) = π (τ ξ) →
    ∃ g : G, ∀ᶠ ζ in 𝓝 ξ, τ' ζ = g • τ ζ)

def WeightedFiberBoundFromCompactSet : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (L : X → ℝ), U.IsConnectedFiniteCover →
  U.IsDifferenceOfLogWeights L → ∃ (K : Set (ComplexVec n)) (C : ℝ), IsCompactAwayFromZeros U.Δ K ∧ ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X)
    (e : ℕ) (b : ℝ), U.IsCoveringOfDegree π e → 0 ≤ b → ∀ f ∈ (U.pull π).boundedStepPoints (L ∘ π),
      (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).stableLead ξ, ‖f z‖ ^ 2 ≤ b) → ∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C * b * Real.exp (L x)

def FiniteDimensionalFiberPeakBound : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ) (K : Set (ComplexVec n)), IsCompactAwayFromZeros Δ K →
  ∃ (K' : Set (ComplexVec n)) (C : ℝ), IsCompactAwayFromZeros Δ K' ∧ ∀ (X : Type) [TopologicalSpace X] (U : BranchedDomain X n)
    (V : Submodule ℂ (X → ℂ)), U.IsFiniteCover → U.Δ = Δ → Module.Finite ℂ V → V ≠ ⊥ →
    (∀ f ∈ V, U.IsRegularAlong f ∧ ((∀ x ∈ U.Ω, U.p x ∈ K → f x = 0) → f = 0)) → ∃ f ∈ V,
      (∀ ξ ∈ K, ∑ᶠ x ∈ U.stableLead ξ, ‖f x‖ ^ 2 ≤ 1) ∧
      ∃ x ∈ U.Ω, U.p x ∈ K' ∧ (Module.finrank ℂ V : ℝ) ≤ C * U.indexWeight * ‖f x‖ ^ 2

def NonvanishingLimitCriterion : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : BranchedDomain X n) (π : Z → X) (L : X → ℝ) (K : Set (ComplexVec n)) (C c : ℝ) (s : ℕ → Z → ℂ), U.IsFiniteCover →
  IsPrincipalCoverOn G π U.Ω → ContinuousOn L U.Ω → IsCompactAwayFromZeros U.Δ K → 0 < c → (∀ j, (U.pull π).IsRegularAlong (s j)) →
  (∀ A : Finset G, ∀ᶠ j in atTop, ∀ (k : G) z, π z ∈ U.Ω → ∑ g ∈ A, ‖s j ((k * g) • z)‖ ^ 2 ≤ C * Real.exp (L (π z))) →
  (∃ᶠ j in atTop, ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K ∧ c ≤ ‖s j z‖) → ∃ f, HasWeightedFiberBound U π f L ∧ ∃ z, π z ∈ U.Ω ∧ f z ≠ 0

def WeightedSectionExistenceOfDimensionGrowth : Prop := ∀ (n d : ℕ) (A : ConfigurationCoverSystem d) (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z]
  [MulAction A.G Z] (U : BranchedDomain X n) (y : X → ComplexVec d) (π : Z → X) (ι : Z → A.E) (L : X → ℝ) (c : ℝ), U.IsConnectedFiniteCover →
  Continuous y → (∀ x, Function.Injective (y x)) → A.IsConfigurationPullback y π ι → U.IsDifferenceOfLogWeights L → 0 < c →
  (∃ᶠ j in atTop, c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).boundedStepPoints (L ∘ (A.F j).proj y))) →
    ∃ f, HasWeightedFiberBound U π f L ∧ ∃ z, π z ∈ U.Ω ∧ f z ≠ 0

def NonzeroLiftsOnOpenSet : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (U : BranchedDomain X n) (π : Z → X) (s : Z → ℂ), U.IsConnectedFiniteCover → IsPrincipalCoverOn G π U.Ω → (U.pull π).IsRegularAlong s →
  (∃ z, π z ∈ U.Ω ∧ s z ≠ 0) →
    ∃ O, IsOpen O ∧ O.Nonempty ∧ ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ HasNonzeroLiftOnFiber U π s ξ

def CurveLiftedSectionFacts : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (C : BranchedDomain X 1) (π : Z → X), C.IsFiniteCover → IsPrincipalCoverOn G π C.Ω →
  (∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ t, Q.eval t = MvPolynomial.eval (point2 t) C.Δ) ∧ (discriminantZeros C).Finite ∧
  (∀ O : Set ℂ, IsOpen O → Convex ℝ O → O ⊆ (discriminantZeros C)ᶜ → ∃ τ : Fin C.indexWeight → ℂ → Z, (∀ i, IsLocalSection2 (C.pull π) O (τ i)) ∧
    ∀ t ∈ O, BijOn (fun i => π (τ i t)) univ (C.stableLead (point2 t))) ∧
  (∀ z, π z ∈ C.Ω → ∃ O τ, IsLocalSection2 (C.pull π) O τ ∧ C.p (π z) 0 ∈ O ∧ τ (C.p (π z) 0) = z) ∧
  ∀ O τ, IsLocalSection2 (C.pull π) O τ → (∀ g : G, IsLocalSection2 (C.pull π) O fun t => g • τ t) ∧
    (∀ t ∈ O, (∀ᶠ z in 𝓝[π ⁻¹' C.Ω] (τ t), τ (C.p (π z) 0) = z) ∧ ∀ᶠ x in 𝓝[C.Ω] (π (τ t)), π (τ (C.p x 0)) = x) ∧
    (∀ O' τ' t, IsLocalSection2 (C.pull π) O' τ' → t ∈ O → t ∈ O' → π (τ' t) = π (τ t) → ∃ g : G, ∀ᶠ w in 𝓝 t, τ' w = g • τ w) ∧
    ∀ s L, HasWeightedFiberBound C π s L → ContinuousOn L C.Ω → IsRegularFamily O (fun (g : G) t => s (g⁻¹ • τ t)) ∧
      ∀ t ∈ O, fiberNormSq π s (π (τ t)) = sumNormSq (fun (g : G) t => s (g⁻¹ • τ t)) t

def FiniteExceptionalFibers : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (C : BranchedDomain X 1) (π : Z → X) (s : Z → ℂ) (L : X → ℝ), C.IsFiniteCover → IsPrincipalCoverOn G π C.Ω → C.IsAdmissibleFunction L →
  HasWeightedFiberBound C π s L → (∃ t ∉ discriminantZeros C, HasNonzeroLiftOnFiber C π s (point2 t)) → {t | ¬HasNonzeroLiftOnFiber C π s (point2 t)}.Finite

def FiniteFiberRemovalPreservesDegree : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BranchedDomain X 1) (B : Set ℂ), C.IsFiniteCover → B.Finite →
  ∃ Δ, BranchedDomain.IsFiniteCover ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ ∧
    (∀ f, C.IsRegularFunction f → BranchedDomain.IsRegularFunction ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ f) ∧ ∀ φ, C.IsAdmissibleFunction φ →
      BranchedDomain.IsAdmissibleFunction ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ φ ∧ BranchedDomain.degree3 ⟨{x ∈ C.Ω | C.p x 0 ∉ B}, C.p, Δ⟩ φ = C.degree3 φ

def EquivariantPotentialExistence : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : BranchedDomain X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (t₀ : T), IsPositivitySetup G C π c s L →
    ∃ u, IsEquivariantPotential G C π c s t₀ u

def ConnectionFromGauge : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : BranchedDomain X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (t₀ : T) (u : Z → T → ℝ),
  IsPositivitySetup G C π c s L → IsEquivariantPotential G C π c s t₀ u → ∃ μ a, ConnectionEstimates G C π c (fun x => Real.log (fiberNormSq π s x)) μ a u

def FiberTraceDifferentialEstimates : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : BranchedDomain X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ),
  C.IsFiniteCover → IsPrincipalCoverOn G π C.Ω → ConnectionEstimates G C π c w μ a u →
    ContinuousOn a C.Ω ∧ ContinuousOn μ C.Ω ∧ (∀ x ∈ C.Ω, 0 ≤ μ x) ∧
    ContDiffOn ℝ 2 (fun t => ∑ᶠ x ∈ C.stableLead (point2 t), w x) (discriminantZeros C)ᶜ ∧
    ContDiffOn ℝ 1 (fun t => ∑ᶠ x ∈ C.stableLead (point2 t), a x) (discriminantZeros C)ᶜ ∧ ∀ t ∉ discriminantZeros C,
      laplacian (fun t => ∑ᶠ x ∈ C.stableLead (point2 t), w x) t = ∑ᶠ x ∈ C.stableLead (point2 t), μ x ∧
      2 * Real.pi * |curl (fun t => ∑ᶠ x ∈ C.stableLead (point2 t), a x) t| ≤ ∑ᶠ x ∈ C.stableLead (point2 t), μ x

def LoopPeriodErrorBound : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : BranchedDomain X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (x : ℝ → X) (η : ℝ → ℂ) (l m : ℝ), C.IsFiniteCover → IsPrincipalCoverOn G π C.Ω → ConnectionEstimates G C π c w μ a u → 0 < l →
  ContinuousOn x (Icc 0 l) → ContDiff ℝ 1 η → (∀ θ ∈ Icc 0 l, x θ ∈ C.Ω ∧ C.p (x θ) 0 = η θ) → x l = x 0 →
  (∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 l) → (∀ θ ∈ Icc 0 l, π (γ θ) = x θ) → ∀ g : G, γ l = g • γ 0 →
    ∃ b, ∀ t, c t (g • b) = c t b + m) →
    |(∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m| ≤ ∫ θ in (0 : ℝ)..l, √(μ (x θ)) * ‖deriv η θ‖

def BoundaryIntegralDecomposition : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BranchedDomain X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ r : ℝ) (Φ : X → ℂ → ℝ) (b : Option ℂ), C.HasCuspCharts β e σ r₀ → 0 < r → r < r₀ →
  (∀ c, b = some c → c ∈ discriminantZeros C) → ContinuousOn (Function.uncurry Φ) (C.Ω ×ˢ univ) →
  (∀ x v (l : ℝ), 0 ≤ l → Φ x (l • v) = l * Φ x v) →
    punctureCircleIntegral (fun t v => ∑ᶠ x ∈ C.stableLead (point2 t), Φ x v) b r = ∑ i with β i = b, ∫ θ in (0 : ℝ)..2 * Real.pi,
      Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) (deriv (fun θ => puiseuxCoord b (e i) (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) θ)

def MonodromyCircleIntegralErrorBound : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : BranchedDomain X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ) (b : Option ℂ),
  C.IsFiniteCover → IsPrincipalCoverOn G π C.Ω → ConnectionEstimates G C π c w μ a u → C.HasCuspCharts β e σ r₀ →
  (∀ i, HasLocalMonodromyShift G π c (σ i) (m i)) → (∀ c, b = some c → c ∈ discriminantZeros C) → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |punctureCircleIntegral (fun t => ⇑(∑ᶠ x ∈ C.stableLead (point2 t), a x)) b r - ∑ i with β i = b, m i| ≤
      C.indexWeight * punctureCircleIntegral (fun t v => √(laplacian (fun t => ∑ᶠ x ∈ C.stableLead (point2 t), w x) t) * ‖v‖) b r

def TotalMonodromyShiftBound : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : BranchedDomain X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (δ : ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ), IsPositivitySetup G C π c s L →
  C.HasLogarithmicFiberSumGrowth L δ → C.HasCuspCharts β e σ r₀ → (∀ i, HasLocalMonodromyShift G π c (σ i) (m i)) → |∑ i, m i| ≤ 2 * δ

def EnergyDegreeBound : Prop := ∀ (d : ℕ) (A : ConfigurationCoverSystem (d + 2)) (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z]
  [MulAction A.G Z] (C : BranchedDomain X 1) (y : X → ComplexVec (d + 2)) (π : Z → X) (ι : Z → A.E) (s : Z → ℂ) (L : X → ℝ),
  C.IsFiniteCover → C.IsNormalizedConfiguration y → A.IsConfigurationPullback y π ι → C.IsAdmissibleFunction L → HasWeightedFiberBound C π s L → (∃ t ∉ discriminantZeros C, HasNonzeroLiftOnFiber C π s (point2 t)) →
    C.degree3 (energy y) ≤ 2 * C.degree3 L

def ConfigurationCoverFamilyCriterion : Prop := ∀ (d : ℕ) (A : ConfigurationCoverSystem (d + 2)), IsRecursivelyGenerated A.F

end ArithmeticCore.MilnorWood2.Order
