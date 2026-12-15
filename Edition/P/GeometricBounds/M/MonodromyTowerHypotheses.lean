/- Reading edition
Defines a tower of finite-index normal subgroups acting on a principal cover, together
with monodromy translation, rigidity and covering properties linking log growth along
punctured discs to deck transformations.
-/

import P.GeometricBounds.C.ConfigurationCoversAndPeriodBounds

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2
open Hyperbolic2 (ComplexVec normSq2)
open Order

structure TowerConstants2 (X : Type) [TopologicalSpace X] : Type 1 where
  G : Type
  [grp : Group G]
  Z : Type
  [top : TopologicalSpace Z]
  [act : MulAction G Z]
  π : Z → X
  principal : IsPrincipalCoverOn G π univ
  N : ℕ → Subgroup G
  residual : IsResidualSequence N
  anti : Antitone N
  free : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1
  T : Type
  [basePoint30 : MulAction G T]
  t₀ : T
  c : T → T → ℝ
  orderLaws : OrderKernel c
  compose2 : ∀ (g : G) s t, c (g • s) (g • t) = c s t

attribute [instance] TowerConstants2.grp TowerConstants2.top TowerConstants2.act TowerConstants2.basePoint30

variable {X : Type} [TopologicalSpace X] {n : ℕ}

def BranchedDomain.IsMeromorphicPuncturedDisk (U : BranchedDomain X n) (σ : ℂ → X) : Prop :=
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω) ∧ ∀ i, MeromorphicAt (fun s => U.p (σ s) i) 0

def BranchedDomain.DirectionalRigidity (U : BranchedDomain X n) (θ : X → ℝ) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (C : BranchedDomain Y 1) (ι : Y → X),
  C.IsConnectedFiniteCover → ContinuousOn ι C.Ω → MapsTo ι C.Ω U.Ω → (∀ i, C.IsRegularFunction fun y => U.p (ι y) i) → C.Le (θ ∘ ι) 0 →
    ∃ ξ, ∀ y ∈ C.Ω, U.p (ι y) = ξ

namespace TowerConstants2
variable (A : TowerConstants2 X)

abbrev recursiveStep (j : ℕ) : Type := Quotient (MulAction.orbitRel (A.N j) A.Z)

def proj (j : ℕ) : A.recursiveStep j → X := Quotient.lift A.π fun _ b ⟨g, h⟩ => h ▸ A.principal.inv g.1 b

def exists_power_series_correction {i j : ℕ} (h : i ≤ j) : A.recursiveStep j → A.recursiveStep i :=
  Quotient.map' id fun _ _ ⟨g, e⟩ => ⟨⟨g.1, A.anti h g.2⟩, e⟩

def EventuallyMonodromySatisfies (σ : ℂ → X) (P : A.G → Prop) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → A.Z,
  ContinuousOn γ (Icc 0 (2 * Real.pi)) → (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = σ (circleMap 0 r θ)) →
    ∀ g : A.G, γ (2 * Real.pi) = g • γ 0 → P g

def IsPowerTranslation (m : ℝ) (g : A.G) : Prop := ∃ l : ℕ, 0 < l ∧ ∃ b, ∀ t, A.c t (g ^ l • b) = A.c t b + l * m

def MonodromyTranslatesByGrowth (U : BranchedDomain X n) (ψ : X → ℝ) : Prop := ∀ σ a, U.IsMeromorphicPuncturedDisk σ → HasLogGrowth σ ψ a → A.EventuallyMonodromySatisfies σ (A.IsPowerTranslation (-a))

def TrivialMonodromyIffZeroSlope (U : BranchedDomain X n) (θ : X → ℝ) : Prop := ∀ σ a, U.IsMeromorphicPuncturedDisk σ → HasLogGrowth σ θ a → A.EventuallyMonodromySatisfies σ fun g => g = 1 ↔ a = 0

def LiftedCurvesHaveConstantPeriod (U : BranchedDomain X n) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (C : BranchedDomain Y 1) (ι : Y → A.Z),
  C.IsConnectedFiniteCover → ContinuousOn ι C.Ω → MapsTo (A.π ∘ ι) C.Ω U.Ω → (∀ i, C.IsRegularFunction fun y => U.p (A.π (ι y)) i) →
    ∃ ξ, ∀ y ∈ C.Ω, U.p (A.π (ι y)) = ξ

def HasGrowingSlopeGap (U : BranchedDomain X n) (θ : X → ℝ) : Prop := ∃ h, U.IsRegularFunction h ∧ (∃ x ∈ U.Ω, h x ≠ 0) ∧ ∀ m : ℝ, ∀ᶠ j in atTop,
  ∀ σ a, (U.pull (A.proj j)).IsMeromorphicPuncturedDisk σ → (∃ᶠ s in 𝓝[≠] (0 : ℂ), h (A.proj j (σ s)) ≠ 0) →
    HasLogGrowth σ (θ ∘ A.proj j) a → a = 0 ∨ a ≤ -m

def SectionsAbsorbedByShift (U : BranchedDomain X n) (κ Λ : X → ℝ) : Prop :=
  ∀ j, (U.pull (A.proj j)).bergmanSpaceWithPotential (Λ ∘ A.proj j) ⊆ (U.pull (A.proj j)).boundedStepPoints ((κ + Λ) ∘ A.proj j)

def UniformCoordinateBounds (U : BranchedDomain X n) (ψ : X → ℝ) : Prop := ∀ (i k : ℕ) (V : BranchedDomain (A.recursiveStep i) (k + 1)) (L : A.recursiveStep i → ℝ)
  (c : ℝ), V.IsConnectedFiniteCover → MapsTo (A.proj i) V.Ω U.Ω → (∀ l, V.IsRegularFunction fun x => U.p (A.proj i x) l) → V.IsDifferenceOfLogWeights L →
  0 < c → (∃ᶠ j in atTop, ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.exists_power_series_correction h)).boundedStepPoints (L ∘ A.exists_power_series_correction h))) →
    ∃ᶠ l in genericFlagFilter k, (V.joinedRays l).degree3 (ψ ∘ A.proj i) ≤ 2 * (V.joinedRays l).degree3 L

end TowerConstants2

def TowerCoverProperties : Prop := ∀ (X : Type) [TopologicalSpace X] (A : TowerConstants2 X) (j : ℕ), 0 < (A.N j).index ∧
  (∀ (n : ℕ) (U : BranchedDomain X n), U.IsCoveringOfDegree (A.proj j) (A.N j).index) ∧ IsCoveringMap (A.proj j) ∧
  IsPrincipalCoverOn (A.N j) (Quotient.mk'' : A.Z → A.recursiveStep j) univ ∧
  (∀ g : A.G, ∃ e : A.recursiveStep j ≃ₜ A.recursiveStep j, ∀ z, e (Quotient.mk'' z) = Quotient.mk'' (g • z)) ∧
  ∀ i (h : i ≤ j), A.proj i ∘ A.exists_power_series_correction h = A.proj j ∧ IsCoveringMap (A.exists_power_series_correction h) ∧
    ∀ (n : ℕ) (V : BranchedDomain (A.recursiveStep i) n), V.IsCoveringOfDegree (A.exists_power_series_correction h) ((A.N j).relIndex (A.N i))

def DiscAndPullbackCompatibility : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n), U.IsFiniteCover →
  (∀ σ, U.IsMeromorphicPuncturedDisk σ → (∀ f, U.IsRegularFunction f → MeromorphicAt (f ∘ σ) 0) ∧ (∀ φ, U.IsDifferenceOfLogWeights φ → ∃ a : ℤ, HasLogGrowth σ φ a) ∧
    ∀ φ, U.IsAdmissibleFunction φ → ∃ a, HasLogGrowth σ φ a) ∧
  ∀ (k : ℕ) (Y : Type) [TopologicalSpace Y] (V : BranchedDomain Y k) (ι : Y → X), V.IsFiniteCover → ContinuousOn ι V.Ω →
    MapsTo ι V.Ω U.Ω → (∀ i, V.IsRegularFunction fun y => U.p (ι y) i) → (∀ σ, V.IsMeromorphicPuncturedDisk σ → U.IsMeromorphicPuncturedDisk (ι ∘ σ)) ∧
      (∀ f, U.IsRegularFunction f → V.IsRegularFunction (f ∘ ι)) ∧ (∀ B, U.IsLogSumOfSquares B → V.IsLogSumOfSquares (B ∘ ι)) ∧
      ∀ φ, U.IsAdmissibleFunction φ → V.IsAdmissibleFunction (φ ∘ ι)

def TowerBoundFromMonodromy : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (A : TowerConstants2 X) (ψ : X → ℝ),
  U.IsFiniteCover → U.IsAdmissibleFunction ψ → A.MonodromyTranslatesByGrowth U ψ → A.UniformCoordinateBounds U ψ

def ConstancyFromRootControl : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (A : TowerConstants2 X) (θ : X → ℝ),
  U.IsFiniteCover → U.IsAdmissibleFunction θ → A.TrivialMonodromyIffZeroSlope U θ → U.DirectionalRigidity θ → A.LiftedCurvesHaveConstantPeriod U

end ArithmeticCore.MilnorWood2
