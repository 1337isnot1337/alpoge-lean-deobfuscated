/- Reading edition
Packages dimension convexity, holomorphic division along slices, generic line restriction,
weighted integrability, curve dimension formulas, adjunction and fiber separation as
hypotheses.
-/

import P.GeometricBounds.W.WeightedExtensionAndPositivityInputs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2
open Hyperbolic2 (ComplexVec normSq2)

def SectionDimensionConvexity : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (φ B : X → ℝ), U.IsConnectedFiniteCover →
  U.IsAdmissibleFunction φ → U.IsLogSumOfSquares B → 2 * dim (U.bergmanSpaceWithPotential φ) ≤ dim (U.bergmanSpaceWithPotential (φ + B)) + dim (U.bergmanSpaceWithPotential (φ - B))

def BranchedDomain.linearForm9 {X : Type} {n : ℕ} (U : BranchedDomain X (n + 1)) (a : ComplexVec (n + 1)) (x : X) : ℂ :=
  U.p x 0 - (a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ)

def HolomorphicSliceDivision : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (a : ComplexVec (n + 1))
  (f : X → ℂ), U.IsFiniteCover → U.IsRegularAlong f → ((∀ x ∈ U.Ω, U.linearForm9 a x * f x = 0) → ∀ x ∈ U.Ω, f x = 0) ∧
  ((∀ x ∈ (U.slice a).Ω, f x = 0) → ∃ g, U.IsRegularAlong g ∧ ∀ x ∈ U.Ω, f x = U.linearForm9 a x * g x) ∧
  ((U.slice a).Δ ≠ 0 → (∀ u : ℕ, ∃ g, U.IsRegularAlong g ∧ ∀ x ∈ U.Ω, f x = U.linearForm9 a x ^ u * g x) → ∀ x ∈ U.Ω, f x = 0)

def GenericSliceDimensionFormula : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (B : X → ℝ), U.IsFiniteCover →
  U.IsLogSumOfSquares B → ∀ᶠ L in genericFlagFilter n, ∀ m : ℕ, 1 ≤ m →
    (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.bergmanSpaceWithPotential (B + (k : ℝ) • U.α)) : ℤ)) m =
      dim ((U.joinedRays L).bergmanSpaceWithPotential (B + (m : ℝ) • (U.joinedRays L).α))

def GenericLineIntegrability : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (φ : X → ℝ), U.IsFiniteCover →
  ContinuousOn φ U.Ω → U.mass2 (fun x => ENNReal.ofReal (Real.exp (φ x))) < ⊤ → ∀ᶠ L in genericFlagFilter n,
    (U.joinedRays L).mass2 (fun x => ENNReal.ofReal (Real.exp (φ x + n * (U.joinedRays L).α x))) < ⊤

def CurveSectionDimensionFormula : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BranchedDomain X 1) (B : X → ℝ) (m : ℕ), C.IsFiniteCover →
  C.IsLogSumOfSquares B → 1 ≤ m → (dim (C.bergmanSpaceWithPotential (B + (m : ℝ) • C.α)) : ℝ) = m * C.indexWeight + C.degree3 B + C.genus2

def AdjunctionInequality : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BranchedDomain X 1) (κ θ : X → ℝ) (ε : ℝ), C.IsFiniteCover →
  C.IsDifferenceOfLogWeights κ → C.IsDifferenceOfLogWeights θ → C.Le 0 θ → 0 ≤ ε →
  C.mass2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤ → C.degree3 κ - (1 + ε) * C.degree3 θ ≤ 2 * C.genus2

def SeparatesFiberPoints : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n), U.IsFiniteCover → ∃ c : ℕ,
  ∀ x₀ ∈ U.Ω, ∃ f ∈ U.boundedStepPoints ((c : ℝ) • U.α), f x₀ = 1 ∧ ∀ x ∈ U.stableLead (U.p x₀), x ≠ x₀ → f x = 0

structure GeometricInputs2 : Prop where
  saturationResult : SectionDimensionConvexity
  step8 : HolomorphicSliceDivision
  pointConsequence : GenericSliceDimensionFormula
  levelEstimate : GenericLineIntegrability
  riemannRochStep : CurveSectionDimensionFormula
  adjunction : AdjunctionInequality
  separation : SeparatesFiberPoints

end ArithmeticCore.MilnorWood2
