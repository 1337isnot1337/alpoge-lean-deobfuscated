/- Reading edition
Defines integer combinations of three weights and packages tower bounds, integrability and
section estimates into a criterion for effectivity of κ − ψ + εα.
-/

import P.GeometricBounds.M.MonodromyTowerHypotheses

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ArithmeticCore.MilnorWood2
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} {n : ℕ}

def BranchedDomain.mixRows (U : BranchedDomain X n) (ψ κ : X → ℝ) (v : ℤ × ℤ × ℤ) : X → ℝ :=
  (v.1 : ℝ) • U.α + (v.2.1 : ℝ) • ψ + (v.2.2 : ℝ) • κ

variable [TopologicalSpace X]

def BranchedDomain.IsAdmissibleZeta (U : BranchedDomain X n) (Λ : X → ℝ) (c : ℕ) : Prop := ∀ (k r : ℕ) (σ : Fin r → X → ℂ), 0 < k →
  (∀ i, σ i ∈ U.boundedStepPoints ((k : ℝ) • Λ)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω, ∃ f, U.IsRegularAlong f ∧
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (Λ x + c * U.α x)) ∧ exists_lattice_matrix_factorization σ x₀ ^ (k : ℝ)⁻¹ * Real.exp (c * U.α x₀) ≤ ‖f x₀‖ ^ 2

structure TowerConstants2.IsPositivitySetup (A : TowerConstants2 X) (U : BranchedDomain X n) (ψ κ θ : X → ℝ) (m : ℕ) : Prop where
  regular8 : U.IsConnectedFiniteCover
  pos : 0 < m
  bound : A.UniformCoordinateBounds U ψ
  thetaEstimate : A.LiftedCurvesHaveConstantPeriod U
  spanning2 : A.HasGrowingSlopeGap U θ
  free : ∃ c : ℕ, U.IsLogSumOfSquares (κ + (c : ℝ) • U.α) ∧ U.IsLogSumOfSquares ((m : ℝ) • ψ + (c : ℝ) • U.α)
  boundary : U.IsDifferenceOfLogWeights θ ∧ U.Le 0 θ
  finite : ∀ ε > (0 : ℝ), U.mass2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤
  admissible6 : ∀ v, A.SectionsAbsorbedByShift U κ (U.mixRows ((m : ℝ) • ψ) κ v)
  exact : ∃ c : ℕ, ∀ v, U.IsAdmissibleZeta (U.mixRows ((m : ℝ) • ψ) κ v) c

def TowerWeightPositivity : Prop := ∀ (n m : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants2 X) (U : BranchedDomain X (n + 1))
  (ψ κ θ : X → ℝ), A.IsPositivitySetup U ψ κ θ m → ∀ ε > (0 : ℝ), U.Vojta (κ - ψ + ε • U.α)

end ArithmeticCore.MilnorWood2
