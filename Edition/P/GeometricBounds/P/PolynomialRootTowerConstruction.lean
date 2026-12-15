/- Reading edition
Defines a tower of polynomial roots over a base cover, specifies its separability
condition, and establishes analytic and norm properties of the base projection.
-/

import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs
import P.GeometricBounds.F.FiberSumsAndLocalSectionUniqueness

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials.PolynomialRootTower
open ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

variable {B : Type} {k d : ℕ}

def firstCoordinate (ξ : ComplexVec 2) : ComplexVec 1 := fun _ => ξ 0

def rootTower (U : BranchedDomain B 1) (u : B → WeightedPlaneAndMonicCoefficients k d) (Δ : MvPolynomial (Fin 2) ℂ) : BranchedDomain (B × ℂ × ℂ) 2 :=
  ⟨{z | z.1 ∈ U.Ω ∧ MvPolynomial.eval ![U.p z.1 0, z.2.1] Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2},
    fun z => ![U.p z.1 0, z.2.1], Δ⟩

def IsAdmissibleTowerPolynomial (U : BranchedDomain B 1) (u : B → WeightedPlaneAndMonicCoefficients k d) (Δ : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ ξ : ComplexVec 2, MvPolynomial.eval ξ Δ ≠ 0 →
    MvPolynomial.eval (firstCoordinate ξ) U.Δ ≠ 0 ∧ ∀ x ∈ U.stableLead (firstCoordinate ξ), ((u x).F (ξ 1)).Separable

theorem base_projection_pair (v : ComplexVec 1) (t : ℂ) : firstCoordinate ![v 0, t] = v :=
  funext fun i => by rw [Subsingleton.elim i 0]; rfl

theorem analyticAt_base_projection (ξ : ComplexVec 2) : AnalyticAt ℂ firstCoordinate ξ :=
  AnalyticAt.pi fun _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt ξ

theorem continuous_base_projection : Continuous firstCoordinate := continuous_pi fun _ => continuous_apply 0

theorem eval_rename_base_projection (ξ : ComplexVec 2) (Q : MvPolynomial (Fin 1) ℂ) :
    MvPolynomial.eval ξ (MvPolynomial.rename (fun _ => 0) Q) = MvPolynomial.eval (firstCoordinate ξ) Q :=
  MvPolynomial.eval_rename _ _ _

theorem base_projection_norm_sq_le (ξ : ComplexVec 2) : normSq2 (firstCoordinate ξ) ≤ normSq2 ξ := by
  rw [Hyperbolic2.normSq2, Fin.sum_univ_one]
  exact norm_sq_apply_le_sum_norm_sq ξ 0

end ArithmeticCore.MilnorWood2.FiltrationDifferentials.PolynomialRootTower
