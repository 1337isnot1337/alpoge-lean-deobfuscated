/- Reading edition
Proves points from valid tables vanishing on the window cancel on steps between two model
points whose labels have distinct residues.
-/

module
public import P.Zeta.O.OppositeModelPointsAtDistinctResidues
public import P.Zeta.G.GramNonnegativityOffWindow

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.StandardDigitPoints
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem vanishing_table_cancels_on_model_pair (hW : ZeroEstimates.StandardWindowConventions) (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) (hWithin4 : withinBounds p (indicatorWeight U) lam) {u v : IntegralProjectivePoint} (huv : IntegralProjectivePoint.weightLevelSet p u ≠ IntegralProjectivePoint.weightLevelSet p v) {a : ProfileFamily r}
    (ha : IsDecreasingTable 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : IntegralProjectivePoint) :
    Filtration2.CancelsOnSteps (point2 S U lam ι r u) (point2 S U lam ι r v) (nodeShellPoint S 1 a (digitIndex ι r) w) := by
  have hApply := point_models_opposite S (ι := ι) (r := r) hW hUo hUI hWithin4 huv
  rw [hApply.compatible_iff_inner_add_eq_zero]
  have h1 := GramPositivity.gram_vanishing_model_nonneg S (ι := ι) hW hUo hUI hWithin4 ha haU w u
  have h2 := GramPositivity.gram_vanishing_model_nonneg S (ι := ι) hW hUo hUI hWithin4 ha haU w v
  have h3 := hApply.inner_add_inner_nonpos (nodeShellPoint S 1 a (digitIndex ι r) w)
  linarith

end ZetaTheory.ProjectiveLineShells.StandardDigitPoints
