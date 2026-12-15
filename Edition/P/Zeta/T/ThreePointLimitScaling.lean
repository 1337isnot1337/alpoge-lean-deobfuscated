/- Reading edition
Shows that under eventual prime filtration hypotheses some positive rescaling of a bounded
step point has three point limits controlled within 3/pᴰ of inverse torus actions.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.P.PeriodicEigenboundsForGradings
public import P.CoordinateModels.G.GradingThreePointTorusApprox
public import P.Zeta.S.ScaleControlForFiltrations
public import P.Zeta.T.ThreePointTorusApproximation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {N : GradingRep M}

theorem exists_scale_threePointLimit_approx (law_basis_singleton_zero : ∀ a, N.up.extendedGroupLaw {a} = 0) {y : M.F} {A : ℝ}
    (htop : ∀ a, a < -A → y.step a = ⊤) (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ}
    (hfp : ∀ D, D₀ ≤ D → N.PrimeFiltrationFamily p D c y) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : ℕ) (t : (PrimeFieldClosure p)ˣ), (t : PrimeFieldClosure p) ^ p ^ D ≠ 1 →
      AuxiliaryTheory.CoordinateModels.ControlledApprox (gradingThreePointLimit N (C⁻¹ • y) ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p)) (unitAction2 (N.tor p D t)⁻¹ • C⁻¹ • y)
        (3 / (p : ℝ) ^ D) := by
  obtain ⟨C, hC, hs⟩ := UniformScaleControl.exists_scale_controlled htop hbot hfp
  exact ⟨C, hC, fun D t ht => ThreePointTorusApprox.torus_inverse_three_point_approx law_basis_singleton_zero hs D t ht⟩

end ZetaTheory.ProjectiveLineShells
