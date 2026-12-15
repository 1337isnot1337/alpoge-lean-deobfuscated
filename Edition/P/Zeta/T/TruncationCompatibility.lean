/- Reading edition
Shows truncation is compatible with the prime filtration property, commutes with the unit
action, and preserves controlled approximation for nonnegative error constants.
-/

module
public import P.CoordinateModels.P.PeriodicEigenboundsForGradings
public import P.Auxiliary.F.FiltrationConstructionsAndMaps
public import P.Zeta.W.WittOrbitLineSpecifications

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.ThreePointExtension
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {N : GradingRep M}

theorem primeFiltration_truncate {D : ℕ} {c : ℝ} {y : M.F} (h : N.PrimeFiltrationFamily p D c y) (A : ℝ≥0) :
    N.PrimeFiltrationFamily p D (max c 0) (y.truncate2 A) := by
  intro f hf hper a
  have hs := (h.mono (le_max_left c 0)) f hf hper
  have h0 : 0 ≤ max c 0 / (p : ℝ) ^ D := div_nonneg (le_max_right c 0) (pow_nonneg (Nat.cast_nonneg p) D)
  rw [Filtration2.step_truncate, Filtration2.step_truncate]
  split_ifs <;> first
    | exact le_top
    | exact hs a
    | exact (SubmoduleModel.Sub.endoMap_bot _).le.trans bot_le
    | (exfalso; linarith)

theorem unitAction_truncate_comm (u : (Compatibility M)ˣ) (A : ℝ≥0) (y : M.F) :
    unitAction2 u • y.truncate2 A = (unitAction2 u • y).truncate2 A := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [ValPreservingAut.smul_step_of_ne_zero, Filtration2.step_truncate, Filtration2.step_truncate, ValPreservingAut.smul_step_of_ne_zero]
  split_ifs <;> first
    | rfl
    | exact OrderIso.map_top _
    | exact OrderIso.map_bot _

theorem controlledApprox_truncate {L : Type} [CompleteValuedLattice L] {x y : Filtration2 L} {c : ℝ} (hc : 0 ≤ c) (h : ControlledApprox x y c)
    (A : ℝ≥0) : ControlledApprox (x.truncate2 A) (y.truncate2 A) c := by
  have key : ∀ {z w : Filtration2 L}, (∀ a, z.step a ≤ w.step (a - c)) →
      ∀ a, (z.truncate2 A).step a ≤ (w.truncate2 A).step (a - c) := by
    intro z w hzw a
    rw [Filtration2.step_truncate, Filtration2.step_truncate]
    split_ifs <;> first
      | exact le_top
      | exact bot_le
      | exact hzw a
      | (exfalso; linarith)
  exact ⟨key h.1, key h.2⟩

end ZetaTheory.ProjectiveLineShells.ThreePointExtension
