import RationalAbc.LocalEstimate.BlockIncidence

/-!
# A joint cell model for the two signed coordinates at each slot

Archive P.M73559:57–62,108–131. Pairings of distinct blocks vanish.
Within a block the second line belongs to the first hyperplane and
the untwisted first line belongs to the second hyperplane. Both incidences are
needed here, since the cell model must identify both negative rays.

The pairings prove existence of a measure lattice with the signed cells.
Any Gaussian model with these cell identities and the splitting property
gives coordinate cancellation. We also give the specialization to a chosen
witness. The Gaussian law and quantitative estimates remain inputs.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockImages
open Sampling BlockSubmodule

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
  {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
  {E : σ × Bool → Sample → ZMod (p ^ n)} (b : BlockImages ζ κ j E)

/-- Closed rays of each coordinate and the splitting property common to
the whole family. The splitting hypothesis tests both coordinate pairs. -/
structure SignedCells (C : MeasureLattice (PairSample σ) (W.M.Sub Unit)) : Prop where
  first_up : ∀ β a, C.cell {ω | a ≤ (ω β).1} = (b.first β 0).up.step a
  first_down : ∀ β a, C.cell {ω | a ≤ -(ω β).1} = (b.first β 0).down.step a
  second_up : ∀ β a, C.cell {ω | a ≤ (ω β).2} = (b.second β).up.step a
  second_down : ∀ β a, C.cell {ω | a ≤ -(ω β).2} = (b.second β).down.step a
  split : ∀ S, (∀ β, cancelsAt (b.first β 0) S ∧ cancelsAt (b.second β) S) → C.RespectsCells S

namespace PairingLaws
variable {b}
variable (h : b.PairingLaws)
include h

theorem first_second (β γ : σ) :
    cancelsAlong (b.first β 0) (b.second γ).up ∧
    cancelsAlong (b.first β 0) (b.second γ).down := by
  refine ⟨h.second_up _ _ _, ?_⟩
  rw [h.second_down]
  rcases eq_or_ne β γ with rfl | ne
  · refine h.incidence β 0 (.inr (tail_hyperplane _ _ _)) (.inr ?_)
    rw [zero_smul, add_zero]
    exact basis_mem zero_ne_one
  · exact h.other ne _ (.inr (tail_hyperplane _ _ _))

theorem second_other {β γ : σ} (ne : β ≠ γ) {N : BlockSubmodule p (j γ)}
    (hN : Admissible N) : cancelsAlong (b.second β) (b.ambient γ N) := by
  refine ((b.second β).opposite.cancelsOnSteps_iff _).2 ?_
  rw [b.second_line, h.second_down, h.cross γ β N (secondLine p (j β)) ne.symm hN
    (.inl (Submodule.fg_span_singleton _)), h.cross γ β _ _ ne.symm hN
    (.inr (tail_hyperplane _ _ _)), add_zero]

theorem orthogonal :
    LatticeFiltration.OrthogonalPairs (fun q => (b.coordinateFiltration q).up)
      (fun q => (b.coordinateFiltration q).down) := by
  refine ⟨fun q => (b.coordinateFiltration q).opposite, ?_⟩
  rintro ⟨β, i⟩ ⟨γ, k⟩
  cases i <;> cases k
  · change cancelsAlong (b.first β 0) (b.first γ 0).up ∧ cancelsAlong (b.first β 0) (b.first γ 0).down
    rcases eq_or_ne β γ with rfl | ne
    · exact ⟨(b.first β 0).opposite.cancels_left, (b.first β 0).opposite.cancels_right⟩
    · have up : (b.first γ 0).up = b.ambient γ (twistedLine 0) := b.first_span γ 0
      rw [up, h.first_down]
      exact ⟨h.other ne 0 (.inl (Submodule.fg_span_singleton _)), h.other ne 0 (.inr (tail_hyperplane _ _ _))⟩
  · exact h.first_second β γ
  · exact (b.second β).opposite.reverse_cancellation (b.first γ 0).opposite
      (h.first_second γ β).1 (h.first_second γ β).2
  · change cancelsAlong (b.second β) (b.second γ).up ∧ cancelsAlong (b.second β) (b.second γ).down
    rcases eq_or_ne β γ with rfl | ne
    · exact ⟨(b.second β).opposite.cancels_left, (b.second β).opposite.cancels_right⟩
    · rw [b.second_line, h.second_down]
      exact ⟨h.second_other ne (.inl (Submodule.fg_span_singleton _)), h.second_other ne (.inr (tail_hyperplane _ _ _))⟩

theorem exists_signedCells : ∃ C, b.SignedCells C := by
  obtain ⟨C, coord, split⟩ := h.orthogonal.exists_joint_cells
  let π : (σ × Bool → ℝ) → PairSample σ := fun x β => (x (β, false), x (β, true))
  have meas : Measurable π := by fun_prop
  refine ⟨C.pushforward π meas, fun β a => (coord (β, false) a).1,
    fun β a => (coord (β, false) a).2, fun β a => (coord (β, true) a).1,
    fun β a => (coord (β, true) a).2, fun S hS F hF => split S (fun ⟨β, i⟩ => ?_) _ (meas hF)⟩
  cases i
  exacts [(hS β).1, (hS β).2]

def jointCells : MeasureLattice (PairSample σ) (W.M.Sub Unit) :=
  h.exists_signedCells.choose

theorem signedCells_joint : b.SignedCells h.jointCells := h.exists_signedCells.choose_spec

theorem cancellation_of_signed_cells (a : b.ModelInputs) (cells : b.SignedCells a.model.C) :
    a.CoordinateCancellation :=
  h.coordinateCancellation a cells.first_down cells.second_down

theorem cancellation_of_joint (a : b.ModelInputs) (he : a.model.C = h.jointCells) :
    a.CoordinateCancellation := by
  have cells : b.SignedCells a.model.C := he.symm ▸ h.signedCells_joint
  exact h.cancellation_of_signed_cells a cells

end PairingLaws
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockImages
