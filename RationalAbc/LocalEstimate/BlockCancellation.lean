import RationalAbc.LocalEstimate.BlockPairings
import RationalAbc.LocalEstimate.SingleTwist

/-!
# Deriving coordinate cancellation from the block pairings

Archive P.M73559:78–106,211–230,242–273. We represent each positive coordinate
by the cyclic submodule spanned by its basis vector. Distinct blocks have zero
cross pairings. Within one block the second line lies in the first
hyperplane, and the negative sum is represented by the intersection
of the two hyperplanes. The positive sum is fixed by every twist
because its weights agree. This last step uses the model's fix law
in place of the archive's calculation with the span of the two lines.

The pairing laws, the model with the two negative rays, and the
block motions are still inputs. No orthogonality assumptions about
the derived sums are needed.
-/

noncomputable section
open RationalAbcReading.Lifts
open MetricCone Filter
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockImages
open Sampling BlockSubmodule

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
  {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
  {E : σ × Bool → Sample → ZMod (p ^ n)} {b : BlockImages ζ κ j E}

-- At weight one in both coordinates, the triangular twist fixes the sum.
theorem ModelInputs.twisted_sum (a : b.ModelInputs) (β : σ) (w : ZMod (p ^ (j β + 1))) :
    (b.first β 0).up ⊞₂ (b.second β).up = (b.first β w).up ⊞₂ (b.second β).up := by
  have eq (z : σ → ℤ) :
      (b.first β (z β)).up ⊞₂ (b.second β).up = twistedFiltration ζ j E z (Pi.single β 1) (Pi.single β 1) := by
    rw [← b.twist_first z β, ← b.twist_second z β, ← b.twist_add, add_zero, zero_add]
  have e := ((eq (fun _ => (w.val : ℤ))).trans (a.twist_fixed _ le_rfl)).trans (eq 0).symm
  simpa only [Pi.zero_apply, Int.cast_zero, Int.cast_natCast, ZMod.natCast_zmod_val] using e.symm

namespace PairingLaws
variable (h : b.PairingLaws)
include h

theorem other {β γ : σ} (ne : β ≠ γ) (w : ZMod (p ^ (j β + 1)))
    {N : BlockSubmodule p (j γ)} (hN : Admissible N) :
    cancelsAlong (b.first β w) (b.ambient γ N) := by
  refine ((b.first β w).opposite.cancelsOnSteps_iff _).2 ?_
  have up : (b.first β w).up = b.ambient β (twistedLine w) := b.first_span β w
  rw [up, h.first_down, h.cross γ β N (twistedLine w) ne.symm hN (.inl (Submodule.fg_span_singleton _)),
    h.cross γ β _ _ ne.symm hN (.inr (tail_hyperplane _ _ _)), add_zero]

-- A twisted line A is disjoint from any N lying in B = hyp 0.
-- When N contains a tail, its two pairings agree with those of B.
theorem same {β : σ} (w : ZMod (p ^ (j β + 1))) {N : BlockSubmodule p (j β)}
    (hN : Admissible N) (le : N ≤ hyperplane p (j β) 0) :
    cancelsAlong (b.first β w) (b.ambient β N) := by
  have o := (b.first β w).opposite
  have e := (o.cancelsOnSteps_iff _).1 o.cancels_right
  have up : (b.first β w).up = b.ambient β (twistedLine w) := b.first_span β w
  have fg : (twistedLine w).FG := Submodule.fg_span_singleton _
  have tail := tail_hyperplane p (j β) 0
  refine (o.cancelsOnSteps_iff _).2 ?_
  rw [up, h.first_down, b.ambient_inner, b.ambient_inner] at e ⊢
  rcases hN with finite | long
  · rw [h.finite β _ _ finite fg, inf_line_eq_bot w le, logIndex_zero le_rfl,
      h.mixed β _ _ finite tail, logIndex_zero le]
    ring
  · rw [coneInner_comm _ (b.assign β (twistedLine w)), h.mixed β _ _ fg tail,
      h.tails β _ _ tail tail, sup_idem] at e
    rw [coneInner_comm _ (b.assign β (twistedLine w)), h.mixed β _ _ fg long,
      logIndex_line w le, h.tails β _ _ long tail, sup_eq_right.mpr le]
    exact e

theorem second_up (β : σ) (w : ZMod (p ^ (j β + 1))) (γ : σ) :
    cancelsAlong (b.first β w) (b.second γ).up := by
  rw [b.second_line]
  rcases eq_or_ne β γ with rfl | ne
  · exact h.same w (.inl (Submodule.fg_span_singleton _))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (basis_mem one_ne_zero))
  · exact h.other ne w (.inl (Submodule.fg_span_singleton _))

theorem down_sum (β : σ) :
    (b.first β 0).down ⊞₂ (b.second β).down =
      b.ambient β (hyperplane p (j β) 0 ⊓ hyperplane p (j β) 1) := by
  rw [h.first_down, h.second_down]
  unfold ambient
  rw [← b.intoAmbient_box, h.modular β _ _ (.inr (tail_hyperplane _ _ _))
    (.inr (tail_hyperplane _ _ _)), sup_hyperplanes, h.top, zero_box]

theorem coordinateCancellation (a : b.ModelInputs)
    (first : ∀ β r, a.model.C.cell {ω | r ≤ -(ω β).1} = (b.first β 0).down.step r)
    (second : ∀ β r, a.model.C.cell {ω | r ≤ -(ω β).2} = (b.second β).down.step r) :
    a.CoordinateCancellation where
  first_down := first
  second_down := second
  distinct := by
    intro β γ ne w v
    have up : (b.first γ v).up = b.ambient γ (twistedLine v) := b.first_span γ v
    rw [up, h.first_down]
    exact ⟨h.other ne w (.inl (Submodule.fg_span_singleton _)),
      h.other ne w (.inr (tail_hyperplane _ _ _))⟩
  second := h.second_up
  second_other_down := by
    intro β γ ne w
    rw [h.second_down]
    exact h.other ne w (.inr (tail_hyperplane _ _ _))
  same_sum := by
    intro β w
    rw [a.twisted_sum β w, h.down_sum]
    have o := (b.first β w).opposite
    refine ⟨o.cancels_box o.cancels_left (h.second_up β w β), h.same w (.inr ?_) inf_le_left⟩
    exact (eventually_gt_atTop (1 : ℕ)).mono fun i hi => ⟨basis_mem (by omega), basis_mem hi.ne'⟩

end PairingLaws
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.BlockImages
