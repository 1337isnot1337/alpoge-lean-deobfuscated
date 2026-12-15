import RationalAbc.LocalEstimate.BlockCancellation

/-!
# Cancellation for a submodule containing the twisted line

The second alternative of archive P.M73559:97–106. A submodule N
containing the vector e₀ + w e₁ surjects onto the quotient by the
first hyperplane B. The relative indices of N and of the twisted
line against B are therefore the same. The finite case reduces to
cancellation of the line against its own pair. In the tail case
the two pairings vanish separately.
-/

noncomputable section
open RationalAbcReading.Lifts
open MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
namespace BlockSubmodule
variable {p m : ℕ}

theorem sup_line_eq_top (w : ZMod (p ^ (m + 1))) {N : BlockSubmodule p m}
    (le : twistedLine w ≤ N) : N ⊔ hyperplane p m 0 = ⊤ := by
  refine top_unique fun x hx => ?_
  clear hx
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ h k => exact Submodule.add_mem _ h k
  | single i t =>
    have mem : basisVector i ∈ N ⊔ hyperplane p m 0 := by
      rcases eq_or_ne i 0 with rfl | ne
      · have hx : basisVector 0 + w • basisVector 1 ∈ N ⊔ hyperplane p m 0 :=
          Submodule.mem_sup_left (le (Submodule.mem_span_singleton_self _))
        have hy : w • basisVector 1 ∈ N ⊔ hyperplane p m 0 :=
          Submodule.mem_sup_right (Submodule.smul_mem _ w (basis_mem one_ne_zero))
        simpa using Submodule.sub_mem _ hx hy
      · exact Submodule.mem_sup_right (basis_mem ne)
    simpa [basisVector, Finsupp.smul_single] using Submodule.smul_mem _ t mem

theorem logIndex_sup (A B : BlockSubmodule p m) : logIndex (A ⊔ B) B = logIndex A B := by
  have sup : (A ⊔ B).toAddSubgroup = A.toAddSubgroup ⊔ B.toAddSubgroup := by
    ext x
    change x ∈ A ⊔ B ↔ _
    rw [Submodule.mem_sup, AddSubgroup.mem_sup]
    rfl
  rw [logIndex, logIndex, sup, AddSubgroup.relIndex_sup_right]

theorem logIndex_above_line (w : ZMod (p ^ (m + 1))) {N : BlockSubmodule p m}
    (le : twistedLine w ≤ N) :
    logIndex N (hyperplane p m 0) = logIndex (twistedLine w) (hyperplane p m 0) := by
  rw [← logIndex_sup N, ← logIndex_sup (twistedLine w), sup_line_eq_top w le, sup_line_eq_top w le_rfl]

end BlockSubmodule
open Sampling BlockSubmodule
namespace BlockImages.PairingLaws

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
  {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
  {E : σ × Bool → Sample → ZMod (p ^ n)} {b : BlockImages ζ κ j E} (h : b.PairingLaws)
include h

theorem above {β : σ} (w : ZMod (p ^ (j β + 1))) {N : BlockSubmodule p (j β)}
    (hN : Admissible N) (le : twistedLine w ≤ N) :
    cancelsAlong (b.first β w) (b.ambient β N) := by
  have o := (b.first β w).opposite
  have e := (o.cancelsOnSteps_iff _).1 o.cancels_left
  have up : (b.first β w).up = b.ambient β (twistedLine w) := b.first_span β w
  have fg : (twistedLine w).FG := Submodule.fg_span_singleton _
  have tail := tail_hyperplane p (j β) 0
  refine (o.cancelsOnSteps_iff _).2 ?_
  rw [up, h.first_down, b.ambient_inner, b.ambient_inner] at e ⊢
  rcases hN with finite | long
  · rw [h.finite β _ _ fg fg, inf_idem, h.mixed β _ _ fg tail] at e
    rw [h.finite β _ _ finite fg, inf_eq_right.mpr le, h.mixed β _ _ finite tail,
      logIndex_above_line w le]
    exact e
  · rw [coneInner_comm _ (b.assign β (twistedLine w)), h.mixed β _ _ fg long,
      logIndex_zero le, h.tails β _ _ long tail, sup_line_eq_top w le, logIndex_zero le_rfl]
    ring

theorem incidence (β : σ) (w : ZMod (p ^ (j β + 1))) {N : BlockSubmodule p (j β)}
    (hN : Admissible N) (e : N ≤ hyperplane p (j β) 0 ∨ basisVector 0 + w • basisVector 1 ∈ N) :
    cancelsAlong (b.first β w) (b.ambient β N) := by
  rcases e with below | above
  · exact h.same w hN below
  · exact h.above w hN ((Submodule.span_singleton_le_iff_mem _ _).2 above)

end BlockImages.PairingLaws
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
