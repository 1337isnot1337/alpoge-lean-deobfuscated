import RationalAbc.LocalEstimate.BlockCells

/-!
# Invariance when the second weights dominate the first

Archive P.M73559:294–315 uses a general rule for shearing residues.
Here `twist_fixed` proves invariance for all twists of these block
images when s ≤ t. Replacing e₀ by e₀ + w e₁ preserves the span
together with e₁ and the zero intersection with the second line.
Modularity and the value at ⊥ give invariance for weights (1,1).
Scale and sum, then add weights (0,t − s). The latter invariance
uses only the unchanged second coordinates (`twist_vertical`).
-/

noncomputable section
open RationalAbcReading.Lifts
open MetricCone
open scoped NNReal
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
namespace BlockSubmodule
variable {p m : ℕ}

theorem joined_lines (w : ZMod (p ^ (m + 1))) :
    twistedLine w ⊔ secondLine p m = twistedLine 0 ⊔ secondLine p m := by
  have mem (v : ZMod (p ^ (m + 1))) :
      basisVector 0 + v • basisVector 1 ∈ twistedLine v ⊔ secondLine p m :=
    Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have scaled (v : ZMod (p ^ (m + 1))) :
      w • basisVector 1 ∈ twistedLine v ⊔ secondLine p m :=
    Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
    rw [twistedLine, Submodule.span_singleton_le_iff_mem]
  · simpa using add_mem (mem 0) (scaled 0)
  · simpa using Submodule.sub_mem _ (mem w) (scaled w)

theorem lines_disjoint (w : ZMod (p ^ (m + 1))) :
    Disjoint (twistedLine w) (secondLine p m) := by
  have le : secondLine p m ≤ hyperplane p m 0 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (basis_mem one_ne_zero)
  exact (disjoint_iff.mpr (inf_line_eq_bot w le)).symm

end BlockSubmodule
open Sampling BlockSubmodule
namespace BlockImages
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ}
  {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ}
  {E : σ × Bool → Sample → ZMod (p ^ n)} (b : BlockImages ζ κ j E)

include b in
theorem twist_zero (z : σ → ℤ) : twistedFiltration ζ j E z 0 0 = 0 := by
  simpa [MetricCone.zero_smul'] using b.twist_smul z 0 0 0

include b in
theorem twist_vertical (z : σ → ℤ) (s : σ → ℝ≥0) :
    twistedFiltration ζ j E z 0 s = twistedFiltration ζ j E 0 0 s := by
  induction s using Pi.single_induction with
  | zero => rw [b.twist_zero, b.twist_zero]
  | add s t hs ht =>
    simpa only [add_zero] using
      (b.twist_add z 0 s 0 t).trans ((congrArg₂ (· ⊞₂ ·) hs ht).trans (b.twist_add 0 0 s 0 t).symm)
  | single β c =>
    have one := (b.twist_second z β).trans (b.twist_second 0 β).symm
    have scaled := (b.twist_smul z c 0 (Pi.single β 1)).trans
      ((congrArg (c • ·) one).trans (b.twist_smul 0 c 0 (Pi.single β 1)).symm)
    simpa only [_root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] using scaled

namespace PairingLaws
variable {b}
variable (h : b.PairingLaws)
include h

theorem sum_of_lines (β : σ) (w : ZMod (p ^ (j β + 1))) :
    (b.first β w).up ⊞₂ (b.second β).up =
      b.ambient β (twistedLine 0 ⊔ secondLine p (j β)) := by
  have up : (b.first β w).up = b.ambient β (twistedLine w) := b.first_span β w
  rw [up, b.second_line]
  unfold ambient
  rw [← b.intoAmbient_box, h.modular β (twistedLine w) (secondLine p (j β))
    (.inl (Submodule.fg_span_singleton _)) (.inl (Submodule.fg_span_singleton _)),
    (lines_disjoint w).eq_bot, b.bot, box_zero, joined_lines w]

theorem twist_diagonal (z : σ → ℤ) (s : σ → ℝ≥0) :
    twistedFiltration ζ j E z s s = twistedFiltration ζ j E 0 s s := by
  induction s using Pi.single_induction with
  | zero => rw [b.twist_zero, b.twist_zero]
  | add s t hs ht => rw [b.twist_add z s s t t, b.twist_add 0 s s t t, hs, ht]
  | single β c =>
    have unit (v : σ → ℤ) : twistedFiltration ζ j E v (Pi.single β 1) (Pi.single β 1) =
        b.ambient β (twistedLine 0 ⊔ secondLine p (j β)) := by
      have e := b.twist_add v (Pi.single β 1) 0 0 (Pi.single β 1)
      rw [add_zero, zero_add, b.twist_first, b.twist_second, h.sum_of_lines] at e
      exact e
    have one := (unit z).trans (unit 0).symm
    have scaled := (b.twist_smul z c (Pi.single β 1) (Pi.single β 1)).trans
      ((congrArg (c • ·) one).trans (b.twist_smul 0 c (Pi.single β 1) (Pi.single β 1)).symm)
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using scaled

theorem twist_fixed (z : σ → ℤ) {s t : σ → ℝ≥0} (hst : s ≤ t) :
    twistedFiltration ζ j E z s t = twistedFiltration ζ j E 0 s t := by
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  simpa only [add_zero] using
    (b.twist_add z s s 0 u).trans ((congrArg₂ (· ⊞₂ ·) (h.twist_diagonal z s)
      (b.twist_vertical z u)).trans (b.twist_add 0 s s 0 u).symm)

end PairingLaws
end BlockImages
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
