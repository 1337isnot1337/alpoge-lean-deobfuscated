module

public import P.Auxiliary.T.TensorDegenerationAndColorConstraints
public section

/-!
Adapted from Alpöge, Anonymous and Claude, project 11, P.M00624, lines 32–67.
The finset argument uses only a bound on the cost of adding one point.
-/

open Finset AuxiliaryTheory
namespace BooleanDiagonals

-- Project 11 · P.M00624 · lines 55–67 · adapted
/-- Add the same points to two nested sets, starting with S ∩ T and S. -/
theorem submodularOfDiminishing {V : Type*} [DecidableEq V] (g : Finset V → ℝ)
    (step : ∀ {U W : Finset V}, U.Nonempty → U ⊆ W → ∀ q,
      g (insert q W) - g W ≤ g (insert q U) - g U)
    (S T : Finset V) (h : (S ∩ T).Nonempty) :
    g (S ∪ T) + g (S ∩ T) ≤ g S + g T := by
  have batch (B : Finset V) :
      g (B ∪ S) - g S ≤ g (B ∪ (S ∩ T)) - g (S ∩ T) := by
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      have cost := step (h.mono (subset_union_right (s₁ := B)))
        (union_subset_union_right (inter_subset_left (s₂ := T))) q
      rw [insert_union, insert_union]
      linarith
  have total := batch T
  rw [union_comm T S, union_eq_left.2 (inter_subset_right (s₁ := S))] at total
  linarith

variable {V : Type} [Fintype V] [DecidableEq V] {P : Type} (F : TensorValuation P)

-- Project 11 · P.M00624 · lines 37–45 · adapted
omit [Fintype V] in
/-- On the diagonal over A, a single point of S connects the new bit to all of A. -/
theorem agreeAfterInsert {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A)
    (q : V) (z : V → Bool) :
    (∀ u ∈ insert q A, ∀ v ∈ insert q A, z u = z v) ↔
      (∀ u ∈ S, z u = z q) ∧ (∀ u ∈ A, ∀ v ∈ A, z u = z v) := by
  constructor
  · intro h
    exact ⟨fun u hu => h u (mem_insert_of_mem (hSA hu)) q (mem_insert_self ..),
      fun u hu v hv => h u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)⟩
  · rintro ⟨copy, same⟩
    obtain ⟨s, hs⟩ := hS
    have atQ : ∀ u ∈ insert q A, z u = z q :=
      (forall_mem_insert ..).2 ⟨rfl, fun u hu => (same u hu s (hSA hs)).trans (copy s hs)⟩
    exact fun u hu v hv => (atQ u hu).trans (atQ v hv).symm

-- Project 11 · P.M00624 · lines 32–50 · adapted
theorem diminishing (y : V → P) {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A) (q : V) :
    (F.g fun v : (insert q A : Finset V) => y v) - (F.g fun v : A => y v) ≤
      (F.g fun v : (insert q S : Finset V) => y v) - (F.g fun v : S => y v) := by
  -- On the support of the Boolean diagonal, the bits already agree on S.
  have supported : ∀ z : V → Bool, diagonalIndicator A z ≠ 0 →
      ∀ u ∈ S, ∀ v ∈ S, z u = z v := by
    intro z hz u hu v hv
    unfold diagonalIndicator at hz
    split at hz
    · exact ‹∀ i ∈ A, ∀ j ∈ A, z i = z j› u (hSA hu) v (hSA hv)
    · exact (hz rfl).elim
  have copy := F.val_colorConstraint_le (diagonalIndicator (A := Bool) A)
    y S hS (fun _ bit => bit) supported q
  -- Read both entries of the augmented tensor from the same bit.
  have bound := le_trans
    (F.val_le_of_ratRestricts (S := diagonalIndicator (A := Bool) (insert q A))
      (RatRestricts.sub' (fun _ bit => (bit, bit)) fun z => by
        simp only [diagonalIndicator, ← ite_and]
        congr 1
        exact propext (agreeAfterInsert hS hSA q z)) y) copy
  rw [F.val_uniform, F.val_uniform] at bound
  have positive : 0 < Real.log (Fintype.card Bool) := Real.log_pos (by simp)
  apply le_of_mul_le_mul_right _ positive
  linarith

-- Project 11 · P.M00624 · lines 52–67 · adapted
theorem submodular (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) => y v) + (F.g fun v : (S ∩ T : Finset V) => y v) ≤
      (F.g fun v : S => y v) + F.g fun v : T => y v :=
  submodularOfDiminishing (fun A => F.g fun v : A => y v)
    (fun hU hUW => diminishing F y hU hUW) S T h

end BooleanDiagonals
