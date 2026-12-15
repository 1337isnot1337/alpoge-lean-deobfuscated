import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Perm
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Convert

/-!
# Matching finite random variables by a permutation

Choose a permutation with the fewest mismatches. If the second value at
one bad point equals the first value at another bad point, swapping the
two images strictly improves the score. Consequently the event consisting
of first values at bad points witnesses the full mismatch probability.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

noncomputable section

namespace RationalAbcReading.Preliminary.ResidueSampling

-- Project 11 · P.M63189 · lines 13–16
namespace FiniteLaw
variable {Ω : Type*} [Fintype Ω]
open Classical in
def probability (p : Ω → Prop) : ℝ := (Finset.univ.filter p).card / Fintype.card Ω
end FiniteLaw

-- Project 11 · P.M17797 · lines 103–109
theorem probability_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    FiniteLaw.probability (fun x => p (e x)) = FiniteLaw.probability p := by
  classical
  unfold FiniteLaw.probability
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e fun x => by simp

-- Project 11 · P.M12605 · lines 35–67
variable {Γ : Type}
open Classical in
theorem match_by_permutation {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    FiniteLaw.probability (fun x => f x ≠ f' (e x)) = FiniteLaw.probability (fun x => f x ∈ A) - FiniteLaw.probability fun x => f' x ∈ A := by
  let D : Equiv.Perm X → Finset X := fun e => Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  obtain ⟨e, he⟩ := Finite.exists_min fun e => (D e).card
  -- At a minimum a swap cannot repair even one disagreement at no extra cost.
  have key : ∀ x ∈ D e, ∀ y ∈ D e, f' (e x) ≠ f y := fun x hx y hy eq => by
    refine (he (e * Equiv.swap x y)).not_gt (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => ?_⟩)
    · by_cases hzx : z = x
      · exact hzx ▸ hx
      by_cases hzy : z = y
      · exact hzy ▸ hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · have := sub hy
      rw [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at this
      exact this eq.symm
  -- Collect the first values on the bad set and count this event in both laws.
  refine ⟨e, f '' D e, ?_⟩
  have split : (Finset.univ.filter fun x => f x ∈ f '' D e) =
      D e ∪ Finset.univ.filter fun x => f' (e x) ∈ f '' D e := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have disjoint : Disjoint (D e) (Finset.univ.filter fun x => f' (e x) ∈ f '' D e) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key x hx y hy eq.symm
  rw [← probability_equiv e fun x => f' x ∈ f '' D e, eq_sub_iff_add_eq]
  unfold FiniteLaw.probability
  rw [← add_div, ← Nat.cast_add]
  congr 2
  convert (Finset.card_union_of_disjoint disjoint).symm.trans (congrArg Finset.card split.symm)

end RationalAbcReading.Preliminary.ResidueSampling
