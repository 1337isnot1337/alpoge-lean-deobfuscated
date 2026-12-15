/- Reading edition
Proves that multiplying a finite group representation character by the induced trivial
character of a subgroup equals the induction of the restricted character.
-/

module

public import P.Zeta.I.InducedCharacterPredicates

@[expose] public section

namespace ZetaTheory

open scoped Classical

open Module


theorem character_mul_induced_one {G : Type*} [Group G] [Fintype G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (H : Subgroup G) (g : G) :
    ρ.character g * inducedCharacter H 1 g = inducedFunction2 H (fun h => ρ.character (h : G)) g := by
  have hc : ∀ x : G, ρ.character (x⁻¹ * g * x) = ρ.character g := by
    intro x; rw [mul_assoc, Representation.char_mul_comm, mul_inv_cancel_right]
  simp only [inducedCharacter, inducedFunction2, MonoidHom.one_apply, Units.val_one]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [hc]

end ZetaTheory
