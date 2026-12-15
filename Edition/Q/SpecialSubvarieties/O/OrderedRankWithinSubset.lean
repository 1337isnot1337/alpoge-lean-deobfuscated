/- Reading edition
Defines the rank of an element among those satisfying a predicate by a fixed enumeration,
and proves this rank is below the subset size and injective on the subset.
-/

module
public import Q.SpecialSubvarieties.F.FiniteFieldParameterClass

@[expose] public section

namespace Wiring2
open Finset TensorRestrictions FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
noncomputable section
variable [Val]
variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

def growthRate {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma growth_rate_lt_card (h : S j) : growthRate S j < #{j | S j} :=
  card_lt_card <| (ssubset_iff_of_subset fun _ hk => by simp_all).2
    ⟨j, by simpa using h, by simp⟩
lemma eq_of_growth_rate_eq (h : S i) (h' : S j) (e : growthRate S i = growthRate S j) : i = j := by
  have key : ∀ {a b}, S a → Fintype.equivFin J a < Fintype.equivFin J b → growthRate S a < growthRate S b :=
    fun ha hab => card_lt_card <| (ssubset_iff_of_subset fun _ hk => by
      simp at hk ⊢; exact ⟨hk.1, hk.2.trans hab⟩).2 ⟨_, by simpa using ⟨ha, hab⟩, by simp⟩
  by_contra hNonzero
  rcases lt_or_gt_of_ne ((Fintype.equivFin J).injective.ne hNonzero) with hl | hl
  exacts [(key h hl).ne e, (key h' hl).ne' e]
end

end
end Wiring2
