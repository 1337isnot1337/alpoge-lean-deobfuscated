/- Reading edition
Counts elements of S preceding j under Fintype.equivFin J on a Fintype J, proving
this rank is strictly below #{i | S i} and injective on elements satisfying S.
-/

module
public import Q.AdditionalResults.F.FiniteFieldParameterClass

@[expose] public section

namespace Wiring2
open Finset TensorRestrictions FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
noncomputable section
variable [Val]
variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

def subsetRank {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma subsetRank_lt_card (h : S j) : subsetRank S j < #{j | S j} :=
  card_lt_card ⟨fun i hi => by simp at hi ⊢; exact hi.1, fun hh => by simpa [h] using @hh j⟩
lemma eq_of_subsetRank_eq (h : S i) (h' : S j) (e : subsetRank S i = subsetRank S j) : i = j := by
  have k : ∀ i j, S i → Fintype.equivFin J i < Fintype.equivFin J j → subsetRank S i < subsetRank S j := fun i j h l =>
    card_lt_card ⟨fun a ha => by simp at ha ⊢; exact ⟨ha.1, ha.2.trans l⟩,
      fun hh => by simpa [h, l] using @hh i⟩
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with l | l | l
  exacts [absurd e (k _ _ h l).ne, (Equiv.injective _) l, absurd e (k _ _ h' l).ne']
end

end
end Wiring2
