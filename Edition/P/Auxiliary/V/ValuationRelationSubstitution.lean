/- Reading edition
Defines coordinatewise substitution on LocalRelation with its evaluation law,
lifts relations along any V.Le V' via input reindexing, and shows Val.empty2.Le V.
-/

module

public import P.Auxiliary.V.ValuationBasedRepresentationSize

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open W (F)
noncomputable section

def LocalRelation.sub2 [V : Val] (f : LocalRelation) (φ : RelationInput → F → F) : LocalRelation :=
  f.map (fun s v => s fun t => φ (.inl t) (v t)) fun c =>
    (c.1, fun a => c.2.1 (φ (.inl 0) a), fun k a => c.2.2 k (φ (.inr k) a))

lemma LocalRelation.ev_substitution [V : Val] (f : LocalRelation) (φ : RelationInput → F → F) (v : RelationInput → F) :
    (f.sub2 φ).ev v = f.ev fun t => φ t (v t) := by
  cases f <;> rfl

lemma LocalRelation.exists_lift_of_le {V V' : Val} (h : V.Le V') (f : @LocalRelation V) :
    ∃ (f' : @LocalRelation V') (r : @RelationInput V' → @RelationInput V), ∀ v, @LocalRelation.ev V' f' (fun t =>
        v (r t)) = @LocalRelation.ev V f v := by
  rcases f with s | ⟨t, gate, lit⟩
  · exact ⟨.inl s, Sum.elim .inl fun _ => .inl 0, fun v => rfl⟩
  · obtain ⟨t', e, hVar, hφ⟩ := h t
    refine ⟨.inr (t', gate, Function.extend e lit fun _ => id),
      Sum.elim .inl (Function.extend e .inr fun _ => .inl 0), fun v => ?_⟩
    simp only [LocalRelation.ev, Sum.elim_inl, Sum.elim_inr, hVar, hφ, e.injective.extend_apply]

lemma Val.empty_le (V : Val) : Val.empty2.Le V := fun t => t.elim

end
end AuxiliaryTheory.SignedSumProduct
