/- Reading edition
Constructs a finitely generated model with prescribed transcendence basis and nonzero
coefficient by adjoining both to a finite set of field generators.
-/

module
public import P.AbelianHeights.T.ThetaJacobianIdentityReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

private theorem is_fraction_ring_of_field_adjoin_top {L K : Type} [Field L] [Field K]
    [Algebra L K] (T : Set K) (hT : IntermediateField.adjoin L T = ⊤) :
    IsFractionRing (Algebra.adjoin L T) K :=
  IsFractionRing.of_field _ _ fun z => by
    have hz : z ∈ IntermediateField.adjoin L T := hT ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨r, hr⟩, ⟨s, hs⟩, rfl⟩

theorem differential_model_of_finite_generation : differentialModelOfFiniteGeneration := by
  intro L K _ _ _ g S hS x f hx hf
  let T : Set K := (S : Set K) ∪ Set.range x ∪ {f}
  have hT : IntermediateField.adjoin L T = ⊤ := by
    rw [eq_top_iff, ← hS]
    exact IntermediateField.adjoin.mono _ _ _ (Set.subset_union_left.trans Set.subset_union_left)
  have hfin : T.Finite :=
    (S.finite_toSet.union (Set.finite_range x)).union (Set.finite_singleton f)
  have hxMem : ∀ j, x j ∈ Algebra.adjoin L T := fun j =>
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
  have hfMem : f ∈ Algebra.adjoin L T := Algebra.subset_adjoin (Or.inr rfl)
  exact ⟨{ ring := Algebra.adjoin L T
           ringFinitelyGenerated := Subalgebra.fg_def.2 ⟨T, hfin, rfl⟩
           isFractionRing := is_fraction_ring_of_field_adjoin_top T hT
           coord := fun j => ⟨x j, hxMem j⟩
           isTranscendenceBasis := hx
           coeff := ⟨f, hfMem⟩
           coeff_ne_zero := fun h => hf (congrArg Subtype.val h) }, fun _ => rfl, rfl⟩

end ArithmeticCore.AbelianHeights2
