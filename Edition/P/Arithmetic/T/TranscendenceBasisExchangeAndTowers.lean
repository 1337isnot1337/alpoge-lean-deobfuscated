/- Reading edition
Uses algebraic independence in a matroid to establish basis exchange and combines
independent families across field extensions.
-/

import P.Arithmetic.A.AlgebraicIndependenceExtensionLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal

theorem algebraic_independent_exchange : ExchangeStep := by
  intro F M σ τ _ _ _ _ _ z y hz h
  have hi : (AlgebraicIndependent.matroid F M).Indep (range z) := hz.to_subtype_range
  have := (hi.encard_le_eRk_of_subset (X := (AlgebraicIndependent.matroid F M).closure (range y)) (by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact isAlgebraic_adjoin_iff.1 (h i))).trans ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))
  rw [← image_univ, ← image_univ, hz.injective.encard_image] at this
  have := this.trans (encard_image_le _ _)
  rw [encard_univ, encard_univ, ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card] at this
  exact_mod_cast this

theorem change_of_basis_of_exchange : ComplexSubfieldFromCardBound := by
  intro hE F M _ _ _
  refine ⟨fun ⟨S, hS⟩ => ?_, fun m x y hx hy => ⟨hy, ?_⟩⟩
  · have : Algebra.IsAlgebraic (Algebra.adjoin F (S : Set M)) M :=
      ⟨fun z => isAlgebraic_adjoin_iff.1 (is_algebraic_of_mem_intermediate_field (hS ▸ mem_top))⟩
    obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := F) (S : Set M)
    have := (S.finite_toSet.subset ht).fintype
    refine ⟨_, Subtype.val ∘ (Fintype.equivFin t).symm, hb.1.comp _ (Equiv.injective _), ?_⟩
    rw [(Equiv.surjective _).range_comp]
    refine finiteDimensional_of_finite_algebraic_generators S.finite_toSet (eq_top_iff.2 fun z _ => (mem_adjoin_adjoin_iff_union _ _ z).2 ?_)
      fun z _ => hb.isAlgebraic_field.1 z
    exact adjoin.mono F _ _ subset_union_right (hS ▸ mem_top)
  · obtain ⟨T, hT⟩ := hx.exists_finset_adjoin_union_eq_top
    refine finiteDimensional_of_finite_algebraic_generators ((finite_range x).union T.finite_toSet)
      (eq_top_iff.2 fun z _ => (mem_adjoin_adjoin_iff_union _ _ z).2 (adjoin.mono F _ _ subset_union_right (hT ▸ mem_top)))
      fun z _ => by_contra fun hz => ?_
    simpa using hE F M _ _ _ x (algebraicIndependent_option_of_not_algebraic hy hz) fun _ => hx.is_algebraic_over_adjoin_range _

theorem algebraicity_transfer_of_exchange : SingleTranscendentalStep := by
  intro hE F M E _ _ _ _ _ _ _ r x S z hx hz hm u u' hu
  by_contra hu'
  have h1 := algebraicIndependent_option_of_not_algebraic hz (u := algebraMap M E u) fun h => hu ((isAlgebraic_adjoin_adjoin_iff _ _ _).1 h)
  have h2 := algebraicIndependent_option_of_not_algebraic h1 (u := algebraMap M E u') fun h => hu' (by
    rwa [range_option_elim, isAlgebraic_adjoin_adjoin_iff, ← union_assoc, ← isAlgebraic_adjoin_adjoin_iff] at h)
  have hM : ∀ c, IsAlgebraic (adjoin (adjoin F S) (range (algebraMap M E ∘ x))) (algebraMap M E c) := fun c => by
    rw [isAlgebraic_adjoin_adjoin_iff, range_comp]
    exact is_algebraic_adjoin_mono2 subset_union_right (is_algebraic_map_adjoin_image (IsScalarTower.toAlgHom F M E) (hx.is_algebraic_over_adjoin_range c))
  have := hE _ E _ _ _ (algebraMap M E ∘ x) h2 (by
    rintro (_ | _ | j)
    exacts [hM _, hM _, is_algebraic_of_mem_adjoin2 hM (fun w hw => is_algebraic_of_mem_intermediate_field
      ((mem_adjoin_adjoin_iff_union _ _ _).2 (subset_adjoin _ _ (.inl hw)))) (hm j)])
  simp at this

theorem independent_family_in_field_tower : BaseChangeStep := by
  intro F M E _ _ _ _ _ _ _ σ τ x W hx hW
  have hs := algebraic_independent_over_disjoint_adjoin (hx.free.sumElim_comp hW.free) (range .inl) .inr Sum.inr_injective (by simp)
  rw [← range_comp] at hs
  refine ⟨hs, ?_⟩
  obtain ⟨T, hT⟩ := hx.exists_finset_adjoin_union_eq_top
  let f := IsScalarTower.toAlgHom F M E
  have hr : (range fun i => algebraMap M E (x i)) = f '' range x := range_comp f x
  rw [finiteDimensional_adjoin_adjoin_iff, hr]
  refine finiteDimensional_of_finite_algebraic_generators (T.finite_toSet.image f) (eq_top_iff.2 fun z _ => (mem_adjoin_adjoin_iff_union _ _ z).2 ?_) ?_
  · have hz : z ∈ adjoin M (range W) := hW.top ▸ mem_top
    refine (Subfield.closure_le (t := (adjoin F _).toSubfield)).2 ?_ hz
    rintro _ (⟨c, rfl⟩ | hc)
    · refine adjoin.mono F _ _ ?_ (map_mem_adjoin_image f (z := c) (hT ▸ mem_top))
      rw [union_assoc, image_union]
      exact subset_union_right
    · exact subset_adjoin _ _ (.inl (.inl hc))
  · rintro _ ⟨c, -, rfl⟩
    exact is_algebraic_adjoin_mono2 subset_union_right (is_algebraic_map_adjoin_image f (hx.is_algebraic_over_adjoin_range c))

theorem model_bound_of_field_inputs : IndepStep := by
  intro hB hR hF F M E _ _ _ _ _ _ _ m x W A hx hW hA
  have h := (hB _ E).2 m _ _ (hR F M E _ _ x W hx hW) (hF F M E m x W A hx hW hA)
  refine ⟨algebraicIndependent_sum_elim (hW.free.restrictScalars (algebraMap F M).injective) h.free, ?_⟩
  rw [point2, Sum.elim_range, ← finiteDimensional_adjoin_adjoin_iff]
  exact h.fin

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
