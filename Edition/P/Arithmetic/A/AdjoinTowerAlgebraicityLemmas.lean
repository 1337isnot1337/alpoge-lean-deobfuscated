/- Reading edition
Proves that adjoining in two stages equals adjoining a union for membership, finrank,
finite dimensionality, and algebraicity, and transfers algebraicity and constant
triviality along larger base fields.
-/

import P.Arithmetic.B.BoundedFunctionSpacesAndDimensionLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal

variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem algebraic_independent_over_disjoint_adjoin {σ β : Type} {x : σ → E} (hx : AlgebraicIndependent F x) (s : Set σ) (h : β → σ)
    (hi : Function.Injective h) (hs : ∀ b, h b ∉ s) : AlgebraicIndependent (adjoin F (x '' s)) (x ∘ h) :=
  algebraicIndependent_adjoin_iff.2 ((hx.adjoin_of_disjoint (t := sᶜ) disjoint_compl_right).comp
    (fun b => ⟨h b, hs b⟩) fun _ _ e => hi (congrArg Subtype.val e))

theorem mem_adjoin_adjoin_iff_union (S T : Set E) (z : E) : z ∈ adjoin (adjoin F S) T ↔ z ∈ adjoin F (S ∪ T) := by
  rw [← adjoin_adjoin_left]; rfl

theorem finrank_adjoin_adjoin (S T : Set E) : finrank (adjoin (adjoin F S) T) E = finrank (adjoin F (S ∪ T)) E := by
  rw [← adjoin_adjoin_left]; rfl

theorem finiteDimensional_adjoin_adjoin_iff (S T : Set E) :
    FiniteDimensional (adjoin (adjoin F S) T) E ↔ FiniteDimensional (adjoin F (S ∪ T)) E := by
  rw [← adjoin_adjoin_left]; rfl

theorem isAlgebraic_adjoin_adjoin_iff (S T : Set E) (z : E) :
    IsAlgebraic (adjoin (adjoin F S) T) z ↔ IsAlgebraic (adjoin F (S ∪ T)) z := by
  rw [← adjoin_adjoin_left]; rfl

theorem isAlgebraic_of_range_subset {F' : Type} [Field F'] [Algebra F' E] (h : range (algebraMap F E) ⊆ range (algebraMap F' E))
    {z : E} (hz : IsAlgebraic F z) : IsAlgebraic F' z := by
  have : ∀ c, algebraMap F E c ∈ algebraicClosure F' E := fun c => by
    obtain ⟨c', hc⟩ := h ⟨c, rfl⟩
    exact hc ▸ (algebraicClosure F' E).algebraMap_mem c'
  let _ : Algebra F (algebraicClosure F' E) := ((algebraMap F E).codRestrict _ this).toAlgebra
  have : IsScalarTower F (algebraicClosure F' E) E := .of_algebraMap_eq fun _ => rfl
  exact (hz.tower_top (algebraicClosure F' E)).restrictScalars F'

theorem isAlgebraic_of_base_algebraic {F' : Type} [Field F'] [Algebra F' E] (h : ∀ c, IsAlgebraic F' (algebraMap F E c))
    {z : E} (hz : IsAlgebraic F z) : IsAlgebraic F' z :=
  (isAlgebraic_of_range_subset (F' := algebraicClosure F' E) (by
    rintro _ ⟨c, rfl⟩
    exact ⟨⟨_, mem_algebraicClosure_iff.2 (h c)⟩, rfl⟩) hz).restrictScalars F'

theorem is_algebraic_of_mem_adjoin2 {F' : Type} [Field F'] [Algebra F' E] (h : ∀ c, IsAlgebraic F' (algebraMap F E c))
    {S : Set E} (hS : ∀ z ∈ S, IsAlgebraic F' z) {z : E} (hz : z ∈ adjoin F S) : IsAlgebraic F' z := by
  rw [← mem_algebraicClosure_iff]
  refine (Subfield.closure_le (t := (algebraicClosure F' E).toSubfield)).2 ?_ hz
  rintro _ (⟨c, rfl⟩ | hc)
  · exact mem_algebraicClosure_iff.2 (h c)
  · exact mem_algebraicClosure_iff.2 (hS _ hc)

theorem is_algebraic_of_mem_intermediate_field {N : IntermediateField F E} {z : E} (hz : z ∈ N) : IsAlgebraic N z :=
  isAlgebraic_algebraMap (⟨z, hz⟩ : N)

theorem IsTrivialOnConstants.of_constants_range_subset {F' : Type} [Field F'] [Algebra F' E] {v : Valuation E ℝ≥0} (hWitness : IsTrivialOnConstants F' v)
    (h : range (algebraMap F E) ⊆ range (algebraMap F' E)) : IsTrivialOnConstants F v := fun c hc => by
  obtain ⟨c', e⟩ := h ⟨c, rfl⟩
  rw [← e]
  exact hWitness c' fun h0 => hc (by rw [h0, map_zero, eq_comm, map_eq_zero] at e; exact e)

theorem IsFiniteTranscendenceBasis.degree_pos2 {σ : Type} {x : σ → E} (h : IsFiniteTranscendenceBasis F x) : 0 < indexWeight F x :=
  have := h.fin
  finrank_pos

theorem IsFiniteTranscendenceBasis.algebraic_over_adjoin_image {m : ℕ} {x : Fin m → E} (h : IsFiniteTranscendenceBasis F x) [DecidableEq E] : IsAlgebraicGeneratingSet F (Finset.univ.image x) := by
  have := h.fin
  rw [IsAlgebraicGeneratingSet, Finset.coe_image, Finset.coe_univ, image_univ]
  infer_instance

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
