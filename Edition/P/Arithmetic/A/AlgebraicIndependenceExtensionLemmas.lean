/- Reading edition
Proves transitivity of algebraicity through adjoined algebraic sets, extends algebraically
independent families by a transcendental element or a relatively independent family, and
gives finite dimensionality criteria.
-/

import P.Arithmetic.A.AdjoinTowerAlgebraicityLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal

variable {F M E : Type} [Field F] [Field M] [Field E] [Algebra F M] [Algebra F E]

theorem isAlgebraic_of_adjoin_algebraic {F' : Type} [Field F'] [Algebra F' E] (h : ∀ c, IsAlgebraic F' (algebraMap F E c))
    {S : Set E} (hS : ∀ z ∈ S, IsAlgebraic F' z) {z : E} (hz : IsAlgebraic (adjoin F S) z) : IsAlgebraic F' z :=
  isAlgebraic_of_base_algebraic (fun c => is_algebraic_of_mem_adjoin2 h hS c.2) hz

theorem map_mem_adjoin_image (f : M →ₐ[F] E) {S : Set M} {z : M} (hz : z ∈ adjoin F S) : f z ∈ adjoin F (f '' S) := by
  rw [← adjoin_map]
  exact ⟨z, hz, rfl⟩

theorem is_algebraic_map_adjoin_image (f : M →ₐ[F] E) {S : Set M} {z : M} (hz : IsAlgebraic (adjoin F S) z) :
    IsAlgebraic (adjoin F (f '' S)) (f z) :=
  hz.ringHom_of_comp_eq (((f : M →+* E).comp (algebraMap (adjoin F S) M)).codRestrict (adjoin F (f '' S))
    fun c => map_mem_adjoin_image f c.2) (f : M →+* E) (RingHom.injective _) rfl

theorem is_algebraic_adjoin_mono2 {S T : Set E} (h : S ⊆ T) {z : E} (hz : IsAlgebraic (adjoin F S) z) : IsAlgebraic (adjoin F T) z :=
  isAlgebraic_of_base_algebraic (fun c => is_algebraic_of_mem_intermediate_field (adjoin.mono F S T h c.2)) hz

theorem range_option_elim {σ : Type} (u : E) (z : σ → E) : range (fun o : Option σ => o.elim u z) = range z ∪ {u} := by
  ext w
  simp [Option.exists, eq_comm]

theorem algebraicIndependent_option_of_not_algebraic {σ : Type} {z : σ → E} (hz : AlgebraicIndependent F z) {u : E}
    (hu : ¬IsAlgebraic (adjoin F (range z)) u) : AlgebraicIndependent F fun o : Option σ => o.elim u z :=
  (hz.option_iff_transcendental u).2 (IntermediateField.transcendental_adjoin_iff.1 hu)

theorem algebraicIndependent_sum_elim {σ τ : Type} {x : σ → E} {y : τ → E} (hx : AlgebraicIndependent F x)
    (hy : AlgebraicIndependent (adjoin F (range x)) y) : AlgebraicIndependent F (Sum.elim x y) := by
  convert (hx.sumElim (algebraicIndependent_adjoin_iff.1 hy)).comp Sum.swap Sum.swap_leftInverse.injective using 1
  funext p
  cases p <;> rfl

theorem IsFiniteTranscendenceBasis.is_algebraic_over_adjoin_range {σ : Type} {x : σ → M} (h : IsFiniteTranscendenceBasis F x) (z : M) : IsAlgebraic (adjoin F (range x)) z :=
  have := h.fin
  Algebra.IsAlgebraic.isAlgebraic z

theorem finiteDimensional_of_finite_algebraic_generators {S : Set E} (hS : S.Finite) (top : adjoin F S = ⊤) (h : ∀ z ∈ S, IsAlgebraic F z) :
    FiniteDimensional F E := by
  have := hS.to_subtype
  have := finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  rw [top] at this
  exact topEquiv.toLinearEquiv.finiteDimensional

theorem IsFiniteTranscendenceBasis.exists_finset_adjoin_union_eq_top {σ : Type} {x : σ → M} (h : IsFiniteTranscendenceBasis F x) : ∃ T : Finset M, adjoin F (range x ∪ T) = ⊤ := by
  have := h.fin
  obtain ⟨T, hT⟩ := IntermediateField.fg_of_noetherian (⊤ : IntermediateField (adjoin F (range x)) M)
  exact ⟨T, eq_top_iff.2 fun z _ => (mem_adjoin_adjoin_iff_union _ _ z).1 (hT ▸ mem_top)⟩

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
