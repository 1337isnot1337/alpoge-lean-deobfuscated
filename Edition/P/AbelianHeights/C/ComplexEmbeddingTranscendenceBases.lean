/- Reading edition
Shows complex embeddings preserve algebraicity over adjoined subfields, and that a
transcendence basis maps to an algebraically independent complex family over which every
embedded element is algebraic.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.ComplexTranscendence
open ArithmeticCore.AbelianHeights2.Neron2 ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.AbelianHeights2.Semistable2 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra AlgebraicNumbers3 ℂ]

omit [Algebra AlgebraicNumbers3 ℂ] in
theorem isAlgebraic_map_of_adjoin {L F : Type} [Field L] [Field F] [Algebra L F] [Algebra L ℂ] {ι : Type}
    (x : ι → F) (χ : F →ₐ[L] ℂ) (M : IntermediateField L ℂ) (hM : ∀ i, χ (x i) ∈ M) {y : F}
    (hy : IsAlgebraic (adjoin L (Set.range x)) y) : IsAlgebraic M (χ y) := by
  have hle : (adjoin L (Set.range x)).map χ ≤ M := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hM i
  let f : adjoin L (Set.range x) →+* M :=
    (χ.toRingHom.comp (algebraMap (adjoin L (Set.range x)) F)).codRestrict M
      fun e => hle ((map_mem_map _ χ).mpr e.2)
  exact hy.ringHom_of_comp_eq f χ f.injective (by ext e; rfl)

theorem complex_embedding_transcendence_basis {K : Ground2} {F : Type} [Field F] [Algebra K F] {g : ℕ} {x : Fin g → F} (hx : IsFiniteTranscendenceBasis2 K x)
    (χ : F →+* ℂ) (hχ : χ.comp (algebraMap K F) = base_proof K) :
    AlgebraicIndependent AlgebraicNumbers3 (χ ∘ x) ∧ ∀ y, IsAlgebraicOver (χ ∘ x) (χ y) := by
  let chiAlgHom : F →ₐ[K] ℂ := { χ with commutes' := fun k => RingHom.congr_fun hχ k }
  refine ⟨(hx.1.map' (f := chiAlgHom) χ.injective).extendScalars AlgebraicNumbers3, fun y => ?_⟩
  have := hx.2
  exact isAlgebraic_map_of_adjoin x chiAlgHom ((adjoin AlgebraicNumbers3 (Set.range (χ ∘ x))).restrictScalars K)
    (fun i => subset_adjoin AlgebraicNumbers3 _ (Set.mem_range_self i)) (Algebra.IsAlgebraic.isAlgebraic y)

theorem algebraic_over_image_of_basis {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {g : ℕ} {T : Fin g → F} (hT : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T)
    (a : F →ₐ[AlgebraicNumbers3] ℂ) (y : F) : IsAlgebraicOver (a ∘ T) (a y) := by
  have := hT.2
  exact isAlgebraic_map_of_adjoin T a _ (fun i => subset_adjoin AlgebraicNumbers3 _ (Set.mem_range_self i))
    (Algebra.IsAlgebraic.isAlgebraic y)

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.ComplexTranscendence
