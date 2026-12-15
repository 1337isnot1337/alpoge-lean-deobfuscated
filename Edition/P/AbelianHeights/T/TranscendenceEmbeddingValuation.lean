/- Reading edition
Embeds a function field into ℂ by sending a transcendence basis to an independent complex
family, then extends valuations compatibly to obtain the embedding statement.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.AbelianHeights2.Semistable2
open scoped NNReal Cardinal

namespace TranscendenceEmbedding

theorem exists_algebraicIndependent_of_countable (K : Type) [Field K] [Algebra K ℂ] [Countable K] (g : ℕ) :
    ∃ t : Fin g → ℂ, AlgebraicIndependent K t := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K ℂ
  have : Infinite ι := by
    by_contra hfin
    have : Finite ι := not_infinite_iff_finite.mp hfin
    have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) ℂ := hx.isAlgebraic
    have hA : #(Algebra.adjoin K (Set.range x)) ≤ ℵ₀ := by
      rw [← Cardinal.mk_congr hx.1.aevalEquiv.toEquiv]
      refine MvPolynomial.cardinalMk_le_max.trans (max_le (max_le ?_ ?_) le_rfl)
      · exact Cardinal.mk_le_aleph0
      · exact Cardinal.mk_le_aleph0
    have hC := (Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin K (Set.range x)) ℂ).trans
      (max_le hA le_rfl)
    exact not_countable_complex (Cardinal.mk_le_aleph0_iff.mp (by simpa using hC)).to_set
  let e : Fin g ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  exact ⟨x ∘ e, hx.1.comp e e.injective⟩

variable {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 ℂ] {g : ℕ}

theorem exists_algHom_to_independent {T : Fin g → F} (hT : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T) {t : Fin g → ℂ}
    (ht : AlgebraicIndependent AlgebraicNumbers3 t) : ∃ a : F →ₐ[AlgebraicNumbers3] ℂ, a ∘ T = t := by
  obtain ⟨hind, hfin⟩ := hT
  have : Algebra.IsAlgebraic (IntermediateField.adjoin AlgebraicNumbers3 (Set.range T)) F := Algebra.IsAlgebraic.of_finite _ _
  let f : IntermediateField.adjoin AlgebraicNumbers3 (Set.range T) →ₐ[AlgebraicNumbers3] ℂ := (IntermediateField.val _).comp
    (ht.aevalEquivField.toAlgHom.comp hind.aevalEquivField.symm.toAlgHom)
  obtain ⟨a, ha⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := AlgebraicNumbers3) (L := IntermediateField.adjoin AlgebraicNumbers3 (Set.range T)) (M := ℂ) (E := F) f
  refine ⟨a, funext fun i => ?_⟩
  have hTi : T i ∈ IntermediateField.adjoin AlgebraicNumbers3 (Set.range T) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have hX : hind.aevalEquivField.symm ⟨T i, hTi⟩ =
      algebraMap (MvPolynomial (Fin g) AlgebraicNumbers3) (FractionRing (MvPolynomial (Fin g) AlgebraicNumbers3)) (MvPolynomial.X i) := by
    rw [AlgEquiv.symm_apply_eq]
    ext
    simp
  have := congrArg (fun φ => φ ⟨T i, hTi⟩) ha
  simp only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hX] at this
  exact (by simpa using this :
    AlgHom.domRestrict (IntermediateField.adjoin AlgebraicNumbers3 (Set.range T)) a ⟨T i, hTi⟩ = t i)

end TranscendenceEmbedding

theorem embedding_with_valuation_extension : CountingPrerequisites → ValuationExtendsToComplex → FrameEmbeddingExists := by
  intro k extend _ F _ _ s v g T B w hT hB hw hFrame
  obtain ⟨t, ht⟩ := TranscendenceEmbedding.exists_algebraicIndependent_of_countable B g
  obtain ⟨a, ha⟩ := TranscendenceEmbedding.exists_algHom_to_independent hT.frame.basis
    (ht.restrictScalars (algebraMap AlgebraicNumbers3 B).injective)
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin AlgebraicNumbers3 (Set.range T)) F := by
    have := hT.frame.basis.2
    have : Algebra.IsAlgebraic (IntermediateField.adjoin AlgebraicNumbers3 (Set.range T)) F :=
      Algebra.IsAlgebraic.of_finite _ _
    infer_instance
  have hdis : Semistable2.isLinearlyDisjoint a B.val := fun n x hx =>
    k.linear_independent_of_base_change AlgebraicNumbers3 F B ℂ a g T hsep (ha ▸ ht) n x hx
  obtain ⟨Φ, _, _, i₁, i₂, hPhiSpec⟩ := (k.exists_universal_field_compositum F B).1 g T hT.frame.basis
  obtain ⟨l, hl₁, hl₂⟩ := ((k.exists_universal_field_compositum F B).2 ℂ a B.val).2.2 Φ i₁ i₂ hPhiSpec hdis
  have hu : isValueCompatible s (segmentPoint w B.val) := ⟨fun c => by simpa using hw c, fun y => hFrame y y.2⟩
  obtain ⟨w₀, -, hw₁, hw₂, -⟩ := k.exists_independent_valuation_extension F B Φ i₁ i₂ s g v (segmentPoint w B.val) hPhiSpec ⟨T, hT⟩ hu
  obtain ⟨w', hw'⟩ := extend Φ (l : Φ →+* ℂ) w₀
  refine ⟨a, w', ha ▸ ht, fun y => ?_, fun y hy => ?_⟩
  · rw [← hl₁, ← hw₁]
    exact hw' (i₁ y)
  · have h := hw' (i₂ ⟨y, hy⟩)
    have h₂ := congrArg (fun u : Valuation B ℝ≥0 => u ⟨y, hy⟩) hw₂
    simp only [AlgHom.coe_toRingHom] at h h₂
    rw [← AlgHom.comp_apply, hl₂] at h
    exact h.trans h₂

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
