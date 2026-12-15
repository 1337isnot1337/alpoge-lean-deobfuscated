/- Reading edition
Shows algebraic independence descends along injective ring maps compatible with the
algebra structures, including from an intermediate field of ℂ containing an image field,
and from the algebraic numbers to the bottom field.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.GenericPairing
open ArithmeticCore.AbelianHeights2.Neron2 ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.AbelianHeights2.Semistable2

theorem algebraicIndependent_of_injective_tower {E K A : Type} [CommRing E] [CommRing K] [CommRing A] [Algebra E A]
    [Algebra K A] (g : E →+* K) (hg : Function.Injective g) (hc : (algebraMap K A).comp g = algebraMap E A)
    {ι : Type} {t : ι → A} (h : AlgebraicIndependent K t) : AlgebraicIndependent E t := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  have hm : MvPolynomial.map g p = 0 := h _ (by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hc, ← MvPolynomial.aeval_def]
    exact hp)
  exact MvPolynomial.map_injective g hg (by rw [hm, map_zero])

variable [Algebra AlgebraicNumbers3 ℂ]

theorem algebraicIndependent_of_range_le {E : Type} [Field E] (f : E →+* ℂ) (B : IntermediateField AlgebraicNumbers3 ℂ)
    (hf : ∀ e, f e ∈ B) {ι : Type} {t : ι → ℂ} (h : AlgebraicIndependent B t) :
    letI := f.toAlgebra; AlgebraicIndependent E t := by
  let := f.toAlgebra
  exact algebraicIndependent_of_injective_tower (f.codRestrict B hf) (f.codRestrict B hf).injective (by ext; rfl) h

theorem algebraicIndependent_bot_of_base {ι : Type} {t : ι → ℂ} (h : AlgebraicIndependent AlgebraicNumbers3 t) :
    AlgebraicIndependent (⊥ : IntermediateField AlgebraicNumbers3 ℂ) t := by
  refine algebraicIndependent_of_injective_tower (IntermediateField.botEquiv AlgebraicNumbers3 ℂ).toRingEquiv.toRingHom
    (IntermediateField.botEquiv AlgebraicNumbers3 ℂ).injective ?_ h
  ext x
  obtain ⟨c, rfl⟩ := (IntermediateField.botEquiv AlgebraicNumbers3 ℂ).symm.surjective x
  simp [IntermediateField.botEquiv_symm, ← IsScalarTower.algebraMap_apply]

omit [Algebra AlgebraicNumbers3 ℂ] in
theorem map_mem_adjoin_range {F Φ Ω : Type} [Field F] [Field Φ] [Field Ω] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 Φ]
    [Algebra AlgebraicNumbers3 Ω] (i₁ i₂ : F →ₐ[AlgebraicNumbers3] Φ) (l : Φ →ₐ[AlgebraicNumbers3] Ω)
    (h : IntermediateField.adjoin AlgebraicNumbers3 (Set.range i₁ ∪ Set.range i₂) = ⊤) (y : Φ) :
    l y ∈ IntermediateField.adjoin AlgebraicNumbers3 (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂)) := by
  have hle : IntermediateField.adjoin AlgebraicNumbers3 (Set.range i₁ ∪ Set.range i₂) ≤
      (IntermediateField.adjoin AlgebraicNumbers3 (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂))).comap l := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
  exact hle (h ▸ IntermediateField.mem_top : y ∈ IntermediateField.adjoin AlgebraicNumbers3 (Set.range i₁ ∪ Set.range i₂))

theorem eq_of_agree_on_basis (h₀ : CompositumFractionSpec) {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {g : ℕ}
    {T : Fin g → F} (hT : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T) (b b' : F →ₐ[AlgebraicNumbers3] ℂ)
    (h : letI := (b' : F →+* ℂ).toAlgebra; AlgebraicIndependent F (b ∘ T)) : isLinearlyDisjoint b b' := by
  let := (b' : F →+* ℂ).toAlgebra
  have : IsScalarTower AlgebraicNumbers3 F ℂ := IsScalarTower.of_algebraMap_eq fun c => (b'.commutes c).symm
  have : FiniteDimensional (IntermediateField.adjoin AlgebraicNumbers3 (Set.range T)) F := hT.2
  exact h₀ AlgebraicNumbers3 F F ℂ b g T inferInstance h

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.GenericPairing
