/- Reading edition
Proves adjoin maps along compatible embeddings, builds scalar extensions from
transcendental elements, shows they compose, and characterizes the moduli field as
elements agreeing under all pairs of extensions.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2.ScalarExtensionFacts

open IntermediateField

section

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

theorem map_mem_adjoin_image2 (i : k →+* k') (f : F →+* F')
    (hf : ∀ c, f (algebraMap k F c) = algebraMap k' F' (i c)) (S : Set F) {x : F}
    (hx : x ∈ adjoin k S) : f x ∈ adjoin k' (f '' S) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact subset_adjoin _ _ ⟨x, hx, rfl⟩
  | algebraMap c => rw [hf]; exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem isLaurentScalarExtension_of_transcendental (i : k →+* k') (j : F →+* F')
    (comm : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a))
    (gen : adjoin k' (Set.range j) = ⊤) (t : F') (ht : Transcendental k' t) : IsFunctionFieldBaseChange i j where
  comm := comm
  gen := gen
  free := by
    by_contra h
    have hint : ∀ y ∈ Set.range j, IsIntegral k' y := by
      rintro _ ⟨x, rfl⟩
      exact isAlgebraic_iff_isIntegral.mp (not_not.mp fun hx => h ⟨x, hx⟩)
    have : Algebra.IsAlgebraic k' (adjoin k' (Set.range j)) := isAlgebraic_adjoin hint
    have ht' : t ∈ adjoin k' (Set.range j) := gen ▸ mem_top
    exact ht (IntermediateField.isAlgebraic_iff.mp
      (Algebra.IsAlgebraic.isAlgebraic (⟨t, ht'⟩ : adjoin k' (Set.range j))))

end

theorem isLaurentScalarExtension_comp {k F k' F' k'' F'' : Type} [Field k] [Field F] [Algebra k F] [Field k']
    [Field F'] [Algebra k' F'] [Field k''] [Field F''] [Algebra k'' F''] {i : k →+* k'} {j : F →+* F'}
    {i' : k' →+* k''} {j' : F' →+* F''} (h : IsFunctionFieldBaseChange i j) (h' : IsFunctionFieldBaseChange i' j') :
    IsFunctionFieldBaseChange (i'.comp i) (j'.comp j) := by
  obtain ⟨x, hx⟩ := h'.free
  refine isLaurentScalarExtension_of_transcendental _ _ (fun a => by simp only [RingHom.comp_apply, h.comm, h'.comm]) ?_ _ hx
  rw [eq_top_iff, ← h'.gen, adjoin_le_iff]
  rintro _ ⟨y, rfl⟩
  have hy : y ∈ adjoin k' (Set.range j) := h.gen ▸ mem_top
  have := map_mem_adjoin_image2 i' j' h'.comm _ hy
  rw [RingHom.coe_comp, Set.range_comp]
  exact this

theorem mem_moduliField_iff {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] {μ : Ω} :
    μ ∈ fieldOfModuli Ω F ↔ ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F']
      [IsAlgClosed Ω'] (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), IsFunctionFieldBaseChange i.toRingHom j →
        IsFunctionFieldBaseChange e.toRingHom j' → i μ = e μ :=
  Iff.rfl

end ArithmeticCore.ValuedFunctionFields.curve2.ScalarExtensionFacts

namespace ArithmeticCore.ValuedFunctionFields.curve2

open IntermediateField ScalarExtensionFacts

theorem moduli_field_invariance_holds : RigidConstantsTransportStep := by
  intro _ Ω F _ _ _ _ _ Ω' F' _ _ _ _ _ i j hij μ hμ σ
  rw [mem_moduliField_iff] at hμ
  refine ⟨mem_moduliField_iff.mpr fun Ω'' F'' _ _ _ _ _ i' e' j' j'' h' h'' => ?_, ?_⟩
  · exact hμ Ω'' F'' (i'.comp i) (e'.comp i) (j'.comp j) (j''.comp j)
      (isLaurentScalarExtension_comp hij h') (isLaurentScalarExtension_comp hij h'')
  · rintro ⟨j₁, hj₁⟩
    obtain ⟨x, hx⟩ := hij.free
    have hCompat : IsFunctionFieldBaseChange ((σ : Ω' →ₐ[ℂ] Ω').comp i).toRingHom (j₁.toRingHom.comp j) := by
      refine isLaurentScalarExtension_of_transcendental _ _ (fun a => ?_) ?_ _ hx
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hij.comm, hj₁]
        rfl
      · rw [eq_top_iff]
        intro y _
        have hy : j₁.symm y ∈ adjoin Ω' (Set.range j) := hij.gen ▸ mem_top
        have := map_mem_adjoin_image2 σ.toRingEquiv.toRingHom j₁.toRingHom (fun c => hj₁ c) _ hy
        rw [← Set.range_comp] at this
        simpa using this
    exact (hμ Ω' F' i ((σ : Ω' →ₐ[ℂ] Ω').comp i) j (j₁.toRingHom.comp j) hij hCompat).symm

end ArithmeticCore.ValuedFunctionFields.curve2
