/- Reading edition
Shows that for a model over a discrete valuation ring the curve embeds as an open
immersion whose function field matches the curve's, using a uniformizer localization.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace GenericFiberOpenAndFunctionField

lemma exists_is_localization_away {F : Type} [Field F] (O : ValuationSubring F) [IsDiscreteValuationRing O] :
    ∃ ϖ : O, IsLocalization.Away ϖ F := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine ⟨ϖ, ?_⟩
  have hinj : Function.Injective (algebraMap O F) := Subtype.val_injective
  have h0 : algebraMap O F ϖ ≠ 0 := by
    rw [ne_eq, ← map_zero (algebraMap O F), hinj.eq_iff]; exact hϖ.ne_zero
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨_, n, rfl⟩
    exact IsUnit.mk0 _ (by simpa using pow_ne_zero n h0)
  · intro z
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := O) z
    obtain ⟨n, u, hu⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hy) hϖ
    refine ⟨⟨x * ↑u⁻¹, ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
    have hu' : algebraMap O F ↑u * algebraMap O F ↑u⁻¹ = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hu0 : algebraMap O F ↑u ≠ 0 := left_ne_zero_of_mul_eq_one hu'
    simp only [hu, map_mul, map_pow]
    field_simp
    linear_combination (-algebraMap O F x) * hu'
  · intro x y h
    exact ⟨1, by simp [hinj h]⟩

open CategoryTheory AlgebraicGeometry in
theorem published_result : GenericFiberOpenAndFunctionField := by
  intro F _ C O _ 𝒳 t i ht H
  have := ht
  obtain ⟨ϖ, hϖ⟩ := exists_is_localization_away O
  have hg : IsOpenImmersion (spec O.subtype) := IsOpenImmersion.of_isLocalization (S := F) ϖ
  have : IsOpenImmersion i := MorphismProperty.of_isPullback H.flip hg
  have : QuasiCompact i :=
    MorphismProperty.of_isPullback H.flip (inferInstance : QuasiCompact (spec O.subtype))
  have : IsDominant (spec O.subtype) := by
    rw [isDominant_iff]
    exact (spec O.subtype).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have : IsSchemeTheoreticallyDominant (spec O.subtype) := .of_isDominant _
  have : IsSchemeTheoreticallyDominant i := .of_isPullback H.flip
  have : IsReduced 𝒳 := IsSchemeTheoreticallyDominant.isReduced i
  have : IrreducibleSpace 𝒳 := by
    rw [irreducibleSpace_def]
    have h1 := (IrreducibleSpace.isIrreducible_univ C.X).image i i.continuous.continuousOn
    rw [Set.image_univ] at h1
    simpa [i.denseRange.closure_range] using h1.closure
  have : IsIntegral 𝒳 := isIntegral_of_irreducibleSpace_of_isReduced 𝒳
  refine ⟨inferInstance, this, ?_⟩
  have hgen : i (genericPoint C.X) = genericPoint 𝒳 := genericPoint_eq_of_isOpenImmersion i
  have homogeneous_eq_span_variable_pow : i (genericPoint C.X) ⤳ genericPoint 𝒳 := hgen ▸ specializes_rfl
  have w : t.appTop ≫ i.appTop = (spec O.subtype).appTop ≫ C.hom.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, H.w]
  have key : t.appTop ≫ 𝒳.presheaf.germ ⊤ (genericPoint 𝒳) (by simp) ≫
      𝒳.presheaf.stalkSpecializes homogeneous_eq_span_variable_pow ≫ i.stalkMap (genericPoint C.X) =
      (spec O.subtype).appTop ≫ C.hom.appTop ≫
        C.X.presheaf.germ ⊤ (genericPoint C.X) (by simp) := by
    rw [TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap, ← reassoc_of% w]
    rfl
  let φ : 𝒳.functionField ≅ C.X.functionField :=
    𝒳.presheaf.stalkCongr (Inseparable.of_eq hgen.symm) ≪≫ asIso (i.stalkMap (genericPoint C.X))
  refine ⟨φ.commRingCatIsoToRingEquiv, fun a => ?_⟩
  change φ.hom _ = SmoothCurveData.constants2 C.hom a
  have h1 := congrArg (fun f => CommRingCat.Hom.hom f ((Scheme.ΓSpecIso (.of O)).inv a)) key
  have h2 := congrArg (fun f => CommRingCat.Hom.hom f a)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom O.subtype))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1 h2
  simp only [SmoothCurveData.constants2, φ, Iso.trans_hom, asIso_hom, TopCat.Presheaf.stalkCongr_hom,
    CommRingCat.hom_comp, RingHom.comp_apply]
  rw [h1]
  exact congrArg _ (congrArg _ h2.symm)

end GenericFiberOpenAndFunctionField

theorem generic_fibre_open_immersion : GenericFiberOpenAndFunctionField := by
  exact GenericFiberOpenAndFunctionField.published_result

end ArithmeticCore.SmoothCurveData
