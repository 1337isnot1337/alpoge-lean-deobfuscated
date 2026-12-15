/- Reading edition
Constructs mutually inverse curve morphisms from a function field isomorphism by checking
their compositions at the generic points.
-/

import P.Curves.L.LogHeightEstimateAssembly

noncomputable section
namespace ArithmeticCore.SmoothCurveData.MainAssembly
open CategoryTheory AlgebraicGeometry IntermediateField WeightedCopyFamily

private theorem map_eq_value_at_generic_point (b : CopyFamilyHypotheses) {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L]
    (σ : X.functionField →+* L) {p : Spec (.of L) ⟶ X} {f z} (h : HasValueAt p f z) (e : p = spec σ ≫ genericFieldPoint X) :
    σ f = z := by
  have v := ((b.placeResidueProperties X X.functionField (genericFieldPoint X)).2.2 L σ).2 f z
  erw [← e] at v
  obtain ⟨_, ⟨a, rfl, rfl⟩, rfl⟩ := v.1 h
  exact congrArg (fun φ => σ (φ.hom a)) (X.stalkClosedPointTo_fromSpecStalk (genericPoint X)).symm

private theorem comp_eq_id_of_inverse_generic_maps {F : Type} [Field F] {C C' : SmoothCurveData F} (e : C'.field ≃ₐ[F] C.field) {f : C.X ⟶ C'.X}
    {g : C'.X ⟶ C.X} (hf : f ≫ C'.hom = C.hom) (hg : g ≫ C.hom = C'.hom)
    (hf' : genericFieldPoint _ ≫ f = spec (e : C'.field →+* C.field) ≫ genericFieldPoint _)
    (hg' : genericFieldPoint _ ≫ g = spec (e.symm : C.field →+* C'.field) ≫ genericFieldPoint _) : f ≫ g = 𝟙 _ := by
  have : IsDominant (genericFieldPoint C.X) := ⟨(dense_iff_closure_eq.2 (genericPoint_spec C.X)).mono
    (Set.singleton_subset_iff.2 ⟨_, Scheme.fromSpecStalk_closedPoint⟩)⟩
  refine ext_of_isDominant_of_isSeparated C.hom (by simp [hf, hg]) (genericFieldPoint C.X) ?_
  rw [reassoc_of% hf', hg', ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    show (e : C'.field →+* C.field).comp e.symm = .id _ from RingHom.ext e.apply_symm_apply]
  simp

theorem curve_iso_of_function_field_equiv : FunctionFieldIsomorphismInput := fun b F _ C C' e => by
  obtain ⟨f, hf, hf'⟩ := b.exists_embedding_extension F C C' e
  obtain ⟨g, hg, hg'⟩ := b.exists_embedding_extension F C' C e.symm
  refine ⟨⟨f, g, comp_eq_id_of_inverse_generic_maps e hf hg hf' hg', comp_eq_id_of_inverse_generic_maps e.symm hg hf hg' hf'⟩, hf, fun x x' h => ?_⟩
  obtain ⟨r, hr⟩ := b.hSections7 F C'
  let y : C'.RationalPoint2 := ⟨x.1 ≫ f, by rw [Category.assoc, hf, x.2]⟩
  have m (x : C'.RationalPoint2) (u) : u ∈ (r x).1 ↔ u ∈ localRing2 x.centre2 := hr x ▸ Iff.rfl
  have l (u) (hu : u ∈ (r y).1) : e u ∈ localRing2 x.centre2 ∧ (IsUnitAt2 x.centre2 (e u) ↔ IsUnitAt2 y.centre2 u) := by
    obtain ⟨u', h1, h2, h3, -⟩ := (b.functionExtension C.X C'.X f).2 x.centre2 u ((m y u).1 hu)
    obtain rfl := map_eq_value_at_generic_point b (e : C'.field →+* C.field) h1 hf'
    exact ⟨h2, h3⟩
  refine congrArg Subtype.val (r.injective (Subtype.ext (le_antisymm (fun u hu => (m _ _).2 ((h u).1 (l u hu).1))
    fun u hu => ((r y).1.mem_or_inv_mem u).elim id fun i => ?_)) : y = x')
  rcases eq_or_ne u 0 with rfl | u0
  · exact zero_mem _
  · simpa [m] using ((l _ i).2.1 ⟨by simpa, (l _ i).1, by simpa using (h u).2 ((m _ _).1 hu)⟩).2.2

end ArithmeticCore.SmoothCurveData.MainAssembly
