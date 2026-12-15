/- Reading edition
Shows that curve points are determined by their centers and that projective coordinate
images extend along field embeddings, then applies these facts to paired data.
-/

import P.Arithmetic.H.HeightComparisonHypothesisLadder

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly

namespace CurvePointImageExtension

theorem ext_of_generators {K : Type} [Field K] {C : SmoothCurveData K} {x y : C.RationalPoint2} (h : x.centre2 = y.centre2) : x = y := by
  obtain ⟨e, he⟩ := copy_family_assembly.hSections7 K C
  refine e.injective (Subtype.ext (ValuationSubring.toSubring_injective ?_))
  rw [he, he, h]

theorem isImage_comp_spec {X : Scheme.{0}} [IsIntegral X] {E K : Type} [Field E] [Field K] (σ : E →+* K) {n : ℕ}
    {q : Spec (.of E) ⟶ X} {s : Fin n → X.functionField} {a : Fin n → E} (h : IsImage2 q s a) :
    IsImage2 (spec σ ≫ q) s (σ ∘ a) := by
  obtain ⟨a0, u, hu⟩ := h
  refine ⟨fun e => a0 (funext fun i => σ.injective ((congrFun e i).trans (map_zero σ).symm)), u, fun i => ?_⟩
  exact (((copy_family_assembly.placeResidueProperties X E q).2.2 K σ).2 _ _).2 ⟨_, hu i, rfl⟩

end CurvePointImageExtension
open CurvePointImageExtension

theorem invariant_pair_of_image_extension (_h : HypWithBoundedness) : HeightRealizationAfterBaseChange := by
  intro Φ m F K _ _ _ _ _ _ P w C p x ⟨E, _, _, _, σ, t, i, a, b, hi, hRel, ha, hb, hw⟩ hp hx
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let ψ : E →ₐ[F] K := IsAlgClosed.lift
  let : Algebra E K := ψ.toRingHom.toAlgebra
  have e : spec (algebraMap F K) = spec (algebraMap E K) ≫ spec (algebraMap F E) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact ψ.comp_algebraMap.symm
  have hp' : IsPullback p C.hom P.C.hom (spec (algebraMap E K) ≫ spec (algebraMap F E)) := e ▸ hp
  obtain ⟨j, hj, jp⟩ : ∃ j : C.X ⟶ σ.C.X, IsPullback j C.hom σ.C.hom (spec (algebraMap E K)) ∧ j ≫ σ.p = p :=
    ⟨_, hp'.of_right' σ.change, IsPullback.lift_fst _ _ _ _⟩
  have jp' : ∀ z, σ.p (j z) = p z := fun z => by rw [← jp, Scheme.Hom.comp_apply]
  obtain ⟨-, c, hc, -⟩ := (copy_family_assembly.curve_base_change_properties F K P.C).2 C p hp
  have one : ∀ y : C.RationalPoint2, p y.centre2 = P.x.centre2 → y = c P.x := fun y hy =>
    ext_of_generators (show y.centre2 ∈ ({(c P.x).centre2} : Set C.X) from hc P.x ▸ hy)
  have ex : x = curve_base_change_from_expansions.baseChangePoint2 hj σ.x := (one x hx).trans (one _ (by
    rw [← jp', curve_base_change_from_expansions.base_change_point_centre hj, σ.point])).symm
  have xj : x.1 ≫ j ≫ i = spec (algebraMap E K) ≫ σ.x.1 ≫ i := by
    rw [← Category.assoc, ← Category.assoc, ex]
    congr 1
    exact hj.lift_fst _ _ _
  refine ⟨_, j ≫ i, hj.paste_horiz hi, ?_, E, inferInstance, inferInstance, algebraMap E K, a, b, ?_, ?_, hw⟩
  · ext z
    rw [Set.mem_preimage, Scheme.Hom.comp_apply, ← Set.mem_preimage, hRel, Set.mem_preimage, jp', Set.mem_preimage]
  · exact xj ▸ isImage_comp_spec _ ha
  · exact xj ▸ isImage_comp_spec _ hb

end ArithmeticCore.Pipeline.Localization5
