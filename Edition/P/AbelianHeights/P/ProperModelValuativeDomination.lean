/- Reading edition
Uses the valuative existence criterion for proper models to show every valuation subring
containing the coefficients dominates some local ring of the model.
-/

module
public import P.AbelianHeights.C.CenterOfSpecMorphism

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2
open CategoryTheory AlgebraicGeometry

private lemma from_spec_stalk_generic_point_comp_hom {L : Type} [Field L] (A : AbelianVariety2 L) :
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap L A.functionField2)) := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of L)).inv,
    ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap L A.functionField2)),
    Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rfl

public theorem valuation_ring_dominates_local_ring : properLocalRingDominated := by
  intro L R _ _ _ _ _ _ _ _ A 𝒩 hP O hO
  have hV : ValuativeCriterion.Existence 𝒩.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) 𝒩.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  let c : R →+* O := ((algebraMap L A.functionField2).comp (algebraMap R L)).codRestrict O hO
  let Q : ValuativeCommSq 𝒩.hom :=
    { R := O, K := A.functionField2, i₁ := A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.generic2,
      i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by
        rw [Category.assoc, 𝒩.isPullback.w, ← Category.assoc, from_spec_stalk_generic_point_comp_hom]
        simp only [← Spec.map_comp]
        rfl⟩ }
  obtain ⟨l⟩ := (hV Q).exists_lift
  obtain ⟨z, hz⟩ := neronLocalRingContained.center_from_spec_morphism L R A 𝒩 O O.subtype l.l l.fac_left
  exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩

end ArithmeticCore.AbelianHeights2.Neron2
