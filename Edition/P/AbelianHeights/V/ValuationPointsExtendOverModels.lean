/- Reading edition
Uses the valuative existence criterion to show that a valuation ring of the function field
containing the constants yields a morphism from its spectrum extending the generic point.
-/

module
public import P.AbelianHeights.N.NeronCenterOfSmoothPlaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.neronLocalRingContained
open CategoryTheory AlgebraicGeometry

private lemma fromSpecStalk_generic_comp_hom {L : Type} [Field L] (A : AbelianVariety2 L) :
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap L A.functionField2)) := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of L)).inv,
    ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap L A.functionField2)),
    Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rfl

public theorem valuation_point_extends : ValuationPointExtends := by
  intro L _ A O hO
  have hV : ValuativeCriterion.Existence A.toOver.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) A.toOver.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  let c : L →+* O := (algebraMap L A.functionField2).codRestrict O hO
  let S : ValuativeCommSq A.toOver.hom :=
    { R := O, K := A.functionField2, i₁ := A.toOver.left.fromSpecStalk (genericPoint _),
      i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by rw [fromSpecStalk_generic_comp_hom, ← Spec.map_comp]; rfl⟩ }
  obtain ⟨l⟩ := (hV S).exists_lift
  exact ⟨l.l, l.fac_left⟩

end ArithmeticCore.AbelianHeights2.Neron2.neronLocalRingContained
