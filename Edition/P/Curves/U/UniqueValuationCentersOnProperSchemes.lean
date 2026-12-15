/- Reading edition
Uses properness to prove that every valuation ring of the function field containing the
base constants dominates the local ring of a unique point.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace exists_unique_center_of_proper

open CategoryTheory AlgebraicGeometry

lemma spec_constants_eq_generic_comp {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) :
    Spec.map (CommRingCat.ofHom (constants2 t)) = X.fromSpecStalk (genericPoint X) ≫ t := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rw [← cancel_mono (Scheme.ΓSpecIso _).hom, Scheme.ΓSpecIso_naturality, constants2,
    CommRingCat.ofHom_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

lemma dominates_of_local_stalk_map {X : Scheme.{0}} [IsIntegral X] (x : X)
    (W : ValuationSubring X.functionField) (φ : X.presheaf.stalk x →+* W) [IsLocalHom φ]
    (hφ : W.subtype.comp φ = algebraMap (X.presheaf.stalk x) X.functionField) :
    InvClosedOnUnits W (localRing2 x : Set X.functionField) := by
  have key : ∀ s, ((φ s : W) : X.functionField) = algebraMap _ _ s := fun s =>
    congrArg (fun g : X.presheaf.stalk x →+* X.functionField => g s) hφ
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    rw [← key]
    exact (φ s).2
  · rintro _ ⟨s, rfl⟩ hWitness
    rw [← key] at hWitness
    have hu : IsUnit (φ s) := (W.valuation_eq_one_iff _).mpr hWitness
    have hs : IsUnit s := IsLocalHom.map_nonunit s hu
    refine ⟨(hs.unit⁻¹ : (X.presheaf.stalk x)ˣ), ?_⟩
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, IsUnit.val_inv_mul, map_one]

lemma exists_local_stalk_map_of_dominates {X : Scheme.{0}} [IsIntegral X] (x : X)
    (W : ValuationSubring X.functionField) (h : InvClosedOnUnits W (localRing2 x : Set X.functionField)) :
    ∃ φ : X.presheaf.stalk x →+* W, IsLocalHom φ ∧
      W.subtype.comp φ = algebraMap (X.presheaf.stalk x) X.functionField := by
  let φ : X.presheaf.stalk x →+* W :=
    (algebraMap (X.presheaf.stalk x) X.functionField).codRestrict W (fun s => h.1 ⟨s, rfl⟩)
  refine ⟨φ, ⟨fun s hs => ?_⟩, rfl⟩
  have hWitness : W.valuation (algebraMap _ X.functionField s) = 1 := (W.valuation_eq_one_iff _).mp hs
  obtain ⟨s', hs'⟩ := h.2 _ ⟨s, rfl⟩ hWitness
  have h0 : algebraMap (X.presheaf.stalk x) X.functionField s ≠ 0 := by
    intro h0; rw [h0, map_zero] at hWitness; exact zero_ne_one hWitness
  refine IsUnit.of_mul_eq_one s' (IsFractionRing.injective (X.presheaf.stalk x) X.functionField ?_)
  rw [map_mul, map_one]
  rw [hs', mul_inv_cancel₀ h0]

lemma generic_triangle_iff_stalk_map {X : Scheme.{0}} [IsIntegral X] (x : X) (W : ValuationSubring X.functionField)
    (φ : X.presheaf.stalk x ⟶ CommRingCat.of W) :
    Spec.map (CommRingCat.ofHom (algebraMap W X.functionField)) ≫ Spec.map φ ≫
        X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) ↔
      W.subtype.comp φ.hom = algebraMap (X.presheaf.stalk x) X.functionField := by
  have e := Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    ((genericPoint_spec X).specializes (Set.mem_univ x))
  rw [← Spec.map_comp_assoc, ← e]
  constructor
  · intro H
    have := Spec.map_injective ((cancel_mono _).1 H)
    exact congrArg CommRingCat.Hom.hom this
  · intro H
    congr 2
    ext s
    exact congrArg (fun g : X.presheaf.stalk x →+* X.functionField => g s) H

end exists_unique_center_of_proper

open CategoryTheory AlgebraicGeometry IsLocalRing


theorem exists_unique_center_of_proper : orthogonalCore := by
  intro R _ X _ t _ W hW
  let c : R →+* W := (constants2 t).codRestrict W hW
  have hc : (algebraMap W X.functionField).comp c = constants2 t := rfl
  let S : ValuativeCommSq t :=
    { R := W, K := X.functionField, i₁ := X.fromSpecStalk (genericPoint X),
      i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hc, exists_unique_center_of_proper.spec_constants_eq_generic_comp]⟩ }
  have hV : ValuativeCriterion t := by
    have h : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) t := by
      rw [← IsProper.eq_valuativeCriterion]; infer_instance
    exact h.1.1.1
  obtain ⟨u⟩ := hV S
  let L : S.commSq.LiftStruct := default
  refine ⟨L.l (closedPoint _), ?_, fun y hy => ?_⟩
  · refine exists_unique_center_of_proper.dominates_of_local_stalk_map _ W (Scheme.stalkClosedPointTo L.l).hom ?_
    refine (exists_unique_center_of_proper.generic_triangle_iff_stalk_map _ W _).mp ?_
    rw [Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
    exact L.fac_left
  · obtain ⟨ψ, hPsi12, hψ⟩ := exists_unique_center_of_proper.exists_local_stalk_map_of_dominates y W hy
    let l' := Spec.map (CommRingCat.ofHom ψ) ≫ X.fromSpecStalk y
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap W X.functionField)) ≫ l' =
        X.fromSpecStalk (genericPoint X) := (exists_unique_center_of_proper.generic_triangle_iff_stalk_map y W (CommRingCat.ofHom ψ)).mpr hψ
    have h2 : l' ≫ t = Spec.map (CommRingCat.ofHom c) := by
      obtain ⟨a, ha⟩ : ∃ a, Spec.map a = l' ≫ t := ⟨_, Spec.map_preimage _⟩
      have e : Spec.map (CommRingCat.ofHom (algebraMap W X.functionField)) ≫ Spec.map a =
          Spec.map (CommRingCat.ofHom (algebraMap W X.functionField)) ≫
            Spec.map (CommRingCat.ofHom c) := by
        rw [ha, ← Category.assoc, h1]; exact S.commSq.w
      rw [← Spec.map_comp, ← Spec.map_comp] at e
      have e' := Spec.map_injective e
      rw [← ha]
      congr 1
      ext r
      exact congrArg (fun g => g.hom r) e'
    let L' : S.commSq.LiftStruct := ⟨l', h1, h2⟩
    have hPairNondeg : L' = L := Subsingleton.elim _ _
    have : IsLocalHom (CommRingCat.ofHom ψ).hom := hPsi12
    have hy' : l' (closedPoint _) = y := by
      change X.fromSpecStalk y (Spec.map (CommRingCat.ofHom ψ) (closedPoint _)) = y
      rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
    rw [← hy']
    exact congrArg (fun M : S.commSq.LiftStruct => M.l (closedPoint _)) hPairNondeg

end ArithmeticCore.SmoothCurveData
