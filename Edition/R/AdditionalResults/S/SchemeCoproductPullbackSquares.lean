/- Reading edition
Proves that binary coproducts combine scheme pullback squares over a common morphism and
that summands with empty pullback can be omitted.
-/

import Mathlib
import R.AdditionalResults.F.FiniteSchemeCoproductPullbacks

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace SchemeGeometry

private def schemePair (X₁ X₂ : Scheme.{u}) : ULift.{u} Bool → Scheme.{u} :=
  fun i => cond i.down X₁ X₂

private def schemePairMap {X₁ X₂ Y₁ Y₂ : Scheme.{u}} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    ∀ i, schemePair X₁ X₂ i ⟶ schemePair Y₁ Y₂ i
  | ⟨true⟩ => f₁
  | ⟨false⟩ => f₂

private def schemePairCocone {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    ∀ i, schemePair X₁ X₂ i ⟶ Y
  | ⟨true⟩ => f₁
  | ⟨false⟩ => f₂

private noncomputable def pairInl (X₁ X₂ : Scheme.{u}) : X₁ ⟶ ∐ schemePair X₁ X₂ :=
  Limits.Sigma.ι (schemePair X₁ X₂) ⟨true⟩

private noncomputable def pairInr (X₁ X₂ : Scheme.{u}) : X₂ ⟶ ∐ schemePair X₁ X₂ :=
  Limits.Sigma.ι (schemePair X₁ X₂) ⟨false⟩

private theorem pair_inl_desc {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    pairInl X₁ X₂ ≫ Limits.Sigma.desc (schemePairCocone f₁ f₂) = f₁ :=
  Limits.Sigma.ι_desc (schemePairCocone f₁ f₂) ⟨true⟩

private theorem pair_inr_desc {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    pairInr X₁ X₂ ≫ Limits.Sigma.desc (schemePairCocone f₁ f₂) = f₂ :=
  Limits.Sigma.ι_desc (schemePairCocone f₁ f₂) ⟨false⟩

private theorem pair_inl_map {X₁ X₂ P₁ P₂ : Scheme.{u}} (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) :
    pairInl P₁ P₂ ≫ Limits.Sigma.map (schemePairMap a₁ a₂) = a₁ ≫ pairInl X₁ X₂ :=
  Limits.Sigma.ι_map (schemePairMap a₁ a₂) ⟨true⟩

private theorem pair_inr_map {X₁ X₂ P₁ P₂ : Scheme.{u}} (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) :
    pairInr P₁ P₂ ≫ Limits.Sigma.map (schemePairMap a₁ a₂) = a₂ ≫ pairInr X₁ X₂ :=
  Limits.Sigma.ι_map (schemePairMap a₁ a₂) ⟨false⟩

private theorem scheme_pair_hom_ext {X₁ X₂ Z : Scheme.{u}} (f g : (∐ schemePair X₁ X₂) ⟶ Z)
    (ht : pairInl X₁ X₂ ≫ f = pairInl X₁ X₂ ≫ g)
    (hf : pairInr X₁ X₂ ≫ f = pairInr X₁ X₂ ≫ g) : f = g := by
  apply Limits.Sigma.hom_ext
  rintro ⟨(_ | _)⟩
  · exact hf
  · exact ht

private noncomputable def coprodIsoSchemePair (X₁ X₂ : Scheme.{u}) : (X₁ ⨿ X₂) ≅ ∐ schemePair X₁ X₂ where
  hom := coprod.desc (pairInl X₁ X₂) (pairInr X₁ X₂)
  inv := Limits.Sigma.desc (schemePairCocone (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) (coprod.inr : X₂ ⟶ X₁ ⨿ X₂))
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, pair_inl_desc, Category.comp_id]
    · rw [coprod.inr_desc_assoc, pair_inr_desc, Category.comp_id]
  inv_hom_id := by
    apply scheme_pair_hom_ext
    · rw [← Category.assoc, pair_inl_desc, coprod.inl_desc, Category.comp_id]
    · rw [← Category.assoc, pair_inr_desc, coprod.inr_desc, Category.comp_id]

private theorem coprod_iso_scheme_pair_hom (X₁ X₂ : Scheme.{u}) :
    (coprodIsoSchemePair X₁ X₂).hom = coprod.desc (pairInl X₁ X₂) (pairInr X₁ X₂) := rfl

private noncomputable def isoCoprodInitialRight (P : Scheme.{u}) : P ≅ P ⨿ (⊥_ Scheme.{u}) where
  hom := coprod.inl
  inv := coprod.desc (𝟙 P) (initial.to P)
  hom_inv_id := coprod.inl_desc (𝟙 P) (initial.to P)
  inv_hom_id := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, Category.id_comp, Category.comp_id]
    · exact initial.hom_ext _ _

private theorem iso_coprod_initial_right_hom (P : Scheme.{u}) :
    (isoCoprodInitialRight P).hom = (coprod.inl : P ⟶ P ⨿ (⊥_ Scheme.{u})) := rfl

private noncomputable def isoCoprodInitialLeft (P : Scheme.{u}) : P ≅ (⊥_ Scheme.{u}) ⨿ P where
  hom := coprod.inr
  inv := coprod.desc (initial.to P) (𝟙 P)
  hom_inv_id := coprod.inr_desc (initial.to P) (𝟙 P)
  inv_hom_id := by
    apply coprod.hom_ext
    · exact initial.hom_ext _ _
    · rw [← Category.assoc, coprod.inr_desc, Category.id_comp, Category.comp_id]

private theorem iso_coprod_initial_left_hom (P : Scheme.{u}) :
    (isoCoprodInitialLeft P).hom = (coprod.inr : P ⟶ (⊥_ Scheme.{u}) ⨿ P) := rfl

private noncomputable def isInitialOfEmptyScheme {X : Scheme.{u}} (h : IsEmpty X) : IsInitial X := by
  haveI := h
  exact isInitialOfIsEmpty

private theorem is_pullback_of_left_isos {P X Y Z P' X' : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {fstMap : P' ⟶ X'} {sndMap2 : P' ⟶ Y} {f' : X' ⟶ Z}
    (h : IsPullback fst snd f g) (isoP : P' ≅ P) (isoX : X' ≅ X)
    (h1 : fstMap ≫ isoX.hom = isoP.hom ≫ fst) (h2 : isoX.hom ≫ f = f')
    (h3 : isoP.hom ≫ snd = sndMap2) : IsPullback fstMap sndMap2 f' g := by
  have hCommSq : CommSq isoX.inv f f' (𝟙 Z) := by
    refine ⟨?_⟩
    rw [← h2, Iso.inv_hom_id_assoc, Category.comp_id]
  have hX : IsPullback isoX.inv f f' (𝟙 Z) := IsPullback.of_horiz_isIso hCommSq
  have hPaste := h.paste_horiz hX
  have hCommSqSnd : CommSq isoP.hom (isoP.hom ≫ snd) snd (𝟙 Y) := by
    refine ⟨?_⟩
    rw [Category.comp_id]
  have hP : IsPullback isoP.hom (isoP.hom ≫ snd) snd (𝟙 Y) := IsPullback.of_horiz_isIso hCommSqSnd
  have hPasteFst := hP.paste_horiz hPaste
  have hfst : fstMap = isoP.hom ≫ fst ≫ isoX.inv := by
    rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hfst, ← h3]
  simpa using hPasteFst

theorem is_pullback_coprod_map {X₁ X₂ P₁ P₂ Y Y' : Scheme.{u}}
    (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) (b₁ : P₁ ⟶ Y') (b₂ : P₂ ⟶ Y')
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (u : Y' ⟶ Y)
    (h₁ : IsPullback a₁ b₁ f₁ u) (h₂ : IsPullback a₂ b₂ f₂ u) :
    IsPullback (coprod.map a₁ a₂) (coprod.desc b₁ b₂) (coprod.desc f₁ f₂) u := by
  have hsq : ∀ i : ULift.{u} Bool,
      IsPullback (schemePairMap a₁ a₂ i) (schemePairCocone b₁ b₂ i) (schemePairCocone f₁ f₂ i) u := by
    rintro ⟨(_ | _)⟩
    · exact h₂
    · exact h₁
  have key := is_pullback_sigma_map_desc u (schemePair X₁ X₂) (schemePair P₁ P₂)
      (schemePairMap a₁ a₂) (schemePairCocone b₁ b₂) (schemePairCocone f₁ f₂) hsq
  have hMapComm : coprod.map a₁ a₂ ≫ (coprodIsoSchemePair X₁ X₂).hom
      = (coprodIsoSchemePair P₁ P₂).hom ≫ Limits.Sigma.map (schemePairMap a₁ a₂) := by
    simp only [coprod_iso_scheme_pair_hom]
    apply coprod.hom_ext
    · rw [coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc_assoc, pair_inl_map]
    · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc, pair_inr_map]
  have E2 : (coprodIsoSchemePair X₁ X₂).hom ≫ Limits.Sigma.desc (schemePairCocone f₁ f₂)
      = coprod.desc f₁ f₂ := by
    simp only [coprod_iso_scheme_pair_hom]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, pair_inl_desc, coprod.inl_desc]
    · rw [coprod.inr_desc_assoc, pair_inr_desc, coprod.inr_desc]
  have hDescEq : (coprodIsoSchemePair P₁ P₂).hom ≫ Limits.Sigma.desc (schemePairCocone b₁ b₂)
      = coprod.desc b₁ b₂ := by
    simp only [coprod_iso_scheme_pair_hom]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, pair_inl_desc, coprod.inl_desc]
    · rw [coprod.inr_desc_assoc, pair_inr_desc, coprod.inr_desc]
  exact is_pullback_of_left_isos key (coprodIsoSchemePair P₁ P₂) (coprodIsoSchemePair X₁ X₂) hMapComm E2 hDescEq

theorem is_pullback_coprod_map_flip {X₁ X₂ P₁ P₂ Y Y' : Scheme.{u}}
    (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) (b₁ : P₁ ⟶ Y') (b₂ : P₂ ⟶ Y')
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (u : Y' ⟶ Y)
    (h₁ : IsPullback a₁ b₁ f₁ u) (h₂ : IsPullback a₂ b₂ f₂ u) :
    IsPullback (coprod.desc b₁ b₂) (coprod.map a₁ a₂) u (coprod.desc f₁ f₂) :=
  (is_pullback_coprod_map a₁ a₂ b₁ b₂ f₁ f₂ u h₁ h₂).flip

theorem is_pullback_initial_of_empty_cones {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (u : Y' ⟶ Y)
    (h : ∀ (P : Scheme.{u}) (a : P ⟶ X) (b : P ⟶ Y'), a ≫ f = b ≫ u → IsEmpty P) :
    IsPullback (initial.to X) (initial.to Y') f u := by
  have hw : CommSq (initial.to X) (initial.to Y') f u := ⟨initial.hom_ext _ _⟩
  refine IsPullback.of_isLimit' hw (PullbackCone.isLimitAux' _ (fun s => ?_))
  have hInitial : IsInitial s.pt := isInitialOfEmptyScheme (h s.pt s.fst s.snd s.condition)
  refine ⟨hInitial.to _, hInitial.hom_ext _ _, hInitial.hom_ext _ _, ?_⟩
  intro m _ _
  exact hInitial.hom_ext _ _

theorem is_pullback_inl_of_empty_right {P X Y Y' F : Scheme.{u}}
    (a : P ⟶ X) (b : P ⟶ Y') (q : X ⟶ Y) (u : Y' ⟶ Y) (r : F ⟶ Y)
    (hsq : IsPullback a b q u)
    (hF : ∀ (Q : Scheme.{u}) (c : Q ⟶ F) (d : Q ⟶ Y'), c ≫ r = d ≫ u → IsEmpty Q) :
    IsPullback (a ≫ coprod.inl) b (coprod.desc q r) u := by
  have hInitialPullback : IsPullback (initial.to F) (initial.to Y') r u :=
    is_pullback_initial_of_empty_cones r u hF
  have key := is_pullback_coprod_map a (initial.to F) b (initial.to Y') q r u hsq hInitialPullback
  have hMapComm : (a ≫ coprod.inl) ≫ (Iso.refl (X ⨿ F)).hom
      = (isoCoprodInitialRight P).hom ≫ coprod.map a (initial.to F) := by
    rw [Iso.refl_hom, Category.comp_id, iso_coprod_initial_right_hom, coprod.inl_map]
  have E2 : (Iso.refl (X ⨿ F)).hom ≫ coprod.desc q r = coprod.desc q r := by
    rw [Iso.refl_hom, Category.id_comp]
  have hDescEq : (isoCoprodInitialRight P).hom ≫ coprod.desc b (initial.to Y') = b := by
    rw [iso_coprod_initial_right_hom, coprod.inl_desc]
  exact is_pullback_of_left_isos key (isoCoprodInitialRight P) (Iso.refl (X ⨿ F)) hMapComm E2 hDescEq

theorem is_pullback_inr_of_empty_left {P X Y Y' F : Scheme.{u}}
    (a : P ⟶ X) (b : P ⟶ Y') (q : X ⟶ Y) (u : Y' ⟶ Y) (r : F ⟶ Y)
    (hsq : IsPullback a b q u)
    (hF : ∀ (Q : Scheme.{u}) (c : Q ⟶ F) (d : Q ⟶ Y'), c ≫ r = d ≫ u → IsEmpty Q) :
    IsPullback (a ≫ coprod.inr) b (coprod.desc r q) u := by
  have hInitialPullback : IsPullback (initial.to F) (initial.to Y') r u :=
    is_pullback_initial_of_empty_cones r u hF
  have key := is_pullback_coprod_map (initial.to F) a (initial.to Y') b r q u hInitialPullback hsq
  have hMapComm : (a ≫ coprod.inr) ≫ (Iso.refl (F ⨿ X)).hom
      = (isoCoprodInitialLeft P).hom ≫ coprod.map (initial.to F) a := by
    rw [Iso.refl_hom, Category.comp_id, iso_coprod_initial_left_hom, coprod.inr_map]
  have E2 : (Iso.refl (F ⨿ X)).hom ≫ coprod.desc r q = coprod.desc r q := by
    rw [Iso.refl_hom, Category.id_comp]
  have hDescEq : (isoCoprodInitialLeft P).hom ≫ coprod.desc (initial.to Y') b = b := by
    rw [iso_coprod_initial_left_hom, coprod.inr_desc]
  exact is_pullback_of_left_isos key (isoCoprodInitialLeft P) (Iso.refl (F ⨿ X)) hMapComm E2 hDescEq

end SchemeGeometry
