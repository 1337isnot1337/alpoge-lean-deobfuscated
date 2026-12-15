/- Reading edition
Uses that a blowup is a homeomorphism off its center to show each irreducible component of
a boundary strict transform has a generic point off the exceptional locus mapping to a
component not inside the center.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupIsomorphismOffCenter
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.StrictTransformAsSaturation
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem exists_open_inside_max_irreducible {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] (A : Set α) (hA : IsClosed A) (C : Set α)
    (hC : IsIrreducible C) (hCA : C ⊆ A)
    (hmax : ∀ C' : Set α, IsIrreducible C' → C ⊆ C' → C' ⊆ A → C' = C) :
    ∃ O : Set α, IsOpen O ∧ (O ∩ A).Nonempty ∧ O ∩ A ⊆ C := by
  classical
  obtain ⟨S, hirr, hsup⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finset_irreducible
      (⟨A, hA⟩ : TopologicalSpace.Closeds α)
  have hcoe : ∀ S' : Finset (TopologicalSpace.Closeds α),
      ((S'.sup id : TopologicalSpace.Closeds α) : Set α) = ⋃ k ∈ S', (k : Set α) := by
    intro S'
    refine Finset.induction_on S' ?_ ?_
    · simp
    · intro a S'' _ ih
      simp [Finset.sup_insert, ih]
  have hA' : A = ⋃ k ∈ S, (k : Set α) :=
    (congrArg (fun s : TopologicalSpace.Closeds α => (s : Set α)) hsup).trans (hcoe S)
  obtain ⟨T, hTSpec⟩ : ∃ T : Finset (TopologicalSpace.Closeds α),
      T = S.filter (fun k : TopologicalSpace.Closeds α => ¬ ((k : Set α) ⊆ C)) := ⟨_, rfl⟩
  have hTMemIff : ∀ k : TopologicalSpace.Closeds α,
      k ∈ T ↔ k ∈ S ∧ ¬ ((k : Set α) ⊆ C) := by
    intro k
    rw [hTSpec]
    exact Finset.mem_filter
  have hUnionClosed : IsClosed (⋃ k ∈ T, (k : Set α)) :=
    Set.Finite.isClosed_biUnion (Finset.finite_toSet _) (fun k _ => k.2)
  refine ⟨(⋃ k ∈ T, (k : Set α))ᶜ, hUnionClosed.isOpen_compl, ?_, ?_⟩
  · by_contra hemp
    have hASubUnion : A ⊆ ⋃ k ∈ T, (k : Set α) := by
      intro z hz
      by_contra hz'
      exact hemp ⟨z, hz', hz⟩
    obtain ⟨s, hsMem, hCs⟩ :=
      isIrreducible_iff_sUnion_isClosed.mp hC
        (T.image fun k : TopologicalSpace.Closeds α => (k : Set α))
        (by
          intro z hz
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
          exact k.2)
        (by
          refine hCA.trans (hASubUnion.trans ?_)
          intro z hz
          obtain ⟨k, hk, hzMem18⟩ := Set.mem_iUnion₂.mp hz
          exact Set.mem_sUnion.mpr
            ⟨(k : Set α), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk), hzMem18⟩)
    obtain ⟨k, hkMemT, rfl⟩ := Finset.mem_image.mp hsMem
    have hkMem11 : k ∈ S := ((hTMemIff k).mp hkMemT).1
    have hkSubA : (k : Set α) ⊆ A := by
      rw [hA']
      exact fun z hz => Set.mem_iUnion₂.mpr ⟨k, hkMem11, hz⟩
    exact ((hTMemIff k).mp hkMemT).2 (le_of_eq (hmax (k : Set α) (hirr ⟨k, hkMem11⟩) hCs hkSubA))
  · rintro z ⟨hzLeft, hzRight⟩
    rw [hA'] at hzRight
    obtain ⟨k, hkMem11, hzMem18⟩ := Set.mem_iUnion₂.mp hzRight
    by_cases hk : (k : Set α) ⊆ C
    · exact hk hzMem18
    · exact absurd (Set.mem_iUnion₂.mpr ⟨k, (hTMemIff k).mpr ⟨hkMem11, hk⟩, hzMem18⟩) hzLeft

theorem exists_generization_lift_of_homeomorph {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (p : α → Prop) (q : β → Prop) (f : α → β) (e : {x : α // p x} ≃ₜ {y : β // q y})
    (he : ∀ x : {x : α // p x}, ((e x : β)) = f (x : α))
    (ξ : β) (hξ : q ξ) (y : α) (hy : p y) (hs : f y ∈ closure ({ξ} : Set β)) :
    ∃ x : α, p x ∧ f x = ξ ∧ y ∈ closure ({x} : Set α) := by
  refine ⟨((e.symm ⟨ξ, hξ⟩ : {x : α // p x}) : α), (e.symm ⟨ξ, hξ⟩).2, ?_, ?_⟩
  · have h1 := he (e.symm ⟨ξ, hξ⟩)
    rw [← h1]
    simp
  · have h2 : ((e ⟨y, hy⟩ : {z : β // q z}) : β) ∈ closure ({ξ} : Set β) := by
      rw [he ⟨y, hy⟩]
      exact hs
    have h3 : (e ⟨y, hy⟩) ∈ closure ({(⟨ξ, hξ⟩ : {z : β // q z})} : Set {z : β // q z}) := by
      rw [closure_subtype, Set.image_singleton]
      exact h2
    have h4 := Set.mem_image_of_mem (⇑e.symm) h3
    rw [e.symm.image_closure, Set.image_singleton, Homeomorph.symm_apply_apply] at h4
    have h5 := closure_subtype.mp h4
    rwa [Set.image_singleton] at h5

theorem exists_generization_lift_off_center {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (h : isBlowup π Z) (ξ : ↥X) (hξ : ξ ∉ Z.support)
    (y : ↥X') (hy : π y ∉ Z.support) (hs : π y ∈ closure ({ξ} : Set ↥X)) :
    ∃ x : ↥X', π x = ξ ∧ y ∈ closure ({x} : Set ↥X') := by
  have h1 := h.restrict2 Z.support.compl
  rw [comap_support_compl_eq_top Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.isIso_of_top
  obtain ⟨e, he⟩ : ∃ e : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)} ≃ₜ
      {b : ↥X // b ∈ Z.support.compl},
      ∀ a : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)},
        ((e a : ↥X)) = (⇑π.base) (a : ↥X') :=
    ⟨Scheme.homeoOfIso (asIso (π ∣_ Z.support.compl)),
      fun a => morphismRestrict_base_coe π Z.support.compl a⟩
  have hXiCompl : ξ ∈ Z.support.compl := hξ
  have hy' : y ∈ (π ⁻¹ᵁ Z.support.compl) := hy
  obtain ⟨x, -, hx1, hx2⟩ :=
    exists_generization_lift_of_homeomorph (fun a : ↥X' => a ∈ (π ⁻¹ᵁ Z.support.compl))
      (fun b : ↥X => b ∈ Z.support.compl) (fun a => (⇑π.base) a) e he ξ hXiCompl y hy' hs
  exact ⟨x, hx1, hx2⟩

theorem injective_off_center {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (h : isBlowup π Z) (x y : ↥X')
    (hx : π x ∉ Z.support) (hy : π y ∉ Z.support) (hxy : π x = π y) : x = y := by
  have h1 := h.restrict2 Z.support.compl
  rw [comap_support_compl_eq_top Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.isIso_of_top
  obtain ⟨e, he⟩ : ∃ e : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)} ≃ₜ
      {b : ↥X // b ∈ Z.support.compl},
      ∀ a : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)},
        ((e a : ↥X)) = (⇑π.base) (a : ↥X') :=
    ⟨Scheme.homeoOfIso (asIso (π ∣_ Z.support.compl)),
      fun a => morphismRestrict_base_coe π Z.support.compl a⟩
  have hx' : x ∈ (π ⁻¹ᵁ Z.support.compl) := hx
  have hy' : y ∈ (π ⁻¹ᵁ Z.support.compl) := hy
  have key : e ⟨x, hx'⟩ = e ⟨y, hy'⟩ := by
    apply Subtype.ext
    rw [he ⟨x, hx'⟩, he ⟨y, hy'⟩]
    exact hxy
  exact congrArg Subtype.val (e.injective key)

theorem not_mem_exceptional_of_off_center {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (y : ↥X') (hy : π y ∉ Z.support) :
    y ∉ (exceptionalIdeal π Z).support := by
  have h1 : (((Z.comap π).support : TopologicalSpace.Closeds ↥X') : Set ↥X')
      = ⇑π.base ⁻¹' ((Z.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  intro hmem
  have hyStrictSupp : y ∈ (((Z.comap π).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := hmem
  rw [h1] at hyStrictSupp
  exact hy hyStrictSupp

theorem strict_transform_component_generic_point :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.comp Z.subschemeι T.structureMap2) →
        CenterHasNormalCrossings T.structureMap2 Z T.boundary →
        ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), isBlowup π Z →
          ∀ D ∈ T.boundary,
            ∀ C' : Set ↥X',
              IsIrreducibleComponentOf C' (↑(strictTransformIdeal π Z D).support : Set ↥X') →
              ∃ (η' : ↥X') (C : Set ↥T.scheme),
                C' = closure ({η'} : Set ↥X') ∧
                η' ∉ (exceptionalIdeal π Z).support ∧
                IsIrreducibleComponentOf C (↑D.support : Set ↥T.scheme) ∧
                ¬ C ⊆ (↑Z.support : Set ↥T.scheme) ∧
                C = closure ({π η'} : Set ↥T.scheme) := by
  intro T hT Z hZSmooth2 hZBoundary X' π hπ D hBoundary2 C' hC'
  have hSchemeNoetherian2 : AlgebraicGeometry.IsNoetherian T.scheme := hT.is_noetherian
  have hSourceNoetherian : AlgebraicGeometry.IsNoetherian X' := noetherian_of_blowup hπ
  have hSourceLocallyNoetherian : AlgebraicGeometry.IsLocallyNoetherian X' := inferInstance
  have hSourceNoetherianSpace : TopologicalSpace.NoetherianSpace ↥X' := inferInstance
  obtain ⟨hCLeft, hComponentSupport, hComponentMaximal⟩ := hC'
  have hcont : Continuous (⇑π.base) := π.continuous
  have hStrictClosed : IsClosed (↑(strictTransformIdeal π Z D).support : Set ↥X') :=
    (strictTransformIdeal π Z D).support.2
  have hStrictSuppEq : (↑(strictTransformIdeal π Z D).support : Set ↥X')
      = closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) :=
    strict_support_eq_closure_preimage π Z D
  have hComponentClosed2 : IsClosed C' := by
    have h1 : closure C' = C' :=
      hComponentMaximal (closure C') hCLeft.closure subset_closure
        (hStrictClosed.closure_subset_iff.mpr hComponentSupport)
    rw [← h1]
    exact isClosed_closure
  obtain ⟨η', hgen⟩ := QuasiSober.sober hCLeft hComponentClosed2
  have hGenericClosure : closure ({η'} : Set ↥X') = C' := hgen
  obtain ⟨O, hOOpen, hOMeet, hOProp⟩ :=
    exists_open_inside_max_irreducible (↑(strictTransformIdeal π Z D).support : Set ↥X')
      hStrictClosed C' hCLeft hComponentSupport hComponentMaximal
  obtain ⟨w, hwMem, hwSpec⟩ := hOMeet
  have hwClosure : w ∈ closure (⇑π.base ⁻¹'
      ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
    rw [← hStrictSuppEq]; exact hwSpec
  obtain ⟨a, haMemO, haMemDiff⟩ := mem_closure_iff.mp hwClosure O hOOpen hwMem
  have hImgMemDiff : (⇑π.base) a
      ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := haMemDiff
  have haS : a ∈ (↑(strictTransformIdeal π Z D).support : Set ↥X') := by
    rw [hStrictSuppEq]
    exact subset_closure haMemDiff
  have haMemComponent : a ∈ C' := hOProp ⟨haMemO, haS⟩
  have hVopen : IsOpen ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') :=
    (π ⁻¹ᵁ Z.support.compl).isOpen
  have haCompl : a ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := hImgMemDiff.2
  have hGenericMemPreimage : η' ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := by
    have h1 : a ∈ closure ({η'} : Set ↥X') := by rw [hGenericClosure]; exact haMemComponent
    obtain ⟨z, hzV, hz⟩ := mem_closure_iff.mp h1 _ hVopen haCompl
    have hz' : z = η' := hz
    rwa [hz'] at hzV
  have hGenericImageAvoidsZ : (⇑π.base) η' ∉ (↑Z.support : Set ↥T.scheme) := hGenericMemPreimage
  have hGenericMemTransform : η' ∈ (↑(strictTransformIdeal π Z D).support : Set ↥X') := by
    refine hComponentSupport ?_
    rw [← hGenericClosure]
    exact subset_closure rfl
  have hGenericImageMemD : (⇑π.base) η' ∈ (↑D.support : Set ↥T.scheme) := by
    have h2 : η' ∈ closure (⇑π.base ⁻¹'
        ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
      rw [← hStrictSuppEq]; exact hGenericMemTransform
    have h3 : closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)))
        ⊆ ⇑π.base ⁻¹' (↑D.support : Set ↥T.scheme) :=
      closure_minimal (Set.preimage_mono Set.sdiff_subset)
        (IsClosed.preimage hcont D.support.2)
    exact h3 h2
  have hClosureIrred : IsIrreducible (closure ({((⇑π.base) η')} : Set ↥T.scheme)) :=
    isIrreducible_singleton.closure
  have hClosureSubD : closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr hGenericImageMemD) D.support.2
  have hMaximalComp : ∀ C₂ : Set ↥T.scheme, IsIrreducible C₂ →
      closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ C₂ →
      C₂ ⊆ (↑D.support : Set ↥T.scheme) →
      C₂ = closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
    intro C₂ hIrreducible8 hC2Sub hC2Prop
    obtain ⟨ξ, hGeneric⟩ := QuasiSober.sober hIrreducible8.closure isClosed_closure
    have hClosureEq : closure ({ξ} : Set ↥T.scheme) = closure C₂ := hGeneric
    have hXiMemD : ξ ∈ (↑D.support : Set ↥T.scheme) := by
      have h4 : ξ ∈ closure C₂ := by rw [← hClosureEq]; exact subset_closure rfl
      exact (closure_minimal hC2Prop D.support.2) h4
    have hspec : (⇑π.base) η' ∈ closure ({ξ} : Set ↥T.scheme) := by
      rw [hClosureEq]
      exact subset_closure (hC2Sub (subset_closure rfl))
    have hXiNotMemZ : ξ ∉ (↑Z.support : Set ↥T.scheme) := by
      intro hmem
      exact hGenericImageAvoidsZ ((closure_minimal (Set.singleton_subset_iff.mpr hmem) Z.support.2) hspec)
    obtain ⟨x, hx1, hx2⟩ :=
      exists_generization_lift_off_center π Z hπ ξ hXiNotMemZ η' hGenericImageAvoidsZ hspec
    have hImgEqXi : (⇑π.base) x = ξ := hx1
    have hImgMemDiff2 : (⇑π.base) x
        ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := by
      rw [hImgEqXi]
      exact ⟨hXiMemD, hXiNotMemZ⟩
    have hxS : x ∈ (↑(strictTransformIdeal π Z D).support : Set ↥X') := by
      rw [hStrictSuppEq]
      exact subset_closure hImgMemDiff2
    have hClosureSubStrict : closure ({x} : Set ↥X') ⊆ (↑(strictTransformIdeal π Z D).support : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr hxS) hStrictClosed
    have hCSubClosure : C' ⊆ closure ({x} : Set ↥X') := by
      rw [← hGenericClosure]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx2) isClosed_closure
    have heq : closure ({x} : Set ↥X') = C' :=
      hComponentMaximal (closure ({x} : Set ↥X')) isIrreducible_singleton.closure hCSubClosure hClosureSubStrict
    have hxMemClosure : x ∈ closure ({η'} : Set ↥X') := by
      rw [hGenericClosure, ← heq]
      exact subset_closure rfl
    have hImgMemClosure : (⇑π.base) x ∈ closure (⇑π.base '' ({η'} : Set ↥X')) :=
      image_closure_subset_closure_image hcont ⟨x, hxMemClosure, rfl⟩
    rw [Set.image_singleton] at hImgMemClosure
    have hXiMemClosure : ξ ∈ closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
      rw [← hImgEqXi]; exact hImgMemClosure
    refine Set.Subset.antisymm ?_ hC2Sub
    refine subset_trans subset_closure ?_
    rw [← hClosureEq]
    exact closure_minimal (Set.singleton_subset_iff.mpr hXiMemClosure) isClosed_closure
  have hcomp : IsIrreducibleComponentOf (closure ({((⇑π.base) η')} : Set ↥T.scheme))
      (↑D.support : Set ↥T.scheme) := ⟨hClosureIrred, hClosureSubD, hMaximalComp⟩
  refine ⟨η', closure ({((⇑π.base) η')} : Set ↥T.scheme), hGenericClosure.symm,
    not_mem_exceptional_of_off_center π Z η' hGenericImageAvoidsZ, hcomp, ?_, rfl⟩
  intro hsub
  exact hGenericImageAvoidsZ (hsub (subset_closure rfl))

end SchemeGeometry

end
