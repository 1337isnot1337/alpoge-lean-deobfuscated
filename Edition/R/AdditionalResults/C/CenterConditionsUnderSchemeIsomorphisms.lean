/- Reading edition
Constructs induced isomorphisms of closed subschemes and transports local ideal
equalities, divisor properties, and both ordinary and auxiliary center conditions along
scheme isomorphisms.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CenterConditionTransportByIsomorphisms
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

namespace CenterIsoTransport

abbrev isoPreimageOpen {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) : X.Opens :=
  (Opens.map e.hom.base).obj U

private theorem ker_subscheme_le_ker_comap_comp {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    Scheme.Hom.ker I.subschemeι
      ≤ Scheme.Hom.ker ((I.comap f.hom).subschemeι ≫ f.hom) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.ker_subschemeι]
  exact Scheme.IdealSheafData.le_map_comap I f.hom

private theorem ker_comap_subscheme_le_ker_comp_inv {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    Scheme.Hom.ker (I.comap f.hom).subschemeι
      ≤ Scheme.Hom.ker (I.subschemeι ≫ f.inv) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.ker_subschemeι]
  have h : (I.comap f.hom).comap f.inv = I := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have h2 := Scheme.IdealSheafData.le_map_comap (I.comap f.hom) f.inv
  rw [h] at h2
  exact h2

private theorem exists_comap_subscheme_iso {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    ∃ g : (I.comap f.hom).subscheme ≅ I.subscheme,
      g.hom ≫ I.subschemeι = (I.comap f.hom).subschemeι ≫ f.hom := by
  have hc := IsClosedImmersion.lift_fac I.subschemeι
    ((I.comap f.hom).subschemeι ≫ f.hom) (ker_subscheme_le_ker_comap_comp f I)
  have hd := IsClosedImmersion.lift_fac (I.comap f.hom).subschemeι
    (I.subschemeι ≫ f.inv) (ker_comap_subscheme_le_ker_comp_inv f I)
  set c := IsClosedImmersion.lift I.subschemeι ((I.comap f.hom).subschemeι ≫ f.hom)
    (ker_subscheme_le_ker_comap_comp f I)
  set d := IsClosedImmersion.lift (I.comap f.hom).subschemeι (I.subschemeι ≫ f.inv)
    (ker_comap_subscheme_le_ker_comp_inv f I)
  refine ⟨⟨c, d, ?_, ?_⟩, hc⟩
  · rw [← cancel_mono (I.comap f.hom).subschemeι, Category.assoc, hd, ← Category.assoc, hc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono I.subschemeι, Category.assoc, hc, ← Category.assoc, hd,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

def comapSubschemeIso {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap f.hom).subscheme ≅ I.subscheme :=
  (exists_comap_subscheme_iso f I).choose

@[reassoc]
theorem iso_restrict_comp {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    (comapSubschemeIso f I).hom ≫ I.subschemeι = (I.comap f.hom).subschemeι ≫ f.hom :=
  (exists_comap_subscheme_iso f I).choose_spec

@[reassoc]
theorem preimage_open_inclusion_comp_iso {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (isoPreimageOpen e U).ι ≫ e.hom = (restrictIsoToOpen e U).hom ≫ U.ι := by
  rw [restrict_iso_to_open_hom, Scheme.Hom.resLE_comp_ι]

@[reassoc]
theorem comap_subscheme_open_comp_iso {W W' : Scheme.{u}} (e : W' ≅ W) (U : W.Opens)
    (H : U.toScheme.IdealSheafData) :
    (H.comap (restrictIsoToOpen e U).hom).subschemeι ≫ (isoPreimageOpen e U).ι ≫ e.hom
      = (comapSubschemeIso (restrictIsoToOpen e U) H).hom ≫ H.subschemeι ≫ U.ι := by
  rw [preimage_open_inclusion_comp_iso, ← Category.assoc, ← iso_restrict_comp, Category.assoc]

private theorem support_comap_iso_eq_preimage {X Y : Scheme.{u}} (g : X ≅ Y) (J : Y.IdealSheafData) :
    ((J.comap g.hom).support : Set ↥X) = ⇑g.hom.base ⁻¹' (J.support : Set ↥Y) := by
  have h := orderLocus_comap_iso g J 1
  rw [order_locus_one_eq_support, order_locus_one_eq_support] at h
  exact h

private theorem support_subset_comap_iso {X Y : Scheme.{u}} (g : X ≅ Y)
    {A B : Y.IdealSheafData} (h : (A.support : Set ↥Y) ⊆ (B.support : Set ↥Y)) :
    ((A.comap g.hom).support : Set ↥X) ⊆ ((B.comap g.hom).support : Set ↥X) := by
  rw [support_comap_iso_eq_preimage, support_comap_iso_eq_preimage]
  exact Set.preimage_mono h

private theorem preimage_comp_base2 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Set ↥Z) :
    ⇑(f ≫ g).base ⁻¹' S = ⇑f.base ⁻¹' (⇑g.base ⁻¹' S) := by
  ext x
  simp

private theorem image_mem_irreducible_components {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (h : α ≃ₜ β) {T : Set α} (hT : T ∈ irreducibleComponents α) :
    ⇑h '' T ∈ irreducibleComponents β := by
  have hImageIrred : IsIrreducible (⇑h '' T) := hT.1.image _ h.continuous.continuousOn
  refine ⟨hImageIrred, ?_⟩
  intro S hS hsub
  have h2 : ⇑h.symm '' S = ⇑h ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨h y, hy, by simp⟩
  have hpre : IsIrreducible (⇑h ⁻¹' S) := by
    rw [← h2]
    exact hS.image _ h.symm.continuous.continuousOn
  have hTSubPre : T ⊆ ⇑h ⁻¹' S := fun y hy => hsub ⟨y, hy, rfl⟩
  have h3 : ⇑h ⁻¹' S ⊆ T := hT.2 hpre hTSubPre
  intro y hy
  refine ⟨h.symm y, h3 ?_, by simp⟩
  simpa using hy

private theorem comap_iso_restrict_open {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) :
    (A.comap e.hom).comap (isoPreimageOpen e V).ι = (A.comap V.ι).comap (restrictIsoToOpen e V).hom := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, preimage_open_inclusion_comp_iso]

private theorem comap_iso_restrict_subscheme {X Y : Scheme.{u}} (r : X ≅ Y) (B : Y.IdealSheafData)
    (A : Y.IdealSheafData) :
    (A.comap r.hom).comap (B.comap r.hom).subschemeι
      = (A.comap B.subschemeι).comap (comapSubschemeIso r B).hom := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    iso_restrict_comp]

private theorem open_support_subset_comap_iso {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) (B : V.toScheme.IdealSheafData)
    (h : ((A.comap V.ι).support : Set ↥V.toScheme) ⊆ (B.support : Set ↥V.toScheme)) :
    (((A.comap e.hom).comap (isoPreimageOpen e V).ι).support :
        Set ↥(isoPreimageOpen e V).toScheme)
      ⊆ ((B.comap (restrictIsoToOpen e V).hom).support : Set ↥(isoPreimageOpen e V).toScheme) := by
  rw [comap_iso_restrict_open]
  exact support_subset_comap_iso (restrictIsoToOpen e V) h

private theorem is_open_support_preimage_comap_iso {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) (B : V.toScheme.IdealSheafData)
    (h : IsOpen (⇑B.subschemeι.base ⁻¹' ((A.comap V.ι).support : Set ↥V.toScheme))) :
    IsOpen (⇑(B.comap (restrictIsoToOpen e V).hom).subschemeι.base ⁻¹'
      (((A.comap e.hom).comap (isoPreimageOpen e V).ι).support :
        Set ↥(isoPreimageOpen e V).toScheme)) := by
  rw [comap_iso_restrict_open, support_comap_iso_eq_preimage (restrictIsoToOpen e V) (A.comap V.ι), ← preimage_comp_base2,
    ← iso_restrict_comp, preimage_comp_base2]
  exact h.preimage (comapSubschemeIso (restrictIsoToOpen e V) B).hom.continuous

private theorem subscheme_open_preimage_comap_iso {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (B : V.toScheme.IdealSheafData) (Mem : Set ↥Y) :
    ⇑((B.comap (restrictIsoToOpen e V).hom).subschemeι ≫ (isoPreimageOpen e V).ι).base ⁻¹'
        (⇑e.hom.base ⁻¹' Mem)
      = ⇑(comapSubschemeIso (restrictIsoToOpen e V) B).hom.base ⁻¹'
        (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem) := by
  rw [← preimage_comp_base2, ← preimage_comp_base2, Category.assoc, comap_subscheme_open_comp_iso]

private theorem eq_none_of_map_comap_eq_none {X Y : Scheme.{u}} (g : X ≅ Y)
    {o : Option Y.IdealSheafData} (h : o.map (fun J => J.comap g.hom) = Option.none) :
    o = Option.none := by
  cases o with
  | none => rfl
  | some a => simp at h

private theorem exists_some_of_map_comap_eq_some {X Y : Scheme.{u}} (g : X ≅ Y)
    {o : Option Y.IdealSheafData} {b : X.IdealSheafData}
    (h : o.map (fun J => J.comap g.hom) = Option.some b) :
    ∃ a, o = Option.some a ∧ a.comap g.hom = b := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, by simpa using h⟩

private theorem local_ideal_eq_off_set_comap_iso {W W' : Scheme.{u}} (e : W' ≅ W) (N : W.IdealSheafData)
    (Mem : Set ↥W) (V : W.Opens) (B : V.toScheme.IdealSheafData)
    (localIdeal : B.subscheme.IdealSheafData)
    (h : ∀ x : ↥B.subscheme, (B.subschemeι ≫ V.ι).base x ∉ Mem →
      ∃ O : B.subscheme.Opens, x ∈ O ∧
        localIdeal.comap O.ι = ((N.comap V.ι).comap B.subschemeι).comap O.ι)
    (x : ↥(B.comap (restrictIsoToOpen e V).hom).subscheme)
    (hx : ((B.comap (restrictIsoToOpen e V).hom).subschemeι ≫ (isoPreimageOpen e V).ι).base x
      ∉ ⇑e.hom.base ⁻¹' Mem) :
    ∃ O : (B.comap (restrictIsoToOpen e V).hom).subscheme.Opens, x ∈ O ∧
      (localIdeal.comap (comapSubschemeIso (restrictIsoToOpen e V) B).hom).comap O.ι =
        (((N.comap e.hom).comap (isoPreimageOpen e V).ι).comap
          (B.comap (restrictIsoToOpen e V).hom).subschemeι).comap O.ι := by
  have hx' : (B.subschemeι ≫ V.ι).base
      ((comapSubschemeIso (restrictIsoToOpen e V) B).hom.base x) ∉ Mem := by
    intro hmem
    apply hx
    have hxPreimage : x ∈ ⇑(comapSubschemeIso (restrictIsoToOpen e V) B).hom.base ⁻¹'
        (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem) := hmem
    rw [← subscheme_open_preimage_comap_iso e V B Mem] at hxPreimage
    exact hxPreimage
  obtain ⟨O, hxO, hO⟩ := h ((comapSubschemeIso (restrictIsoToOpen e V) B).hom.base x) hx'
  refine ⟨isoPreimageOpen (comapSubschemeIso (restrictIsoToOpen e V) B) O, hxO, ?_⟩
  rw [comap_iso_restrict_open, comap_iso_restrict_open, comap_iso_restrict_subscheme, comap_iso_restrict_open, hO]

private theorem subscheme_center_condition_comap_iso {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (e : W' ≅ W) (Z : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (V : W.Opens) (B : V.toScheme.IdealSheafData)
    (localIdeal : B.subscheme.IdealSheafData)
    (h : ∀ (T : Scheme.{u}) (f : T ≅ B.subscheme),
      CenterCondition T (f.hom ≫ B.subschemeι ≫ V.ι ≫ p) (localIdeal.comap f.hom) μ
        (⇑f.hom.base ⁻¹' (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem))
        (((Z.comap V.ι).comap B.subschemeι).comap f.hom)) :
    CenterCondition (B.comap (restrictIsoToOpen e V).hom).subscheme
      ((B.comap (restrictIsoToOpen e V).hom).subschemeι ≫ (isoPreimageOpen e V).ι ≫ e.hom ≫ p)
      (localIdeal.comap (comapSubschemeIso (restrictIsoToOpen e V) B).hom) μ
      (⇑((B.comap (restrictIsoToOpen e V).hom).subschemeι ≫ (isoPreimageOpen e V).ι).base ⁻¹'
        (⇑e.hom.base ⁻¹' Mem))
      (((Z.comap e.hom).comap (isoPreimageOpen e V).ι).comap
        (B.comap (restrictIsoToOpen e V).hom).subschemeι) := by
  have ht := h (B.comap (restrictIsoToOpen e V).hom).subscheme (comapSubschemeIso (restrictIsoToOpen e V) B)
  rw [← comap_subscheme_open_comp_iso_assoc, ← subscheme_open_preimage_comap_iso, ← comap_iso_restrict_subscheme,
    ← comap_iso_restrict_open] at ht
  exact ht

theorem smooth_cartier_divisor_comap_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (D : Y.IdealSheafData)
    (h : IsSmoothEffectiveCartierDivisor q D) : IsSmoothEffectiveCartierDivisor (e.hom ≫ q) (D.comap e.hom) := by
  rw [smooth_effective_cartier_divisor_iff] at h ⊢
  exact ⟨h.1.comap_iso e, smooth_subscheme_comap_iso q e D h.2⟩

theorem smooth_cartier_divisor_restrict_iso {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (e : W' ≅ W) (U : W.Opens)
    (H : U.toScheme.IdealSheafData) (h : IsSmoothEffectiveCartierDivisor (U.ι ≫ p) H) :
    IsSmoothEffectiveCartierDivisor ((isoPreimageOpen e U).ι ≫ e.hom ≫ p) (H.comap (restrictIsoToOpen e U).hom) := by
  have h' := smooth_cartier_divisor_comap_iso (U.ι ≫ p) (restrictIsoToOpen e U) H h
  rwa [← Category.assoc, ← preimage_open_inclusion_comp_iso, Category.assoc] at h'

theorem support_no_component_comap_iso {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData)
    (h : SupportContainsNoComponent I) : SupportContainsNoComponent (I.comap f.hom) := by
  rw [support_contains_no_component_iff] at h ⊢
  intro T hT hsub
  refine h (⇑f.hom.base '' T) ?_ ?_
  · exact image_mem_irreducible_components (Scheme.homeoOfIso f) hT
  · rintro y ⟨x, hx, rfl⟩
    have hx' : x ∈ ((I.comap f.hom).support : Set ↥X) := hsub hx
    rw [support_comap_iso_eq_preimage f I] at hx'
    exact hx'

end CenterIsoTransport

theorem auxiliary_divisor_iso_transport : AuxiliaryDivisorIsoTransport.{u} := by
  intro k inst W p N μ Mem Z U hU H hH hIndexBound hBase J hNone hSome hJLocal hStep hWprop W' e
  have hsupp : ∀ z' : ↥W', z' ∈ (Z.comap e.hom).support → e.hom.base z' ∈ Z.support := by
    intro z' hz'
    have h1 : z' ∈ ((Z.comap e.hom).support : Set ↥W') := hz'
    rw [CenterIsoTransport.support_comap_iso_eq_preimage e Z] at h1
    exact h1
  refine AuxiliaryCenterCondition.descend5
    (fun z' hz' => CenterIsoTransport.isoPreimageOpen e (U (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => hU (e.hom.base z') (hsupp z' hz'))
    (fun z' hz' => (H (e.hom.base z') (hsupp z' hz')).comap
      (restrictIsoToOpen e (U (e.hom.base z') (hsupp z' hz'))).hom)
    (fun z' hz' => CenterIsoTransport.smooth_cartier_divisor_restrict_iso p e
      (U (e.hom.base z') (hsupp z' hz')) (H (e.hom.base z') (hsupp z' hz'))
      (hH (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => CenterIsoTransport.open_support_subset_comap_iso e
      (U (e.hom.base z') (hsupp z' hz')) N (H (e.hom.base z') (hsupp z' hz'))
      (hIndexBound (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => CenterIsoTransport.open_support_subset_comap_iso e
      (U (e.hom.base z') (hsupp z' hz')) Z (H (e.hom.base z') (hsupp z' hz'))
      (hBase (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => (J (e.hom.base z') (hsupp z' hz')).map
      (fun localIdeal => localIdeal.comap (CenterIsoTransport.comapSubschemeIso
        (restrictIsoToOpen e (U (e.hom.base z') (hsupp z' hz')))
        (H (e.hom.base z') (hsupp z' hz'))).hom))
    ?_ ?_ ?_ ?_
  · intro z' hz' hnone
    refine CenterIsoTransport.is_open_support_preimage_comap_iso e (U (e.hom.base z') (hsupp z' hz')) Z
      (H (e.hom.base z') (hsupp z' hz'))
      (hNone (e.hom.base z') (hsupp z' hz') ?_)
    exact CenterIsoTransport.eq_none_of_map_comap_eq_none _ hnone
  · intro z' hz' hzMem19 heq
    obtain ⟨localIdeal, hComapEq7, rfl⟩ := CenterIsoTransport.exists_some_of_map_comap_eq_some _ heq
    exact CenterIsoTransport.support_no_component_comap_iso _ localIdeal
      (hSome (e.hom.base z') (hsupp z' hz') localIdeal hComapEq7)
  · intro z' hz' hzMem19 heq x hx
    obtain ⟨localIdeal, hComapEq7, rfl⟩ := CenterIsoTransport.exists_some_of_map_comap_eq_some _ heq
    exact CenterIsoTransport.local_ideal_eq_off_set_comap_iso e N Mem (U (e.hom.base z') (hsupp z' hz'))
      (H (e.hom.base z') (hsupp z' hz')) localIdeal
      (hJLocal (e.hom.base z') (hsupp z' hz') localIdeal hComapEq7) x hx
  · intro z' hz' hzMem19 heq
    obtain ⟨localIdeal, hComapEq7, rfl⟩ := CenterIsoTransport.exists_some_of_map_comap_eq_some _ heq
    exact CenterIsoTransport.subscheme_center_condition_comap_iso p e Z μ Mem (U (e.hom.base z') (hsupp z' hz'))
      (H (e.hom.base z') (hsupp z' hz')) localIdeal
      (hWprop (e.hom.base z') (hsupp z' hz') localIdeal hComapEq7)

theorem CenterCondition.comap_iso3 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : CenterCondition W p I m Mem Z) :
    CenterCondition W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  CenterCondition.comap_iso auxiliary_divisor_iso_transport e h

theorem AuxiliaryCenterCondition.comap_iso3 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : AuxiliaryCenterCondition W p N μ Mem Z) :
    AuxiliaryCenterCondition W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  AuxiliaryCenterCondition.comap_iso auxiliary_divisor_iso_transport e h

theorem CenterCondition.comap_iso_of_structure_map_eq2 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {p' : W' ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (e : W' ≅ W) (hp : p' = e.hom ≫ p) (h : CenterCondition W p I m Mem Z) :
    CenterCondition W' p' (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  CenterCondition.comap_iso_of_structure_map_eq auxiliary_divisor_iso_transport e hp h

theorem AuxiliaryCenterCondition.comap_iso_of_structure_map_eq2 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {p' : W' ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (e : W' ≅ W) (hp : p' = e.hom ≫ p) (h : AuxiliaryCenterCondition W p N μ Mem Z) :
    AuxiliaryCenterCondition W' p' (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  AuxiliaryCenterCondition.comap_iso_of_structure_map_eq auxiliary_divisor_iso_transport e hp h

end SchemeGeometry

end
