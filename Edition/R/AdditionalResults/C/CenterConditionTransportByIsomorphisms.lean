/- Reading edition
Proves that both center conditions pull back along scheme isomorphisms by induction,
assuming transport for the auxiliary case involving smooth effective Cartier divisors.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem is_iso_restrict_iso_preimage {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    IsIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := by
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  infer_instance

def restrictIsoToOpen {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    Scheme.Opens.toScheme ((Opens.map e.hom.base).obj U) ≅ Scheme.Opens.toScheme U :=
  letI := is_iso_restrict_iso_preimage e U
  asIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl)

@[simp]
theorem restrict_iso_to_open_hom {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (restrictIsoToOpen e U).hom = e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl :=
  rfl

def AuxiliaryDivisorIsoTransport : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
      (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hMemU14 : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
      (_hH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        IsSmoothEffectiveCartierDivisor ((U z hz).ι ≫ p) (H z hz))
      (hSuppN : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (hSuppZ : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
      (hNoneCase : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = Option.none →
        IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
          ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)))
      (hIdealCase : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some localIdeal → SupportContainsNoComponent localIdeal)
      (hIdealMap2 : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some localIdeal →
          ∀ x : ↥(H z hz).subscheme,
            ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
              ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
                localIdeal.comap V.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V.ι)
      (hIdealSupp : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some localIdeal →
          CenterCondition (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) localIdeal μ
            (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
            ((Z.comap (U z hz).ι).comap (H z hz).subschemeι))
      (hIdealOrd : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some localIdeal →
          ∀ (X : Scheme.{u}) (f : X ≅ (H z hz).subscheme),
            CenterCondition X (f.hom ≫ (H z hz).subschemeι ≫ (U z hz).ι ≫ p) (localIdeal.comap f.hom) μ
              (⇑f.hom.base ⁻¹' (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem))
              (((Z.comap (U z hz).ι).comap (H z hz).subschemeι).comap f.hom))
      (W' : Scheme.{u}) (e : W' ≅ W),
    AuxiliaryCenterCondition W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom)

private theorem support_comap_iso_eq_preimage {X Y : Scheme.{u}} (e : X ≅ Y) (Z : Y.IdealSheafData) :
    ((Z.comap e.hom).support : Set ↥X) = ⇑e.hom.base ⁻¹' (Z.support : Set ↥Y) := by
  ext x
  simp

private theorem preimage_preimage_base_eq_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (S : Set ↥C) :
    ⇑f.base ⁻¹' (⇑g.base ⁻¹' S) = ⇑(f ≫ g).base ⁻¹' S := by
  ext x
  simp

private theorem restrict_iso_comp_inclusion {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (restrictIsoToOpen e U).hom ≫ U.ι = Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ e.hom := by
  rw [restrict_iso_to_open_hom, Scheme.Hom.resLE_comp_ι]

private theorem restrict_iso_comp_structure_map {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (U : Y.Opens) :
    (restrictIsoToOpen e U).hom ≫ (U.ι ≫ q) =
      Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ (e.hom ≫ q) := by
  rw [← Category.assoc, restrict_iso_comp_inclusion, Category.assoc]

private theorem comap_restrict_iso_eq {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) (I : Y.IdealSheafData) :
    (I.comap U.ι).comap (restrictIsoToOpen e U).hom =
      (I.comap e.hom).comap (Scheme.Opens.ι ((Opens.map e.hom.base).obj U)) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, restrict_iso_comp_inclusion]

private theorem preimage_restrict_iso_eq {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) (Mem : Set ↥Y) :
    ⇑(restrictIsoToOpen e U).hom.base ⁻¹' (⇑U.ι.base ⁻¹' Mem) =
      ⇑(Scheme.Opens.ι ((Opens.map e.hom.base).obj U)).base ⁻¹' (⇑e.hom.base ⁻¹' Mem) := by
  rw [preimage_preimage_base_eq_comp, preimage_preimage_base_eq_comp, restrict_iso_comp_inclusion]

private theorem center_condition_congr {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {I I' : W.IdealSheafData} {m : ℕ}
    {Mem superset2 : Set ↥W} {Z Z' : W.IdealSheafData} (hp : p = p') (hI : I = I')
    (hMemSub : Mem = superset2) (hDataZ : Z = Z') (h : CenterCondition W p I m Mem Z) :
    CenterCondition W p' I' m superset2 Z' := by
  subst hp
  subst hI
  subst hMemSub
  subst hDataZ
  exact h

private theorem auxiliary_center_condition_congr {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N N' : W.IdealSheafData} {μ : ℕ}
    {Mem superset2 : Set ↥W} {Z Z' : W.IdealSheafData} (hp : p = p') (hN : N = N')
    (hMemSub : Mem = superset2) (hDataZ : Z = Z') (h : AuxiliaryCenterCondition W p N μ Mem Z) :
    AuxiliaryCenterCondition W p' N' μ superset2 Z' := by
  subst hp
  subst hN
  subst hMemSub
  subst hDataZ
  exact h

private theorem center_iso_of_support_subset {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) (W' : Scheme.{u}) (e : W' ≅ W) :
    CenterCondition W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine CenterCondition.basic2 ?_
  rw [support_comap_iso_eq_preimage e Z]
  exact Set.preimage_mono h

private theorem center_iso_of_two_le_mult {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) (W' : Scheme.{u}) (e : W' ≅ W) :
    CenterCondition W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  CenterCondition.exists_cubic_dominant hm

private theorem center_iso_of_factorization {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : (M.support : Set ↥W) ⊆ Mem) (hMultLe3 : m ≤ μ)
    (hDataZ : (Z.support : Set ↥W) ⊆ orderLocus N μ) (hLocalProp2 : AuxiliaryCenterCondition W p N μ Mem Z)
    (ih : ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      AuxiliaryCenterCondition W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    CenterCondition W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine CenterCondition.decompose2 (M.comap e.hom) (N.comap e.hom) μ ?_ ?_ hMultLe3 ?_ (ih W' e)
  · rw [hI, Scheme.IdealSheafData.comap_mul]
  · rw [support_comap_iso_eq_preimage e M]
    exact Set.preimage_mono hM
  · rw [support_comap_iso_eq_preimage e Z, orderLocus_comap_iso e N μ]
    exact Set.preimage_mono hDataZ

private theorem center_iso_of_local {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (hLocalProp2 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      CenterCondition (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (X : Scheme.{u}) (f : X ≅ (U z hz).toScheme),
      CenterCondition X (f.hom ≫ ((U z hz).ι ≫ p)) ((I.comap (U z hz).ι).comap f.hom) m
        (⇑f.hom.base ⁻¹' (⇑(U z hz).ι.base ⁻¹' Mem)) ((Z.comap (U z hz).ι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    CenterCondition W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine CenterCondition.localize
    (fun z' hz' =>
      (Opens.map e.hom.base).obj
        (U (e.hom.base z') (by rwa [Scheme.IdealSheafData.mem_support_comap_iff] at hz')))
    (fun z' hz' => ?_) ?_
  · exact hU (e.hom.base z') (by rwa [Scheme.IdealSheafData.mem_support_comap_iff] at hz')
  · intro z' hz'
    have hz : e.hom.base z' ∈ Z.support := by
      rwa [Scheme.IdealSheafData.mem_support_comap_iff] at hz'
    exact center_condition_congr (restrict_iso_comp_structure_map p e (U (e.hom.base z') hz))
      (comap_restrict_iso_eq e (U (e.hom.base z') hz) I)
      (preimage_restrict_iso_eq e (U (e.hom.base z') hz) Mem)
      (comap_restrict_iso_eq e (U (e.hom.base z') hz) Z)
      (ih (e.hom.base z') hz _ (restrictIsoToOpen e (U (e.hom.base z') hz)))

private theorem aux_center_iso_of_support_subset {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) (W' : Scheme.{u}) (e : W' ≅ W) :
    AuxiliaryCenterCondition W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine AuxiliaryCenterCondition.basic2 ?_
  rw [support_comap_iso_eq_preimage e Z]
  exact Set.preimage_mono h

private theorem aux_center_iso_of_two_le_mult {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hMultLe3 : 2 ≤ μ) (W' : Scheme.{u}) (e : W' ≅ W) :
    AuxiliaryCenterCondition W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  AuxiliaryCenterCondition.exists_cubic_dominant hMultLe3

private theorem aux_center_iso_of_local {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (hLocalProp2 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      AuxiliaryCenterCondition (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (X : Scheme.{u}) (f : X ≅ (U z hz).toScheme),
      AuxiliaryCenterCondition X (f.hom ≫ ((U z hz).ι ≫ p)) ((N.comap (U z hz).ι).comap f.hom) μ
        (⇑f.hom.base ⁻¹' (⇑(U z hz).ι.base ⁻¹' Mem)) ((Z.comap (U z hz).ι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    AuxiliaryCenterCondition W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine AuxiliaryCenterCondition.ofLocal
    (fun z' hz' =>
      (Opens.map e.hom.base).obj
        (U (e.hom.base z') (by rwa [Scheme.IdealSheafData.mem_support_comap_iff] at hz')))
    (fun z' hz' => ?_) ?_
  · exact hU (e.hom.base z') (by rwa [Scheme.IdealSheafData.mem_support_comap_iff] at hz')
  · intro z' hz'
    have hz : e.hom.base z' ∈ Z.support := by
      rwa [Scheme.IdealSheafData.mem_support_comap_iff] at hz'
    exact auxiliary_center_condition_congr (restrict_iso_comp_structure_map p e (U (e.hom.base z') hz))
      (comap_restrict_iso_eq e (U (e.hom.base z') hz) N)
      (preimage_restrict_iso_eq e (U (e.hom.base z') hz) Mem)
      (comap_restrict_iso_eq e (U (e.hom.base z') hz) Z)
      (ih (e.hom.base z') hz _ (restrictIsoToOpen e (U (e.hom.base z') hz)))

private theorem aux_center_iso_of_divisor (hT : AuxiliaryDivisorIsoTransport.{u}) {k : Type u} [Field k]
    (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData)
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), IsSmoothEffectiveCartierDivisor ((U z hz).ι ≫ p) (H z hz))
    (hSupportSub4 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
        ((H z hz).support : Set ↥(U z hz).toScheme))
    (hSubset56 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
        ((H z hz).support : Set ↥(U z hz).toScheme))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
    (hNone : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = Option.none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)))
    (hSome : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some localIdeal → SupportContainsNoComponent localIdeal)
    (hJLocal : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some localIdeal →
        ∀ x : ↥(H z hz).subscheme,
          ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
            ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
              localIdeal.comap V.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V.ι)
    (hStep27 : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some localIdeal →
        CenterCondition (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) localIdeal μ
          (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
          ((Z.comap (U z hz).ι).comap (H z hz).subschemeι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (localIdeal : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some localIdeal →
        ∀ (X : Scheme.{u}) (f : X ≅ (H z hz).subscheme),
          CenterCondition X (f.hom ≫ (H z hz).subschemeι ≫ (U z hz).ι ≫ p) (localIdeal.comap f.hom) μ
            (⇑f.hom.base ⁻¹' (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem))
            (((Z.comap (U z hz).ι).comap (H z hz).subschemeι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    AuxiliaryCenterCondition W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  hT k W p N μ Mem Z U hU H hH hSupportSub4 hSubset56 J hNone hSome hJLocal hStep27 ih W' e

private theorem center_condition_iso_induction (hT : AuxiliaryDivisorIsoTransport.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) (h : CenterCondition W p I m Mem Z) :
    ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      CenterCondition W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  @CenterCondition.rec k _
    (fun W p I m Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      CenterCondition W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun W p N μ Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      AuxiliaryCenterCondition W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun {W p I m Mem Z} h => center_iso_of_support_subset W p I m Mem Z h)
    (fun {W p I m Mem Z} hm => center_iso_of_two_le_mult W p I m Mem Z hm)
    (fun {W p I m Mem Z} M N μ hI hM hMultLe3 hDataZ hStageHyp2 hSnc7 =>
      center_iso_of_factorization W p I m Mem Z M N μ hI hM hMultLe3 hDataZ hStageHyp2 hSnc7)
    (fun {W p I m Mem Z} U hU hStageHyp2 hSnc7 =>
      center_iso_of_local W p I m Mem Z U hU hStageHyp2 hSnc7)
    (fun {W p N μ Mem Z} h => aux_center_iso_of_support_subset W p N μ Mem Z h)
    (fun {W p N μ Mem Z} hMultLe3 => aux_center_iso_of_two_le_mult W p N μ Mem Z hMultLe3)
    (fun {W p N μ Mem Z} U hU hStageHyp2 hSnc7 =>
      aux_center_iso_of_local W p N μ Mem Z U hU hStageHyp2 hSnc7)
    (fun {W p N μ Mem Z} U hU H hH hSupportSub4 hSubset56 J hNone hSome hJLocal hStep27 hSnc7 =>
      aux_center_iso_of_divisor hT W p N μ Mem Z U hU H hH hSupportSub4 hSubset56 J hNone hSome hJLocal
        hStep27 hSnc7)
    W p I m Mem Z h

private theorem aux_center_condition_iso_induction (hT : AuxiliaryDivisorIsoTransport.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) (h : AuxiliaryCenterCondition W p N μ Mem Z) :
    ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      AuxiliaryCenterCondition W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  @AuxiliaryCenterCondition.rec k _
    (fun W p I m Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      CenterCondition W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun W p N μ Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      AuxiliaryCenterCondition W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun {W p I m Mem Z} h => center_iso_of_support_subset W p I m Mem Z h)
    (fun {W p I m Mem Z} hm => center_iso_of_two_le_mult W p I m Mem Z hm)
    (fun {W p I m Mem Z} M N μ hI hM hMultLe3 hDataZ hStageHyp2 hSnc7 =>
      center_iso_of_factorization W p I m Mem Z M N μ hI hM hMultLe3 hDataZ hStageHyp2 hSnc7)
    (fun {W p I m Mem Z} U hU hStageHyp2 hSnc7 =>
      center_iso_of_local W p I m Mem Z U hU hStageHyp2 hSnc7)
    (fun {W p N μ Mem Z} h => aux_center_iso_of_support_subset W p N μ Mem Z h)
    (fun {W p N μ Mem Z} hMultLe3 => aux_center_iso_of_two_le_mult W p N μ Mem Z hMultLe3)
    (fun {W p N μ Mem Z} U hU hStageHyp2 hSnc7 =>
      aux_center_iso_of_local W p N μ Mem Z U hU hStageHyp2 hSnc7)
    (fun {W p N μ Mem Z} U hU H hH hSupportSub4 hSubset56 J hNone hSome hJLocal hStep27 hSnc7 =>
      aux_center_iso_of_divisor hT W p N μ Mem Z U hU H hH hSupportSub4 hSubset56 J hNone hSome hJLocal
        hStep27 hSnc7)
    W p N μ Mem Z h

theorem CenterCondition.comap_iso (hT : AuxiliaryDivisorIsoTransport.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : CenterCondition W p I m Mem Z) :
    CenterCondition W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  center_condition_iso_induction hT W p I m Mem Z h W' e

theorem AuxiliaryCenterCondition.comap_iso (hT : AuxiliaryDivisorIsoTransport.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : AuxiliaryCenterCondition W p N μ Mem Z) :
    AuxiliaryCenterCondition W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  aux_center_condition_iso_induction hT W p N μ Mem Z h W' e

theorem CenterCondition.comap_iso_of_structure_map_eq (hT : AuxiliaryDivisorIsoTransport.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {p' : W' ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (hp : p' = e.hom ≫ p)
    (h : CenterCondition W p I m Mem Z) :
    CenterCondition W' p' (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  subst hp
  exact CenterCondition.comap_iso hT e h

theorem AuxiliaryCenterCondition.comap_iso_of_structure_map_eq (hT : AuxiliaryDivisorIsoTransport.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {p' : W' ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (hp : p' = e.hom ≫ p)
    (h : AuxiliaryCenterCondition W p N μ Mem Z) :
    AuxiliaryCenterCondition W' p' (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  subst hp
  exact AuxiliaryCenterCondition.comap_iso hT e h

end SchemeGeometry

end
