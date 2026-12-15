/- Reading edition
Constructs stagewise isomorphisms between two appended blowup sequences sharing a prefix
and proves that compatible tail isomorphisms yield isomorphic appended sequences,
including the marked sequence version.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.B.BlowupSequenceAppendPullbacks
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

namespace BlowupSequenceData

private noncomputable def appendTailIso2 {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t₁ t₂ : BlowupSequenceData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j i : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length) :
    (s.append4 t₁).obj i ≅ (s.append4 t₂).obj i :=
  eqToIso (append_obj_of_eq_add_pos s t₁ hj hij) ≪≫ e j hjl ≪≫
    (eqToIso (append_obj_of_eq_add_pos s t₂ hj hij)).symm

private theorem appendTailIso_hom {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t₁ t₂ : BlowupSequenceData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j i : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length) :
    (appendTailIso2 s t₁ t₂ e j i hij hj hjl).hom =
      eqToHom (append_obj_of_eq_add_pos s t₁ hj hij) ≫ (e j hjl).hom ≫
        eqToHom (append_obj_of_eq_add_pos s t₂ hj hij).symm := rfl

private theorem appendTailIso_congr {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t₁ t₂ : BlowupSequenceData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j j' i : ℕ) (h : j = j')
    (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hij' : i = s.length + j') (hj' : 0 < j') (hJBound4 : j' ≤ t₁.length) :
    appendTailIso2 s t₁ t₂ e j i hij hj hjl = appendTailIso2 s t₁ t₂ e j' i hij' hj' hJBound4 := by
  subst h
  rfl

private noncomputable def appendObjIso {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t₁ t₂ : BlowupSequenceData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i : ℕ) (hi : i ≤ s.length + t₁.length) :
    (s.append4 t₁).obj i ≅ (s.append4 t₂).obj i :=
  if h : i ≤ s.length then
    eqToIso ((append_obj_of_le s t₁ h).trans (append_obj_of_le s t₂ h).symm)
  else
    appendTailIso2 s t₁ t₂ e (i - s.length) i (by omega) (by omega) (by omega)

private theorem appendObjIso_hom_of_le {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t₁ t₂ : BlowupSequenceData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i : ℕ) (h : i ≤ s.length) (hi : i ≤ s.length + t₁.length) :
    (appendObjIso s t₁ t₂ e i hi).hom =
      eqToHom ((append_obj_of_le s t₁ h).trans (append_obj_of_le s t₂ h).symm) := by
  unfold appendObjIso
  simp only [dif_pos h, eqToIso.hom]

private theorem appendObjIso_eq_tail {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t₁ t₂ : BlowupSequenceData (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i j : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hi : i ≤ s.length + t₁.length) :
    appendObjIso s t₁ t₂ e i hi = appendTailIso2 s t₁ t₂ e j i hij hj hjl := by
  have hNotLe : ¬ i ≤ s.length := by omega
  unfold appendObjIso
  rw [dif_neg hNotLe]
  exact appendTailIso_congr s t₁ t₂ e (i - s.length) j i (by omega) (by omega) (by omega)
    (by omega) hij hj hjl

theorem append_isSequenceIso_of_stagewise {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t₁ t₂ : BlowupSequenceData (s.obj s.length)) (hlen : t₁.length = t₂.length)
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (hResidualZero : (e 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom)
    (hStepEq13 : ∀ (i : ℕ) (hi : i < t₁.length),
      (e (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (e i hi.le).hom)
    (hCenterComap4 : ∀ (i : ℕ) (hi : i < t₁.length),
      (t₂.center i).comap (e i hi.le).hom = t₁.center i) :
    (s.append4 t₁).toBlowupSequence.IsSequenceIso (s.append4 t₂).toBlowupSequence := by
  have hLenEq3 : (s.append4 t₁).length = (s.append4 t₂).length := by
    rw [append_length, append_length, hlen]
  refine is_sequence_iso_of_level_isos (s.append4 t₁) (s.append4 t₂) hLenEq3
    (fun i hi => appendObjIso s t₁ t₂ e i (hi.trans_eq (append_length s t₁))) ?_ ?_ ?_
  · simp only [appendObjIso_hom_of_le s t₁ t₂ e 0 (Nat.zero_le s.length), append_isoZero_hom,
      eqToHom_trans_assoc]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (append_length s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · have h1 : i + 1 ≤ s.length := by omega
      simp only [appendObjIso_hom_of_le s t₁ t₂        e (i + 1) h1, appendObjIso_hom_of_le s t₁ t₂ e i hlt.le,
        append_map_of_lt s t₂ hlt, append_map_of_lt       s t₁ hlt,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    · subst heq
      have hLenPos : 0 < t₁.length := by omega
      have hOneLe : 1 ≤ t₁.length := by omega
      have hm0 : (e 1 hOneLe).hom ≫ t₂.map 0 = t₁.map 0 ≫ (e 0 (Nat.zero_le _)).hom :=
        hStepEq13 0 hLenPos
      simp only [appendObjIso_eq_tail s t₁ t₂ e (s.length + 1) 1 rfl Nat.one_pos hOneLe, appendTailIso_hom,
        appendObjIso_hom_of_le s t₁ t₂ e s.length le_rfl, append_map_at_length,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hm0, reassoc_of% hResidualZero]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have hIdxLt6 : i - s.length < t₁.length := by omega
      simp only [appendObjIso_eq_tail s t₁ t₂ e (i    + 1) (i - s.length + 1) (by omega) (by omega) (by omega),
        appendObjIso_eq_tail s t₁ t₂ e i (i - s.length) (by omega) hj1 hj2, appendTailIso_hom,
        append_map_of_gt s t₂ hgt, append_map_of_gt        s t₁ hgt,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% (hStepEq13 (i - s.length) hIdxLt6)]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (append_length s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · simp only [appendObjIso_hom_of_le s t₁ t₂ e i hlt.le, append_center_of_lt s t₂ hlt,
        append_center_of_lt s t₁ hlt, ← Scheme.IdealSheafData.comap_comp, eqToHom_trans]
    · subst heq
      have hLenPos : 0 < t₁.length := by omega
      have hz2 : t₁.isoZero.inv ≫ (e 0 (Nat.zero_le _)).hom = t₂.isoZero.inv := by
        rw [Iso.inv_comp_eq, ← hResidualZero, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      simp only [appendObjIso_hom_of_le s t₁ t₂ e s.length le_rfl, append_center_at_length,
        ← Scheme.IdealSheafData.comap_comp, eqToHom_trans_assoc]
      rw [← hCenterComap4 0 hLenPos]
      simp only [← Scheme.IdealSheafData.comap_comp, Category.assoc, hz2]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have hIdxLt6 : i - s.length < t₁.length := by omega
      simp only [appendObjIso_eq_tail s t₁ t₂ e i (i  - s.length) (by omega) hj1 hj2, appendTailIso_hom,
        append_center_of_gt s t₂ hgt, append_center_of_gt        s t₁ hgt,
        ← Scheme.IdealSheafData.comap_comp,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← hCenterComap4 (i - s.length) hIdxLt6]
      simp only [← Scheme.IdealSheafData.comap_comp]

theorem append_isSequenceIso {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t₁ t₂ : BlowupSequenceData (s.obj s.length)) (h : t₁.toBlowupSequence.IsSequenceIso t₂.toBlowupSequence) :
    (s.append4 t₁).toBlowupSequence.IsSequenceIso (s.append4 t₂).toBlowupSequence := by
  obtain ⟨hlen, e, hResidualZero, hStepEq13, hCenterComap4⟩ := h
  have hLenT1 : t₁.toBlowupSequence.length = t₁.length := toBlowupSequence_length t₁
  have hLenT2 : t₂.toBlowupSequence.length = t₂.length := toBlowupSequence_length t₂
  refine append_isSequenceIso_of_stagewise s t₁ t₂ (by omega) (fun i hi => e i (by omega)) ?_ ?_ ?_
  · rw [← toBlowupSequence_isoZero t₂, ← toBlowupSequence_isoZero t₁]
    exact hResidualZero
  · intro i hi
    rw [← toBlowupSequence_stepMap t₂ i, ← toBlowupSequence_stepMap t₁ i]
    exact hStepEq13 i (by omega)
  · intro i hi
    rw [← toBlowupSequence_center t₂ i, ← toBlowupSequence_center t₁ i]
    exact hCenterComap4 i (by omega)

end BlowupSequenceData

namespace MarkedBlowupSequenceData

theorem append_isSequenceIso {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : MarkedBlowupSequenceData p I m E)
    (T₁ T₂ : MarkedBlowupSequenceData (S.proj S.length ≫ p) (S.ideal S.length) m (S.boundary S.length))
    (hinv : IsoTransportAxioms.{u})
    (h : T₁.toPrincipalization2.toBlowupSequence2.IsSequenceIso T₂.toPrincipalization2.toBlowupSequence2) :
    ((S.append4 T₁ hinv).toPrincipalization2.toBlowupSequence2).IsSequenceIso
      ((S.append4 T₂ hinv).toPrincipalization2.toBlowupSequence2) := by
  rw [toPrincipalization_tower, toPrincipalization_tower] at h
  have key := BlowupSequenceData.append_isSequenceIso S.toBlowupSequenceData T₁.toBlowupSequenceData
    T₂.toBlowupSequenceData h
  rw [toPrincipalization_tower, toPrincipalization_tower, append_toBlowupSequenceData,
    append_toBlowupSequenceData]
  exact key

end MarkedBlowupSequenceData

end SchemeGeometry
