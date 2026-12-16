/- Reading edition
Builds isomorphism and pullback comparisons for concatenated blowup sequences, showing
that levelwise pullback squares between two appended pairs assemble into pullback data for
the concatenation, including the marked variants.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.M.MarkedSequencePullbackCompatibility
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BlowupSequenceData

theorem is_sequence_iso_of_level_isos {X : Scheme.{u}} (d d' : BlowupSequenceData X)
    (hlen : d.length = d'.length)
    (e : ∀ i : ℕ, i ≤ d.length → (d.obj i ≅ d'.obj i))
    (hResidualZero : (e 0 (Nat.zero_le _)).hom ≫ d'.isoZero.hom = d.isoZero.hom)
    (hStepEq13 : ∀ (i : ℕ) (hi : i < d.length),
      (e (i + 1) hi).hom ≫ d'.map i = d.map i ≫ (e i hi.le).hom)
    (hCenterComap4 : ∀ (i : ℕ) (hi : i < d.length),
      (d'.center i).comap (e i hi.le).hom = d.center i) :
    d.toBlowupSequence.IsSequenceIso d'.toBlowupSequence := by
  refine ⟨?_, fun i hi => e i (hi.trans_eq d.toBlowupSequence_length), ?_, ?_, ?_⟩
  · rw [d.toBlowupSequence_length, d'.toBlowupSequence_length]
    exact hlen
  · rw [d'.toBlowupSequence_isoZero, d.toBlowupSequence_isoZero]
    exact hResidualZero
  · intro i hi
    rw [d'.toBlowupSequence_stepMap, d.toBlowupSequence_stepMap]
    exact hStepEq13 i (lt_of_lt_of_eq hi d.toBlowupSequence_length)
  · intro i hi
    rw [d'.toBlowupSequence_center, d.toBlowupSequence_center]
    exact hCenterComap4 i (lt_of_lt_of_eq hi d.toBlowupSequence_length)

theorem to_of_blowup_sequence_iso {X : Scheme.{u}} (s : BlowupSequence2 X) :
    (ofBlowupSequence s).toBlowupSequence.IsSequenceIso s := by
  refine ⟨(toBlowupSequence_length (ofBlowupSequence s)).trans (ofBlowupSequence_length s), fun i _ => Iso.refl _, ?_, ?_, ?_⟩
  · have hIsoZeroEq : (ofBlowupSequence s).toBlowupSequence.isoZero = s.isoZero :=
      (toBlowupSequence_isoZero (ofBlowupSequence s)).trans (ofBlowupSequence_isoZero s)
    have hz : (ofBlowupSequence s).toBlowupSequence.isoZero.hom = s.isoZero.hom :=
      congrArg (fun e : (ofBlowupSequence s).toBlowupSequence.obj2 0 ≅ X => e.hom) hIsoZeroEq
    exact (Category.id_comp s.isoZero.hom).trans hz.symm
  · intro i _
    have hb : (ofBlowupSequence s).toBlowupSequence.stepMap2 i = s.stepMap2 i :=
      (toBlowupSequence_stepMap (ofBlowupSequence s) i).trans (ofBlowupSequence_map s i)
    exact (Category.id_comp (s.stepMap2 i)).trans
      ((Category.comp_id ((ofBlowupSequence s).toBlowupSequence.stepMap2 i)).trans hb).symm
  · intro i _
    have hc : (ofBlowupSequence s).toBlowupSequence.center i = s.center i :=
      (toBlowupSequence_center (ofBlowupSequence s) i).trans (ofBlowupSequence_center s i)
    rw [hc]
    show (s.center i).comap (𝟙 (s.obj2 i)) = s.center i
    simp

@[reducible]
def empty (X : Scheme.{u}) : BlowupSequenceData X := trivialData X

@[simp]
theorem empty_length (X : Scheme.{u}) : (empty X).length = 0 :=
  trivialData_length X

@[simp]
theorem empty_obj (X : Scheme.{u}) (i : ℕ) : (empty X).obj i = X :=
  trivialData_obj X i

@[simp]
theorem empty_isoZero (X : Scheme.{u}) : (empty X).isoZero = Iso.refl X :=
  trivialData_isoZero X

theorem append_obj_of_eq_length {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) {j : ℕ} (h : j = s.length) :
    (s.append4 t).obj j = s.obj s.length := by
  subst h
  exact append_obj_of_le s t le_rfl

theorem append_obj_of_eq_add_pos {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) {i j : ℕ} (hi : 0 < i) (h : j = s.length + i) :
    (s.append4 t).obj j = t.obj i := by
  have h2 : j - s.length = i := by omega
  rw [append_obj_of_gt s t (by omega), h2]

def appendObjIsoSecond {X : Scheme.{u}} (s : BlowupSequenceData X) (t : BlowupSequenceData (s.obj s.length))
    (i j : ℕ) (h : j = s.length + i) : (s.append4 t).obj j ≅ t.obj i :=
  if hi : 0 < i then eqToIso (append_obj_of_eq_add_pos s t hi h)
  else
    eqToIso (append_obj_of_eq_length s t (by omega)) ≪≫ t.isoZero.symm ≪≫
      eqToIso (congrArg (fun n => t.obj n) (show (0 : ℕ) = i by omega))

theorem appendObjIsoSecond_zero_isoZero {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) :
    (s.appendObjIsoSecond t 0 s.length (Nat.add_zero s.length).symm).hom ≫ t.isoZero.hom =
      eqToHom (append_obj_of_eq_length s t rfl) := by
  unfold appendObjIsoSecond
  rw [dif_neg (Nat.lt_irrefl 0)]
  simp

private theorem appendObjIsoSecond_hom_of_pos {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (i j : ℕ) (hi : 0 < i) (h : j = s.length + i) :
    (s.appendObjIsoSecond t i j h).hom = eqToHom (append_obj_of_eq_add_pos s t hi h) := by
  unfold appendObjIsoSecond
  rw [dif_pos hi, eqToIso.hom]

private theorem appendObjIsoSecond_hom_succ {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (i j : ℕ) (h : j + 1 = s.length + (i + 1)) :
    (s.appendObjIsoSecond t (i + 1) (j + 1) h).hom =
      eqToHom (append_obj_of_eq_add_pos s t (Nat.succ_pos i) h) :=
  appendObjIsoSecond_hom_of_pos s t (i + 1) (j + 1) (Nat.succ_pos i) h

private theorem appendObjIsoSecond_hom_zero {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (j : ℕ) (h : j = s.length + 0) :
    (s.appendObjIsoSecond t 0 j h).hom =
      eqToHom (append_obj_of_eq_length s t (show j = s.length by omega)) ≫ t.isoZero.inv := by
  unfold appendObjIsoSecond
  rw [dif_neg (Nat.lt_irrefl 0)]
  simp

private theorem map_eq_of_index_eq {Y : Scheme.{u}} (d : BlowupSequenceData Y) {a b : ℕ}
    (hab : a = b) :
    d.map a = eqToHom (congrArg d.obj (congrArg (fun n => n + 1) hab)) ≫ d.map b ≫
      eqToHom (congrArg d.obj hab.symm) := by
  subst hab
  simp

theorem append_map_comp_iso {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (i j : ℕ) (h : j = s.length + i) :
    (s.append4 t).map j ≫ (s.appendObjIsoSecond t i j h).hom =
      (s.appendObjIsoSecond t (i + 1) (j + 1) (by omega)).hom ≫ t.map i := by
  by_cases hi : 0 < i
  · have hgt : s.length < j := by omega
    rw [appendObjIsoSecond_hom_of_pos s                  t i j hi h,
      appendObjIsoSecond_hom_succ s t i                j (by omega),
      append_map_of_gt s t hgt,
      map_eq_of_index_eq t (show j -          s.length = i by omega)]
    simp
  · have hiZero : i = 0 := by omega
    subst hiZero
    have hj : j = s.length :=   by omega
    subst hj
    rw [appendObjIsoSecond_hom_zero                 s t s.length h,
      appendObjIsoSecond_hom_succ                   s t 0 s.length (by omega),
      append_map_at_length s                 t]
    simp

private theorem center_comap_eq_to_hom_congr {Z Y : Scheme.{u}} (t : BlowupSequenceData Z)
    {a b : ℕ} (e : a = b) (h1 : Y = t.obj a) (h2 : Y = t.obj b) :
    (t.center a).comap (eqToHom h1) = (t.center b).comap (eqToIso h2).hom := by
  subst e
  rfl

private theorem comap_comap_eqToHom {A B C : Scheme.{u}} (e : A = B)
    (f : B ⟶ C) (I : C.IdealSheafData) (e' : A = B) :
    (I.comap f).comap (eqToHom e') = I.comap (eqToHom e ≫ f) := by
  subst e
  simp

theorem append_center_eq_comap {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (i j : ℕ) (h : j = s.length + i) :
    (s.append4 t).center j = (t.center i).comap (s.appendObjIsoSecond t i j h).hom := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    obtain rfl : j = s.length := by omega
    have hiso : (s.appendObjIsoSecond t 0 s.length h).hom =
        eqToHom (append_obj_of_eq_length s t rfl) ≫ t.isoZero.inv := by
      unfold appendObjIsoSecond
      rw [dif_neg (Nat.lt_irrefl 0)]
      simp
    rw [append_center_at_length, hiso]
    exact comap_comap_eqToHom _ _ _ _
  · have hj : s.length < j := by omega
    have hiso : s.appendObjIsoSecond t       i j h = eqToIso (append_obj_of_eq_add_pos s t hi h) := by
      unfold appendObjIsoSecond
      exact dif_pos hi
    rw [append_center_of_gt s t hj, hiso]
    exact center_comap_eq_to_hom_congr                 t (show j - s.length = i by omega) _ _

def pullbackCompOfLevels {X' X : Scheme.{u}} (d' : BlowupSequenceData X') (d : BlowupSequenceData X)
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i)) (i : ℕ)
    (hi : i ≤ d'.toBlowupSequence.length) : d'.toBlowupSequence.obj2 i ⟶ d.toBlowupSequence.obj2 i :=
  eqToHom (toBlowupSequence_modelOver d' i) ≫ c i (hi.trans_eq (toBlowupSequence_length d')) ≫
    eqToHom (toBlowupSequence_modelOver d i).symm

private theorem toBlowupSequence_length_eq {X' X : Scheme.{u}} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (hlen : d'.length = d.length) : d'.toBlowupSequence.length = d.toBlowupSequence.length := by
  rw [toBlowupSequence_length, toBlowupSequence_length]
  exact hlen

private theorem pullbackComp_zero_compat {X' X : Scheme.{u}} {g : X' ⟶ X} {d' : BlowupSequenceData X'}
    {d : BlowupSequenceData X} (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hResidualZero : c 0 (Nat.zero_le _) ≫ d.isoZero.hom = d'.isoZero.hom ≫ g) :
    pullbackCompOfLevels d' d c 0 (Nat.zero_le _) ≫ d.toBlowupSequence.isoZero.hom = d'.toBlowupSequence.isoZero.hom ≫ g := by
  have hp : pullbackCompOfLevels d' d c 0 (Nat.zero_le _) = c 0 (Nat.zero_le _) :=
    (Category.id_comp (c 0 (Nat.zero_le _) ≫ 𝟙 (d.obj 0))).trans (Category.comp_id _)
  have hz : d.toBlowupSequence.isoZero.hom = d.isoZero.hom :=
    congrArg (fun e : d.toBlowupSequence.obj2 0 ≅ X => e.hom) (toBlowupSequence_isoZero d)
  have hz' : d'.toBlowupSequence.isoZero.hom = d'.isoZero.hom :=
    congrArg (fun e : d'.toBlowupSequence.obj2 0 ≅ X' => e.hom) (toBlowupSequence_isoZero d')
  rw [hp, hz, hz']
  exact hResidualZero

private theorem pullbackComp_isPullback {X' X : Scheme.{u}} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hpb : ∀ (i : ℕ) (hi : i < d'.length),
      IsPullback (c (i + 1) hi) (d'.map i) (d.map i) (c i hi.le))
    (i : ℕ) (hi : i < d'.toBlowupSequence.length) :
    IsPullback (pullbackCompOfLevels d' d c (i + 1) hi) (d'.toBlowupSequence.stepMap2 i) (d.toBlowupSequence.stepMap2 i)
      (pullbackCompOfLevels d' d c i hi.le) := by
  have hi' : i < d'.length := hi.trans_eq (toBlowupSequence_length d')
  have h1 : pullbackCompOfLevels d' d c (i + 1) hi = c (i + 1) hi' := by
    show 𝟙 (d'.obj (i + 1)) ≫ c (i + 1) hi' ≫ 𝟙 (d.obj (i + 1)) = c (i + 1) hi'
    rw [Category.id_comp, Category.comp_id]
  have h2 : pullbackCompOfLevels d' d c i hi.le = c i hi'.le := by
    show 𝟙 (d'.obj i) ≫ c i hi'.le ≫ 𝟙 (d.obj i) = c i hi'.le
    rw [Category.id_comp, Category.comp_id]
  rw [h1, h2, toBlowupSequence_stepMap, toBlowupSequence_stepMap]
  exact hpb i hi'

private theorem ideal_eq_comap_of_heq {A A' B B' : Scheme.{u}} (e1 : A = A') (e2 : B = B')
    (f : A' ⟶ B') (I : B.IdealSheafData) (I' : B'.IdealSheafData)
    (J : A.IdealSheafData) (J' : A'.IdealSheafData)
    (hI : HEq I I') (hIndexJ : HEq J J') (h : J' = I'.comap f) :
    J = I.comap (eqToHom e1 ≫ f ≫ eqToHom e2.symm) := by
  subst e1
  subst e2
  have hI2 : I = I' := eq_of_heq hI
  have hJ2 : J = J' := eq_of_heq hIndexJ
  rw [hI2, hJ2, h]
  simp

private theorem pullbackComp_center_eq {X' X : Scheme.{u}} {d' : BlowupSequenceData X'} {d : BlowupSequenceData X}
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hc : ∀ (i : ℕ) (hi : i < d'.length), d'.center i = (d.center i).comap (c i hi.le))
    (i : ℕ) (hi : i < d'.toBlowupSequence.length) :
    d'.toBlowupSequence.center i = (d.toBlowupSequence.center i).comap (pullbackCompOfLevels d' d c i hi.le) := by
  have h1 : i < d'.length := lt_of_lt_of_eq hi (toBlowupSequence_length d')
  have key := ideal_eq_comap_of_heq (toBlowupSequence_modelOver d' i) (toBlowupSequence_modelOver d i) (c i h1.le)
    (d.toBlowupSequence.center i) (d.center i) (d'.toBlowupSequence.center i) (d'.center i)
    (heq_of_eq (toBlowupSequence_center d i)) (heq_of_eq (toBlowupSequence_center d' i)) (hc i h1)
  exact key

def pullbackDataOfLevels {X' X : Scheme.{u}} (g : X' ⟶ X) (d' : BlowupSequenceData X')
    (d : BlowupSequenceData X) (hlen : d'.length = d.length)
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hResidualZero : c 0 (Nat.zero_le _) ≫ d.isoZero.hom = d'.isoZero.hom ≫ g)
    (hpb : ∀ (i : ℕ) (hi : i < d'.length),
      IsPullback (c (i + 1) hi) (d'.map i) (d.map i) (c i hi.le))
    (hc : ∀ (i : ℕ) (hi : i < d'.length), d'.center i = (d.center i).comap (c i hi.le)) :
    SequencePullbackData g d'.toBlowupSequence d.toBlowupSequence where
  comp := pullbackCompOfLevels d' d c
  comp_zero := pullbackComp_zero_compat c hResidualZero
  pullback := pullbackComp_isPullback c hpb
  length_eq := toBlowupSequence_length_eq hlen
  center_eq := pullbackComp_center_eq c hc

end BlowupSequenceData

namespace SequencePullbackData

def finalMap {X' X : Scheme.{u}} {g : X' ⟶ X} {t : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (D : SequencePullbackData g t s) : t.obj2 t.length ⟶ s.obj2 s.length :=
  D.comp t.length le_rfl ≫ eqToHom (congrArg (fun n => s.obj2 n) D.length_eq)

theorem finalMap_def {X' X : Scheme.{u}} {g : X' ⟶ X} {t : BlowupSequence2 X'} {s : BlowupSequence2 X}
    (D : SequencePullbackData g t s) :
    D.finalMap = D.comp t.length le_rfl ≫ eqToHom (congrArg (fun n => s.obj2 n) D.length_eq) :=
  rfl

end SequencePullbackData

namespace BlowupSequenceData

def appendPullbackComp {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (s' : BlowupSequenceData X')
    (t' : BlowupSequenceData (s'.obj s'.length))
    (D : SequencePullbackData g s'.toBlowupSequence s.toBlowupSequence)
    (D' : SequencePullbackData D.finalMap t'.toBlowupSequence t.toBlowupSequence)
    (i : ℕ) (hi : i ≤ (s'.append4 t').length) :
    (s'.append4 t').obj i ⟶ (s.append4 t).obj i :=
  have hlen : s'.length = s.length :=
    (toBlowupSequence_length s').symm.trans (D.length_eq.trans (toBlowupSequence_length s))
  have hiLeTotal : i ≤ s'.length + t'.length := hi
  if h : i ≤ s'.length then
    eqToHom (append_obj_of_le s' t' h) ≫ eqToHom (toBlowupSequence_modelOver s' i).symm ≫
      D.comp i (h.trans_eq (toBlowupSequence_length s').symm) ≫ eqToHom (toBlowupSequence_modelOver s i) ≫
        eqToHom (append_obj_of_le s t (show i ≤ s.length by omega)).symm
  else
    (s'.appendObjIsoSecond t' (i - s'.length) i (by omega)).hom ≫
      eqToHom (toBlowupSequence_modelOver t' (i - s'.length)).symm ≫
        D'.comp (i - s'.length)
            ((show i - s'.length ≤ t'.length by omega).trans_eq (toBlowupSequence_length t').symm) ≫
          eqToHom (toBlowupSequence_modelOver t (i - s'.length)) ≫
            (s.appendObjIsoSecond t (i - s'.length) i (by omega)).inv

theorem append_length_eq_of_pullback {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (s' : BlowupSequenceData X')
    (t' : BlowupSequenceData (s'.obj s'.length))
    (D : SequencePullbackData g s'.toBlowupSequence s.toBlowupSequence)
    (D' : SequencePullbackData D.finalMap t'.toBlowupSequence t.toBlowupSequence) :
    (s'.append4 t').length = (s.append4 t).length := by
  have h1 : s'.length = s.length :=
    (toBlowupSequence_length s').symm.trans (D.length_eq.trans (toBlowupSequence_length s))
  have h2 : t'.length = t.length :=
    (toBlowupSequence_length t').symm.trans (D'.length_eq.trans (toBlowupSequence_length t))
  show s'.length + t'.length = s.length + t.length
  omega

private theorem eqToHom_square_of_heq {P Q Q' R R' S X' X : Scheme.{u}}
    (a₁ : P = Q) (a₂ : Q = Q') (a₃ : R' = R) (a₄ : R = S) (a₅ : S = R)
    (u : Q' ⟶ R') (rhs1 : R ⟶ X) (lhs1 : R' ⟶ X) (rhs2 : Q ⟶ X') (lhs2 : Q' ⟶ X')
    (g : X' ⟶ X) (h1 : HEq lhs1 rhs1) (h2 : HEq lhs2 rhs2)
    (key : u ≫ lhs1 = lhs2 ≫ g) :
    (eqToHom a₁ ≫ eqToHom a₂ ≫ u ≫ eqToHom a₃ ≫ eqToHom a₄) ≫ eqToHom a₅ ≫ rhs1 =
      (eqToHom a₁ ≫ rhs2) ≫ g := by
  subst a₄
  subst a₃
  subst a₂
  subst a₁
  have e1 : lhs1 = rhs1 := eq_of_heq h1
  have e2 : lhs2 = rhs2 := eq_of_heq h2
  subst e1
  subst e2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact key

private theorem appendPullbackComp_zero {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (s' : BlowupSequenceData X')
    (t' : BlowupSequenceData (s'.obj s'.length))
    (D : SequencePullbackData g s'.toBlowupSequence s.toBlowupSequence)
    (D' : SequencePullbackData D.finalMap t'.toBlowupSequence t.toBlowupSequence) :
    appendPullbackComp g s t s' t' D D' 0 (Nat.zero_le _) ≫ (s.append4 t).isoZero.hom =
      (s'.append4 t').isoZero.hom ≫ g := by
  rw [append_isoZero_hom s t, append_isoZero_hom s' t']
  refine eqToHom_square_of_heq (append_obj_of_le s' t' (Nat.zero_le _))
    (toBlowupSequence_modelOver s' 0).symm (toBlowupSequence_modelOver s 0) (append_obj_of_le s t (Nat.zero_le _)).symm
    (append_obj_zero s t) (D.comp 0 (Nat.zero_le _)) s.isoZero.hom s.toBlowupSequence.isoZero.hom
    s'.isoZero.hom s'.toBlowupSequence.isoZero.hom g ?_ ?_ D.comp_zero
  · exact heq_of_eq (congrArg (fun e : s.toBlowupSequence.obj2 0 ≅ X => e.hom) (toBlowupSequence_isoZero s))
  · exact heq_of_eq (congrArg (fun e : s'.toBlowupSequence.obj2 0 ≅ X' => e.hom) (toBlowupSequence_isoZero s'))

private theorem isPullback_of_isos {srcPullback srcLeft srcRight srcBase dstPullback dstLeft dstRight dstBase : Scheme.{u}}
    {fst : srcPullback ⟶ srcLeft} {snd : srcPullback ⟶ srcRight} {f : srcLeft ⟶ srcBase} {gg : srcRight ⟶ srcBase}
    (h : IsPullback fst snd f gg)
    (isoPullback2 : srcPullback ≅ dstPullback) (eA : srcLeft ≅ dstLeft) (eB : srcRight ≅ dstRight) (isoBase : srcBase ≅ dstBase)
    {newFst : dstPullback ⟶ dstLeft} {sndMap : dstPullback ⟶ dstRight} {f' : dstLeft ⟶ dstBase} {rightLeg : dstRight ⟶ dstBase}
    (h1 : newFst = isoPullback2.inv ≫ fst ≫ eA.hom) (h2 : sndMap = isoPullback2.inv ≫ snd ≫ eB.hom)
    (h3 : f' = eA.inv ≫ f ≫ isoBase.hom) (h4 : rightLeg = eB.inv ≫ gg ≫ isoBase.hom) :
    IsPullback newFst sndMap f' rightLeg := by
  subst h1
  subst h2
  subst h3
  subst h4
  refine h.of_iso isoPullback2 eA eB isoBase ?_ ?_ ?_ ?_ <;> simp

private theorem isPullback_of_eqs {srcPullback srcLeft srcRight srcBase dstPullback dstLeft dstRight dstBase : Scheme.{u}}
    {fst : srcPullback ⟶ srcLeft} {snd : srcPullback ⟶ srcRight} {f : srcLeft ⟶ srcBase} {gg : srcRight ⟶ srcBase}
    (h : IsPullback fst snd f gg)
    (hPullbackEq : dstPullback = srcPullback) (ex : srcLeft = dstLeft) (hRightEq5 : srcRight = dstRight) (hBaseEq13 : srcBase = dstBase)
    {newFst : dstPullback ⟶ dstLeft} {sndMap : dstPullback ⟶ dstRight} {f' : dstLeft ⟶ dstBase} {rightLeg : dstRight ⟶ dstBase}
    (h1 : newFst = eqToHom hPullbackEq ≫ fst ≫ eqToHom ex)
    (h2 : sndMap = eqToHom hPullbackEq ≫ snd ≫ eqToHom hRightEq5)
    (h3 : f' = eqToHom ex.symm ≫ f ≫ eqToHom hBaseEq13)
    (h4 : rightLeg = eqToHom hRightEq5.symm ≫ gg ≫ eqToHom hBaseEq13) :
    IsPullback newFst sndMap f' rightLeg := by
  subst hPullbackEq
  subst ex
  subst hRightEq5
  subst hBaseEq13
  subst h1
  subst h2
  subst h3
  subst h4
  simpa using h

private theorem isPullback_of_eqs_and_isos {srcPullback srcLeft srcRight srcBase dstPullback dstLeft dstRight dstBase : Scheme.{u}}
    {fst : srcPullback ⟶ srcLeft} {snd : srcPullback ⟶ srcRight} {f : srcLeft ⟶ srcBase} {gg : srcRight ⟶ srcBase}
    (h : IsPullback fst snd f gg)
    (hPullbackEq : dstPullback = srcPullback) (ex : srcLeft = dstLeft) (hRightEq5 : srcRight ≅ dstRight) (hBaseEq13 : srcBase ≅ dstBase)
    {newFst : dstPullback ⟶ dstLeft} {sndMap : dstPullback ⟶ dstRight} {f' : dstLeft ⟶ dstBase} {rightLeg : dstRight ⟶ dstBase}
    (h1 : newFst = eqToHom hPullbackEq ≫ fst ≫ eqToHom ex)
    (h2 : sndMap = eqToHom hPullbackEq ≫ snd ≫ hRightEq5.hom)
    (h3 : f' = eqToHom ex.symm ≫ f ≫ hBaseEq13.hom)
    (h4 : rightLeg = hRightEq5.inv ≫ gg ≫ hBaseEq13.hom) :
    IsPullback newFst sndMap f' rightLeg := by
  subst hPullbackEq
  subst ex
  subst h1
  subst h2
  subst h3
  subst h4
  refine isPullback_of_isos h (Iso.refl _) (Iso.refl _) hRightEq5 hBaseEq13 ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

private theorem eqToHom_conj_collapse {A B source2 SchemeD target9 SchemeF C finalTarget : Scheme.{u}} (f : source2 ⟶ target9)
    (a1 : A = B) (a2 : B = SchemeD) (e1 : SchemeD = source2) (e2 : target9 = SchemeF) (hPrevEq : SchemeF = C) (hLastEq6 : C = finalTarget)
    (c1 : A = source2) (c2 : target9 = finalTarget) :
    eqToHom a1 ≫ eqToHom a2 ≫ (eqToHom e1 ≫ f ≫ eqToHom e2) ≫ eqToHom hPrevEq ≫ eqToHom hLastEq6
      = eqToHom c1 ≫ f ≫ eqToHom c2 := by
  subst a1
  subst a2
  subst e1
  subst e2
  subst hPrevEq
  subst hLastEq6
  simp

private theorem eqToHom_conj_iso_square {P Q source2 target9 S1 altTarget : Scheme.{u}}
    (tm : source2 ⟶ target9) (isoLeft : S1 ≅ source2) (isoRight : altTarget ≅ target9) (u : S1 ⟶ altTarget)
    (hz : u ≫ isoRight.hom = isoLeft.hom ≫ tm)
    (c1 : source2 = P) (c2 : target9 = Q) (lhs : P ⟶ Q)
    (hl : lhs = eqToHom c1.symm ≫ tm ≫ eqToHom c2) :
    lhs = (isoLeft ≪≫ eqToIso c1).inv ≫ u ≫ (isoRight ≪≫ eqToIso c2).hom := by
  subst c1
  subst c2
  subst hl
  simp only [Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rw [hz]
  simp

private theorem pullbackData_isPullback_step {Y' Y : Scheme.{u}} {gg : Y' ⟶ Y} {d' : BlowupSequenceData Y'}
    {d : BlowupSequenceData Y} (E : SequencePullbackData gg d'.toBlowupSequence d.toBlowupSequence) (i : ℕ)
    (hi : i < d'.toBlowupSequence.length) (h1 : i + 1 ≤ d'.toBlowupSequence.length) (h2 : i ≤ d'.toBlowupSequence.length) :
    IsPullback ((E.comp (i + 1) h1 : d'.obj (i + 1) ⟶ d.obj (i + 1))) (d'.map i) (d.map i)
      ((E.comp i h2 : d'.obj i ⟶ d.obj i)) := by
  rw [← toBlowupSequence_stepMap d' i, ← toBlowupSequence_stepMap d i]
  exact E.pullback i hi

private theorem pullbackData_isPullback_zero {Y' Y : Scheme.{u}} {gg : Y' ⟶ Y} {d' : BlowupSequenceData Y'}
    {d : BlowupSequenceData Y} (E : SequencePullbackData gg d'.toBlowupSequence d.toBlowupSequence)
    (hi : 0 < d'.toBlowupSequence.length) (h1 : 1 ≤ d'.toBlowupSequence.length) (h2 : 0 ≤ d'.toBlowupSequence.length) :
    IsPullback ((E.comp 1 h1 : d'.obj 1 ⟶ d.obj 1)) (d'.map 0) (d.map 0)
      ((E.comp 0 h2 : d'.obj 0 ⟶ d.obj 0)) :=
  pullbackData_isPullback_step E 0 hi h1 h2

private theorem map_eqToHom_congr_index {Y : Scheme.{u}} (d : BlowupSequenceData Y) {a b : ℕ} (hab : a = b)
    {A B : Scheme.{u}} (e1 : A = d.obj (a + 1)) (e2 : d.obj a = B)
    (f1 : A = d.obj (b + 1)) (f2 : d.obj b = B) :
    eqToHom e1 ≫ d.map a ≫ eqToHom e2 = eqToHom f1 ≫ d.map b ≫ eqToHom f2 := by
  subst hab
  rfl

private theorem comp_eqToHom_congr_index {X' X : Scheme.{u}} {g : X' ⟶ X} {u : BlowupSequence2 X'}
    {v : BlowupSequence2 X} (D : SequencePullbackData g u v) {a b : ℕ} (hab : a = b)
    (ha : a ≤ u.length) (hb : b ≤ u.length)
    {A A2 hMonoParams B : Scheme.{u}} (e1 : A = A2) (e2 : A2 = u.obj2 a) (hObjEq4 : v.obj2 a = hMonoParams) (hEqTarget : hMonoParams = B)
    (f1 : A = u.obj2 b) (f2 : v.obj2 b = B) :
    eqToHom e1 ≫ eqToHom e2 ≫ D.comp a ha ≫ eqToHom hObjEq4 ≫ eqToHom hEqTarget
      = eqToHom f1 ≫ D.comp b hb ≫ eqToHom f2 := by
  subst hab
  subst e1
  subst e2
  subst hObjEq4
  subst hEqTarget
  simp

private theorem appendObjIsoSecond_inv_of_pos {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (i j : ℕ) (hi : 0 < i) (h : j = s.length + i) :
    (s.appendObjIsoSecond t i j h).inv = eqToHom (append_obj_of_eq_add_pos s t hi h).symm := by
  unfold appendObjIsoSecond
  rw [dif_pos hi, eqToIso.inv]

private theorem append_map_at_length2 {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (j : ℕ) (hj : j = s.length)
    (f1 : (s.append4 t).obj (j + 1) = t.obj 1) (f2 : s.obj s.length = (s.append4 t).obj j) :
    (s.append4 t).map j = eqToHom f1 ≫ t.map 0 ≫ t.isoZero.hom ≫ eqToHom f2 := by
  subst hj
  exact append_map_at_length s t

private theorem comp_eq_of_eq_of_eq {A B C : Scheme.{u}} {u : A ⟶ B} {p p' : B ⟶ C}
    {q q' : A ⟶ C} (h : u ≫ p = q) (hp : p = p') (hq : q = q') : u ≫ p' = q' := by
  subst hp
  subst hq
  exact h

private theorem comp_at_length_eq_finalMap {X' X : Scheme.{u}} {g : X' ⟶ X} {u : BlowupSequence2 X'}
    {v : BlowupSequence2 X} (D : SequencePullbackData g u v) (a : ℕ) (ha : a ≤ u.length)
    (h : a = u.length) :
    D.comp a ha = eqToHom (congrArg u.obj2 h) ≫ D.finalMap ≫
      eqToHom (congrArg v.obj2 (h.trans D.length_eq)).symm := by
  subst h
  rw [SequencePullbackData.finalMap_def]
  simp

private theorem appendPullbackComp_of_le {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (s' : BlowupSequenceData X')
    (t' : BlowupSequenceData (s'.obj s'.length))
    (D : SequencePullbackData g s'.toBlowupSequence s.toBlowupSequence)
    (D' : SequencePullbackData D.finalMap t'.toBlowupSequence t.toBlowupSequence)
    (i : ℕ) (hi : i ≤ (s'.append4 t').length) (h : i ≤ s'.length) (h2 : i ≤ s.length)
    (h3 : i ≤ s'.toBlowupSequence.length) :
    appendPullbackComp g s t s' t' D D' i hi =
      eqToHom (append_obj_of_le s' t' h) ≫ eqToHom (toBlowupSequence_modelOver s' i).symm ≫
        D.comp i h3 ≫ eqToHom (toBlowupSequence_modelOver s i) ≫ eqToHom (append_obj_of_le s t h2).symm := by
  unfold appendPullbackComp
  exact dif_pos h

private theorem appendPullbackComp_of_gt {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (s' : BlowupSequenceData X')
    (t' : BlowupSequenceData (s'.obj s'.length))
    (D : SequencePullbackData g s'.toBlowupSequence s.toBlowupSequence)
    (D' : SequencePullbackData D.finalMap t'.toBlowupSequence t.toBlowupSequence)
    (i a : ℕ) (hi : i ≤ (s'.append4 t').length) (h : ¬ i ≤ s'.length)
    (ha : i - s'.length = a) (hiEq5 : i = s'.length + a) (pf2 : a ≤ t'.toBlowupSequence.length)
    (hiEq : i = s.length + a) :
    appendPullbackComp g s t s' t' D D' i hi =
      (s'.appendObjIsoSecond t' a i hiEq5).hom ≫ eqToHom (toBlowupSequence_modelOver t' a).symm ≫
        D'.comp a pf2 ≫ eqToHom (toBlowupSequence_modelOver t a) ≫ (s.appendObjIsoSecond t a i hiEq).inv := by
  subst ha
  unfold appendPullbackComp
  exact dif_neg h

private theorem appendPullbackComp_isPullback {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (s' : BlowupSequenceData X')
    (t' : BlowupSequenceData (s'.obj s'.length))
    (D : SequencePullbackData g s'.toBlowupSequence s.toBlowupSequence)
    (D' : SequencePullbackData D.finalMap t'.toBlowupSequence t.toBlowupSequence)
    (i : ℕ) (hi : i < (s'.append4 t').length) :
    IsPullback (appendPullbackComp g s t s' t' D D' (i + 1) hi) ((s'.append4 t').map i)
      ((s.append4 t).map i) (appendPullbackComp g s t s' t' D D' i hi.le) := by
  have hlen : s'.length = s.length :=
    (toBlowupSequence_length s').symm.trans (D.length_eq.trans (toBlowupSequence_length s))
  have hLengthEq : t'.length = t.length :=
    (toBlowupSequence_length t').symm.trans (D'.length_eq.trans (toBlowupSequence_length t))
  have hsLength : s'.toBlowupSequence.length = s'.length := toBlowupSequence_length s'
  have htLength : t'.toBlowupSequence.length = t'.length := toBlowupSequence_length t'
  have hlt : i < s'.length + t'.length := hi
  rcases lt_trichotomy i s'.length with hc | hc | hc
  · have hiS : i < s.length := by omega
    have hSuccLe2 : i + 1 ≤ s'.length := hc
    have hSuccLe : i + 1 ≤ s.length := by omega
    have hiLe : i ≤ s'.length := hc.le
    have hiLeS : i ≤ s.length := by omega
    have hSuccLeSP : i + 1 ≤ s'.toBlowupSequence.length := by omega
    have hiLeSP : i ≤ s'.toBlowupSequence.length := by omega
    have hlt' : i < s'.toBlowupSequence.length := by omega
    have hpb := pullbackData_isPullback_step            D i hlt' hSuccLeSP hiLeSP
    refine isPullback_of_eqs                 hpb (append_obj_of_le s' t' hSuccLe2)
      (append_obj_of_le s t hSuccLe).symm   (append_obj_of_le s' t' hiLe).symm
      (append_obj_of_le s t hiLeS).symm   ?_ ?_ ?_ ?_
    · rw [appendPullbackComp_of_le g s t s'         t' D D' (i + 1) hi hSuccLe2 hSuccLe hSuccLeSP]
      exact comp_eqToHom_congr_index D (rfl         : i + 1 = i + 1) hSuccLeSP hSuccLeSP _ _ _ _ _ _
    · exact append_map_of_lt s' t' hc
    · exact append_map_of_lt s t hiS
    · rw [appendPullbackComp_of_le g s t s'         t' D D' i hi.le hiLe hiLeS hiLeSP]
      exact comp_eqToHom_congr_index D (rfl         : i = i) hiLeSP hiLeSP _ _ _ _ _ _
  · have htPos : 0 < t'.length := by omega
    have hNotSuccLe : ¬ (i + 1 ≤ s'.length) := by omega
    have hSubEqOne : i + 1 - s'.length = 1 := by omega
    have expansion_slice_of_sigma : i + 1 = s'.length + 1 := by omega
    have exists_degree_bound2 : i + 1 = s.length + 1 := by omega
    have hOneLe17 : (1 : ℕ) ≤ t'.toBlowupSequence.length := by omega
    have hZeroLe : (0 : ℕ) ≤ t'.toBlowupSequence.length := Nat.zero_le _
    have hLenPos : (0 : ℕ) < t'.toBlowupSequence.length := by omega
    have hiLeSeq : i ≤ s'.toBlowupSequence.length := by omega
    have hiLeS1 : i ≤ s.length := by   omega
    have hpb := pullbackData_isPullback_zero                 D' hLenPos hOneLe17 hZeroLe
    have hIsoHomEq : t.toBlowupSequence.isoZero.hom = t.isoZero.hom :=
      congrArg (fun e : t.toBlowupSequence.obj2 0 ≅ s.obj s.length => e.hom) (toBlowupSequence_isoZero t)
    have hIsoZero : t'.toBlowupSequence.isoZero.hom = t'.isoZero.hom :=
      congrArg (fun e : t'.toBlowupSequence.obj2 0 ≅ s'.obj s'.length => e.hom) (toBlowupSequence_isoZero t')
    have hz : D'.comp 0 hZeroLe ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.finalMap :=
      comp_eq_of_eq_of_eq D'.comp_zero              hIsoHomEq (congrArg (fun x => x ≫ D.finalMap) hIsoZero)
    have hcomp : D.comp i hiLeSeq
        = eqToHom (congrArg s'.toBlowupSequence.obj2 (hc.trans hsLength.symm)) ≫ D.finalMap ≫
          eqToHom (congrArg s.toBlowupSequence.obj2 ((hc.trans hsLength.symm).trans D.length_eq)).symm :=
      comp_at_length_eq_finalMap D i hiLeSeq               (hc.trans hsLength.symm)
    refine isPullback_of_eqs_and_isos                      hpb
      (append_obj_of_eq_add_pos s' t' Nat.one_pos        expansion_slice_of_sigma)
      (append_obj_of_eq_add_pos s t Nat.one_pos          exists_degree_bound2).symm
      (t'.isoZero ≪≫ eqToIso (append_obj_of_eq_length   s' t' hc).symm)
      (t.isoZero ≪≫ eqToIso (append_obj_of_eq_length    s t (hc.trans hlen)).symm) ?_ ?_ ?_ ?_
    · rw [appendPullbackComp_of_gt g s t                 s' t' D D' (i + 1) 1 hi hNotSuccLe hSubEqOne expansion_slice_of_sigma hOneLe17 exists_degree_bound2,
        appendObjIsoSecond_hom_of_pos s'                      t' 1 (i + 1) Nat.one_pos expansion_slice_of_sigma,
        appendObjIsoSecond_inv_of_pos s                       t 1 (i + 1) Nat.one_pos exists_degree_bound2]
      exact comp_eqToHom_congr_index D' (rfl             : (1 : ℕ) = 1) hOneLe17 hOneLe17 _ _ _ _ _ _
    · rw [Iso.trans_hom, eqToIso.hom]
      exact append_map_at_length2 s'                  t' i hc _ _
    · rw [Iso.trans_hom, eqToIso.hom]
      exact append_map_at_length2 s                   t i (hc.trans hlen) _ _
    · have hl : appendPullbackComp g s t s'        t' D D' i hi.le =
          eqToHom (append_obj_of_eq_length              s' t' hc) ≫ D.finalMap ≫
            eqToHom (append_obj_of_eq_length            s t (hc.trans hlen)).symm := by
        rw [appendPullbackComp_of_le g s t s'            t' D D' i hi.le hc.le hiLeS1 hiLeSeq, hcomp]
        exact eqToHom_conj_collapse D.finalMap         _ _ _ _ _ _ _ _
      exact eqToHom_conj_iso_square D.finalMap           t'.isoZero t.isoZero (D'.comp 0 hZeroLe) hz
        (append_obj_of_eq_length s' t'                  hc).symm (append_obj_of_eq_length s t (hc.trans hlen)).symm _ hl
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, i = s'.length + (a + 1) := ⟨i - s'.length - 1, by omega⟩
    have hLtSum : s'.length < s'.length + (a + 1) := by omega
    have hLenLt : s.length < s'.length + (a + 1) := by omega
    have hNotLe : ¬ (s'.length + (a + 1) ≤ s'.length) := by omega
    have hne1 : ¬ (s'.length + (a + 1) + 1 ≤ s'.length) := by omega
    have hA : s'.length + (a + 1) - s'.length = a + 1 := by omega
    have hA2 : s'.length + (a + 1) + 1 - s'.length = a + 1 + 1 := by omega
    have hB : s'.length + (a + 1) - s.length = a + 1 := by omega
    have hLenRfl : s'.length + (a + 1) = s'.length + (a + 1) := rfl
    have hLenSucc : s'.length + (a + 1) + 1 = s'.length + (a + 1 + 1) := by omega
    have hLenTrans : s'.length + (a + 1) = s.length + (a + 1) := by omega
    have hLenSuccEq : s'.length + (a + 1) + 1 = s.length + (a + 1 + 1) := by omega
    have pfT : a + 1 ≤ t'.toBlowupSequence.length := by omega
    have hA2Le : a + 1 + 1 ≤ t'.toBlowupSequence.length := by omega
    have halt : a + 1 < t'.toBlowupSequence.length := by omega
    have hpb := pullbackData_isPullback_step D' (a + 1) halt hA2Le pfT
    refine isPullback_of_eqs hpb
      (append_obj_of_eq_add_pos s' t' (Nat.succ_pos (a + 1)) hLenSucc)
      (append_obj_of_eq_add_pos s t (Nat.succ_pos (a + 1)) hLenSuccEq).symm
      (append_obj_of_eq_add_pos s' t' (Nat.succ_pos a) hLenRfl).symm
      (append_obj_of_eq_add_pos s t (Nat.succ_pos a) hLenTrans).symm ?_ ?_ ?_ ?_
    · rw [appendPullbackComp_of_gt g s t s' t' D D' (s'.length + (a + 1) + 1) (a + 1 + 1) hi hne1
          hA2 hLenSucc hA2Le hLenSuccEq,
        appendObjIsoSecond_hom_of_pos s' t' (a + 1 + 1) (s'.length + (a + 1) + 1)
          (Nat.succ_pos (a + 1)) hLenSucc,
        appendObjIsoSecond_inv_of_pos s t (a + 1 + 1) (s'.length + (a + 1) + 1)
          (Nat.succ_pos (a + 1)) hLenSuccEq]
      exact comp_eqToHom_congr_index D' (rfl : a + 1 + 1 = a + 1 + 1) hA2Le hA2Le _ _ _ _ _ _
    · rw [append_map_of_gt s' t' hLtSum]
      exact map_eqToHom_congr_index t' hA _ _ _ _
    · rw [append_map_of_gt s t hLenLt]
      exact map_eqToHom_congr_index t hB _ _ _ _
    · rw [appendPullbackComp_of_gt g s t s' t' D D' (s'.length + (a + 1)) (a + 1) hi.le hNotLe hA hLenRfl
          pfT hLenTrans,
        appendObjIsoSecond_hom_of_pos s' t' (a + 1) (s'.length + (a + 1)) (Nat.succ_pos a) hLenRfl,
        appendObjIsoSecond_inv_of_pos s t (a + 1) (s'.length + (a + 1)) (Nat.succ_pos a) hLenTrans]
      exact comp_eqToHom_congr_index D' (rfl : a + 1 = a + 1) pfT pfT _ _ _ _ _ _

private theorem eqToHom_collapse_ends {A A₁ A₂ B₂ B₁ B : Scheme.{u}}
    (a1 : A = A₁) (a2 : A₁ = A₂) (hPrevEq : B₂ = B₁) (hLastEq6 : B₁ = B)
    (a : A = A₂) (b : B₂ = B) (c : A₂ ⟶ B₂) :
    eqToHom a1 ≫ eqToHom a2 ≫ c ≫ eqToHom hPrevEq ≫ eqToHom hLastEq6 =
      eqToHom a ≫ c ≫ eqToHom b := by
  subst a1
  subst a2
  subst hPrevEq
  subst hLastEq6
  simp

private theorem eqToHom_collapse_split {A A₁ A₂ B₂ B₃ B₁ B : Scheme.{u}}
    (a1 : A = A₁) (a2 : A₁ = A₂) (hPrevEq : B₂ = B₁) (hLastEq6 : B₁ = B)
    (a : A = A₂) (hMidEq : B₂ = B₃) (hTailEq2 : B₃ = B) (c : A₂ ⟶ B₂) :
    eqToHom a1 ≫ eqToHom a2 ≫ c ≫ eqToHom hPrevEq ≫ eqToHom hLastEq6 =
      eqToHom a ≫ (c ≫ eqToHom hMidEq) ≫ eqToHom hTailEq2 := by
  subst a1
  subst a2
  subst hPrevEq
  subst hLastEq6
  subst hMidEq
  simp

private theorem comap_eqToHom_conj {A A₁ B B₁ : Scheme.{u}} (e1 : A = A₁) (e2 : B = B₁)
    (c : A₁ ⟶ B₁) (f : A ⟶ B) (hf : f = eqToHom e1 ≫ c ≫ eqToHom e2.symm)
    (J : A₁.IdealSheafData) (K : B₁.IdealSheafData) (hIndexJ : J = K.comap c) :
    J.comap (eqToHom e1) = (K.comap (eqToHom e2)).comap f := by
  subst hf
  subst hIndexJ
  subst e1
  subst e2
  simp

private theorem comap_iso_conj {A A₁ B B₁ : Scheme.{u}} (u : A ⟶ A₁) (β : B ≅ B₁)
    (c : A₁ ⟶ B₁) (J : A₁.IdealSheafData) (K : B₁.IdealSheafData) (hIndexJ : J = K.comap c)
    (p1 : A₁ = A₁) (p2 : B₁ = B₁) :
    J.comap u = (K.comap β.hom).comap (u ≫ eqToHom p1 ≫ c ≫ eqToHom p2 ≫ β.inv) := by
  subst hIndexJ
  have hb : u ≫ eqToHom p1 ≫ c ≫ eqToHom p2 ≫ β.inv = u ≫ c ≫ β.inv := by simp
  have hb2 : (u ≫ c ≫ β.inv) ≫ β.hom = u ≫ c := by simp
  rw [hb, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hb2]

private theorem comap_square_iso {P Q A B : Scheme.{u}} (u : P ⟶ Q)
    (α : P ≅ A) (β : Q ≅ B) (G : A ⟶ B)
    (hz : u ≫ β.hom = α.hom ≫ G)
    (J : P.IdealSheafData) (K : Q.IdealSheafData) (hIndexJ : J = K.comap u) :
    J.comap α.inv = (K.comap β.inv).comap G := by
  have h1 : α.inv ≫ u ≫ β.hom = G := by
    rw [hz, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hInvComm : α.inv ≫ u = G ≫ β.inv := by
    rw [← h1, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  subst hIndexJ
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hInvComm]

private theorem append_center_at_length2 {X : Scheme.{u}} (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (j : ℕ) (hj : j = s.length) :
    (s.append4 t).center j =
      ((t.center 0).comap t.isoZero.inv).comap (eqToHom (append_obj_of_eq_length s t hj)) := by
  subst hj
  exact append_center_at_length s t

private theorem appendPullbackComp_eq_dite {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (s' : BlowupSequenceData X')
    (t' : BlowupSequenceData (s'.obj s'.length))
    (D : SequencePullbackData g s'.toBlowupSequence s.toBlowupSequence)
    (D' : SequencePullbackData D.finalMap t'.toBlowupSequence t.toBlowupSequence)
    (i : ℕ) (hi : i ≤ (s'.append4 t').length)
    (hlen : s'.length = s.length) (hiLeTotal : i ≤ s'.length + t'.length) :
    appendPullbackComp g s t s' t' D D' i hi =
      (if h : i ≤ s'.length then
        eqToHom (append_obj_of_le s' t' h) ≫ eqToHom (toBlowupSequence_modelOver s' i).symm ≫
          D.comp i (h.trans_eq (toBlowupSequence_length s').symm) ≫ eqToHom (toBlowupSequence_modelOver s i) ≫
            eqToHom (append_obj_of_le s t (show i ≤ s.length by omega)).symm
      else
        (s'.appendObjIsoSecond t' (i - s'.length) i (by omega)).hom ≫
          eqToHom (toBlowupSequence_modelOver t' (i - s'.length)).symm ≫
            D'.comp (i - s'.length)
                ((show i - s'.length ≤ t'.length by omega).trans_eq (toBlowupSequence_length t').symm) ≫
              eqToHom (toBlowupSequence_modelOver t (i - s'.length)) ≫
                (s.appendObjIsoSecond t (i - s'.length) i (by omega)).inv) :=
  rfl

private theorem appendPullbackComp_center {X' X : Scheme.{u}} (g : X' ⟶ X) (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (s' : BlowupSequenceData X')
    (t' : BlowupSequenceData (s'.obj s'.length))
    (D : SequencePullbackData g s'.toBlowupSequence s.toBlowupSequence)
    (D' : SequencePullbackData D.finalMap t'.toBlowupSequence t.toBlowupSequence)
    (i : ℕ) (hi : i < (s'.append4 t').length) :
    (s'.append4 t').center i =
      ((s.append4 t).center i).comap (appendPullbackComp g s t s' t' D D' i hi.le) := by
  have hlen : s'.length = s.length :=
    (toBlowupSequence_length s').symm.trans (D.length_eq.trans (toBlowupSequence_length s))
  have hilt : i < s'.length + t'.length := hi
  rw [appendPullbackComp_eq_dite g s t s' t' D D' i hi.le hlen hilt.le]
  by_cases h : i ≤ s'.length
  · rw [dif_pos h]
    rcases h.lt_or_eq with hlt | heq
    · have hs : i < s.length := hlt.trans_eq hlen
      have hlt' : i < s'.toBlowupSequence.length := hlt.trans_eq (toBlowupSequence_length s').symm
      have hIndexJ : s'.center i = (s.center i).comap (D.comp i hlt'.le) :=
        (toBlowupSequence_center s' i).symm.trans
          ((D.center_eq i hlt').trans
            (congrArg (fun I : (s.toBlowupSequence.obj2 i).IdealSheafData => I.comap (D.comp i hlt'.le))
              (toBlowupSequence_center s i)))
      rw [append_center_of_lt s' t' hlt, append_center_of_lt s t hs]
      refine comap_eqToHom_conj (append_obj_of_le s' t' hlt.le)
        (append_obj_of_le s t hs.le) (D.comp i hlt'.le) _ ?_ _ _ hIndexJ
      exact eqToHom_collapse_ends _ _ _ _ _ _ _
    · subst heq
      have h0 : (0 : ℕ) < t'.toBlowupSequence.length := by
        rw [toBlowupSequence_length]
        omega
      have hIsoHomEq2 : t.toBlowupSequence.isoZero.hom = t.isoZero.hom :=
        congrArg (fun e : t.toBlowupSequence.obj2 0 ≅ s.obj s.length => e.hom) (toBlowupSequence_isoZero t)
      have hz2 : t'.toBlowupSequence.isoZero.hom = t'.isoZero.hom :=
        congrArg (fun e : t'.toBlowupSequence.obj2 0 ≅ s'.obj s'.length => e.hom) (toBlowupSequence_isoZero t')
      have hz : D'.comp 0 h0.le ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.finalMap := by
        rw [← hIsoHomEq2, ← hz2]
        exact D'.comp_zero
      have hc0 : t'.center 0 = (t.center 0).comap (D'.comp 0 h0.le) :=
        (toBlowupSequence_center t' 0).symm.trans
          ((D'.center_eq 0 h0).trans
            (congrArg (fun I : (t.toBlowupSequence.obj2 0).IdealSheafData => I.comap (D'.comp 0 h0.le))
              (toBlowupSequence_center t 0)))
      obtain ⟨u, hzu, hcu⟩ : ∃ u : t'.obj 0 ⟶ t.obj 0,
          u ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.finalMap ∧
            t'.center 0 = (t.center 0).comap u :=
        ⟨D'.comp 0 h0.le, hz, hc0⟩
      have hIndexJ : (t'.center 0).comap t'.isoZero.inv =
          ((t.center 0).comap t.isoZero.inv).comap D.finalMap :=
        comap_square_iso u t'.isoZero t.isoZero D.finalMap hzu (t'.center 0)
          (t.center 0) hcu
      rw [append_center_at_length2 s' t' s'.length rfl,
        append_center_at_length2 s t s'.length hlen]
      refine comap_eqToHom_conj (append_obj_of_eq_length s' t' rfl)
        (append_obj_of_eq_length s t hlen) D.finalMap _ ?_ _ _ hIndexJ
      rw [SequencePullbackData.finalMap_def]
      exact eqToHom_collapse_split _ _ _ _ _ _ _ _
  · rw [dif_neg h]
    have hiSplit : i = s'.length + (i - s'.length) := by omega
    have hiSplitS : i = s.length + (i - s'.length) := by omega
    have hk : i - s'.length < t'.toBlowupSequence.length := by
      rw [toBlowupSequence_length]
      omega
    have hIndexJ : t'.center (i - s'.length) =
        (t.center (i - s'.length)).comap (D'.comp (i - s'.length) hk.le) :=
      (toBlowupSequence_center t' (i - s'.length)).symm.trans
        ((D'.center_eq (i - s'.length) hk).trans
          (congrArg
            (fun I : (t.toBlowupSequence.obj2 (i - s'.length)).IdealSheafData =>
              I.comap (D'.comp (i - s'.length) hk.le))
            (toBlowupSequence_center t (i - s'.length))))
    rw [append_center_eq_comap s' t' (i - s'.length) i hiSplit,
      append_center_eq_comap s t (i - s'.length) i hiSplitS]
    exact comap_iso_conj (s'.appendObjIsoSecond t' (i - s'.length) i hiSplit).hom
      (s.appendObjIsoSecond t (i - s'.length) i hiSplitS) (D'.comp (i - s'.length) hk.le)
      (t'.center (i - s'.length)) (t.center (i - s'.length)) hIndexJ
      (toBlowupSequence_modelOver t' (i - s'.length)).symm (toBlowupSequence_modelOver t (i - s'.length))

end BlowupSequenceData

namespace SequencePullbackData

def append4 {X' X : Scheme.{u}} {g : X' ⟶ X} (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (s' : BlowupSequenceData X')
    (t' : BlowupSequenceData (s'.obj s'.length))
    (D : SequencePullbackData g s'.toBlowupSequence s.toBlowupSequence)
    (D' : SequencePullbackData D.finalMap t'.toBlowupSequence t.toBlowupSequence) :
    SequencePullbackData g (s'.append4 t').toBlowupSequence (s.append4 t).toBlowupSequence :=
  BlowupSequenceData.pullbackDataOfLevels g (s'.append4 t') (s.append4 t)
    (BlowupSequenceData.append_length_eq_of_pullback g s t s' t' D D')
    (BlowupSequenceData.appendPullbackComp g s t s' t' D D')
    (BlowupSequenceData.appendPullbackComp_zero g s t s' t' D D')
    (BlowupSequenceData.appendPullbackComp_isPullback g s t s' t' D D')
    (BlowupSequenceData.appendPullbackComp_center g s t s' t' D D')

end SequencePullbackData

theorem append_is_sequence_pullback {X' X : Scheme.{u}} {g : X' ⟶ X} (s : BlowupSequenceData X)
    (t : BlowupSequenceData (s.obj s.length)) (s' : BlowupSequenceData X')
    (t' : BlowupSequenceData (s'.obj s'.length))
    (D : SequencePullbackData g s'.toBlowupSequence s.toBlowupSequence)
    (D' : SequencePullbackData D.finalMap t'.toBlowupSequence t.toBlowupSequence) :
    IsSequencePullback g (s'.append4 t').toBlowupSequence (s.append4 t).toBlowupSequence :=
  (SequencePullbackData.append4 s t s' t' D D').is_sequence_pullback

theorem trivialMarked_data_eq_empty {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (trivialMarkedData p I m E).toBlowupSequenceData = BlowupSequenceData.empty X :=
  trivialMarkedData_toBlowupSequenceData p I m E

namespace MarkedBlowupSequenceData

theorem trivialMarked_append_is_sequence_iso {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (t : MarkedBlowupSequenceData
      ((trivialMarkedData p I m E).proj (trivialMarkedData p I m E).toBlowupSequenceData.length ≫ p)
      ((trivialMarkedData p I m E).ideal (trivialMarkedData p I m E).toBlowupSequenceData.length) m
      ((trivialMarkedData p I m E).boundary (trivialMarkedData p I m E).toBlowupSequenceData.length))
    (hinv : IsoTransportAxioms.{u}) :
    ((trivialMarkedData p I m E).append4 t hinv).toPrincipalization2.toBlowupSequence2.IsSequenceIso
      t.toPrincipalization2.toBlowupSequence2 := by
  have h0 : (trivialMarkedData p I m E).toBlowupSequenceData.length = 0 :=
    trivialMarkedData_length p I m E
  have hpf : ∀ i : ℕ, i = (trivialMarkedData p I m E).toBlowupSequenceData.length + i := by
    intro i
    omega
  have hlen : ((trivialMarkedData p I m E).append4 t hinv).toBlowupSequenceData.length
      = t.toBlowupSequenceData.length := by
    have h1 : ((trivialMarkedData p I m E).append4 t hinv).toBlowupSequenceData.length
        = (trivialMarkedData p I m E).toBlowupSequenceData.length + t.toBlowupSequenceData.length :=
      MarkedBlowupSequenceData.append_length _ _ hinv
    omega
  have hResidualZero : ((trivialMarkedData p I m E).toBlowupSequenceData.appendObjIsoSecond t.toBlowupSequenceData 0 0
        (hpf 0)).hom ≫ t.toBlowupSequenceData.isoZero.hom
      = eqToHom (BlowupSequenceData.append_obj_of_eq_length (trivialMarkedData p I m E).toBlowupSequenceData
          t.toBlowupSequenceData h0.symm) := by
    rw [BlowupSequenceData.appendObjIsoSecond_hom_zero, Category.assoc, Iso.inv_hom_id]
    exact Category.comp_id _
  refine BlowupSequenceData.is_sequence_iso_of_level_isos
    ((trivialMarkedData p I m E).append4 t hinv).toBlowupSequenceData t.toBlowupSequenceData hlen
    (fun i _ => (trivialMarkedData p I m E).toBlowupSequenceData.appendObjIsoSecond t.toBlowupSequenceData i i
      (hpf i)) ?_ ?_ ?_
  · exact hResidualZero.trans (Category.comp_id _).symm
  · intro i _
    exact (BlowupSequenceData.append_map_comp_iso (trivialMarkedData p I m E).toBlowupSequenceData t.toBlowupSequenceData
      i i (hpf i)).symm
  · intro i _
    exact (BlowupSequenceData.append_center_eq_comap (trivialMarkedData p I m E).toBlowupSequenceData
      t.toBlowupSequenceData i i (hpf i)).symm

theorem append_empty_is_sequence_iso {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : MarkedBlowupSequenceData p I m E)
    (T : MarkedBlowupSequenceData (S.proj S.toBlowupSequenceData.length ≫ p) (S.ideal S.toBlowupSequenceData.length) m
      (S.boundary S.toBlowupSequenceData.length))
    (hinv : IsoTransportAxioms.{u}) (h : T.toBlowupSequenceData.length = 0) :
    ((S.append4 T hinv).toPrincipalization2.toBlowupSequence2).IsSequenceIso S.toPrincipalization2.toBlowupSequence2 := by
  have hlen : (S.toBlowupSequenceData.append4 T.toBlowupSequenceData).length = S.toBlowupSequenceData.length := by
    rw [BlowupSequenceData.append_length, h, Nat.add_zero]
  have key : (S.toBlowupSequenceData.append4 T.toBlowupSequenceData).toBlowupSequence.IsSequenceIso S.toBlowupSequenceData.toBlowupSequence := by
    refine BlowupSequenceData.is_sequence_iso_of_level_isos (S.toBlowupSequenceData.append4 T.toBlowupSequenceData) S.toBlowupSequenceData
      hlen
      (fun i hi => eqToIso (BlowupSequenceData.append_obj_of_le S.toBlowupSequenceData T.toBlowupSequenceData
        (hi.trans_eq hlen))) ?_ ?_ ?_
    · simp only [eqToIso.hom]
      rw [BlowupSequenceData.append_isoZero_hom]
    · intro i hi
      have hilt : i < S.toBlowupSequenceData.length := lt_of_lt_of_eq hi hlen
      simp only [eqToIso.hom]
      rw [BlowupSequenceData.append_map_of_lt S.toBlowupSequenceData T.toBlowupSequenceData hilt]
      simp
    · intro i hi
      have hilt : i < S.toBlowupSequenceData.length := lt_of_lt_of_eq hi hlen
      simp only [eqToIso.hom]
      rw [BlowupSequenceData.append_center_of_lt S.toBlowupSequenceData T.toBlowupSequenceData hilt]
  have e1 : (S.append4 T hinv).toPrincipalization2.toBlowupSequence2
      = (S.toBlowupSequenceData.append4 T.toBlowupSequenceData).toBlowupSequence :=
    MarkedBlowupSequenceData.toPrincipalization_tower (S.append4 T hinv)
  have e2 : S.toPrincipalization2.toBlowupSequence2 = S.toBlowupSequenceData.toBlowupSequence :=
    MarkedBlowupSequenceData.toPrincipalization_tower S
  rw [e1, e2]
  exact key

theorem append_is_sequence_pullback {k : Type u} [Field k] {X' X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} (g : X' ⟶ X)
    (S : MarkedBlowupSequenceData p I m E)
    (T : MarkedBlowupSequenceData (S.proj S.toBlowupSequenceData.length ≫ p) (S.ideal S.toBlowupSequenceData.length) m
      (S.boundary S.toBlowupSequenceData.length))
    (S' : MarkedBlowupSequenceData p' I' m E')
    (T' : MarkedBlowupSequenceData (S'.proj S'.toBlowupSequenceData.length ≫ p')
      (S'.ideal S'.toBlowupSequenceData.length) m (S'.boundary S'.toBlowupSequenceData.length))
    (hinv : IsoTransportAxioms.{u})
    (D : SequencePullbackData g S'.toPrincipalization2.toBlowupSequence2 S.toPrincipalization2.toBlowupSequence2)
    (D' : SequencePullbackData D.finalMap T'.toPrincipalization2.toBlowupSequence2 T.toPrincipalization2.toBlowupSequence2) :
    IsSequencePullback g ((S'.append4 T' hinv).toPrincipalization2.toBlowupSequence2)
      ((S.append4 T hinv).toPrincipalization2.toBlowupSequence2) := by
  exact _root_.SchemeGeometry.append_is_sequence_pullback (g := g) S.toBlowupSequenceData T.toBlowupSequenceData
    S'.toBlowupSequenceData T'.toBlowupSequenceData D D'

end MarkedBlowupSequenceData

end SchemeGeometry

end
