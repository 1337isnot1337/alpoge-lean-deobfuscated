/- Reading edition
Packages stagewise closed immersions and pushed-forward centers, then proves that two
pushforwards of the same blowup sequence along a closed immersion are isomorphic.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformClosedImmersionPushforward
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

structure SequencePushforwardData {S X : Scheme.{u}} (j : S ⟶ X) (sourceSeq : BlowupSequence2 S) (B : BlowupSequence2 X) where
  lengthEq : sourceSeq.length = B.length
  σ : ∀ i : ℕ, i ≤ B.length → (sourceSeq.obj2 i ⟶ B.obj2 i)
  closedImmersion : ∀ (i : ℕ) (hi : i ≤ B.length), IsClosedImmersion (σ i hi)
  zero : σ 0 (Nat.zero_le B.length) ≫ B.isoZero.hom = sourceSeq.isoZero.hom ≫ j
  square : ∀ (i : ℕ) (hi : i < B.length),
    σ (i + 1) hi ≫ B.stepMap2 i = sourceSeq.stepMap2 i ≫ σ i hi.le
  center : ∀ (i : ℕ) (hi : i < B.length),
    B.center i = pushforwardIdeal (σ i hi.le) (sourceSeq.center i)

private theorem ker_comp_eq_pushforward {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) :
    (g ≫ w).ker = pushforwardIdeal w g.ker :=
  Scheme.Hom.ker_comp g w

private theorem comap_pushforward_of_iso {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    (pushforwardIdeal f J).comap f = J := by
  rw [show pushforwardIdeal f J = J.map f from map_eq_pushforwardIdeal ..]
  exact comap_map_of_closed_immersion f J

private theorem exists_next_iso_of_center_comap {X : Scheme.{u}} (B B' : BlowupSequence2 X) (i : ℕ)
    (hi : i < B.length) (hi' : i < B'.length) (f : B.obj2 i ≅ B'.obj2 i)
    (hf : (B'.center i).comap f.hom = B.center i) :
    ∃ g : B.obj2 (i + 1) ≅ B'.obj2 (i + 1),
      g.hom ≫ B'.stepMap2 i = B.stepMap2 i ≫ f.hom := by
  have hB := B.step_center_spec i hi
  have hB' := B'.step_center_spec i hi'
  have hCartierB : isEffectiveCartierIdeal ((B.center i).comap (B.stepMap2 i)) := hB.1
  have hCartierBPrime : isEffectiveCartierIdeal ((B'.center i).comap (B'.stepMap2 i)) := hB'.1
  have hinv : (B.center i).comap f.inv = B'.center i := by
    rw [← hf, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_id]
  have c1 : isEffectiveCartierIdeal ((B'.center i).comap (B.stepMap2 i ≫ f.hom)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hf]
    exact hCartierB
  have c2 : isEffectiveCartierIdeal ((B.center i).comap (B'.stepMap2 i ≫ f.inv)) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hinv]
    exact hCartierBPrime
  obtain ⟨a, ha⟩ := (hB'.2 _ (B.stepMap2 i ≫ f.hom) c1).exists
  obtain ⟨b, hb⟩ := (hB.2 _ (B'.stepMap2 i ≫ f.inv) c2).exists
  have hab : a ≫ b = 𝟙 _ := by
    refine (hB.2 _ (B.stepMap2 i) hCartierB).unique ?_ ?_
    · rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · rw [Category.id_comp]
  have hba : b ≫ a = 𝟙 _ := by
    refine (hB'.2 _ (B'.stepMap2 i) hCartierBPrime).unique ?_ ?_
    · rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    · rw [Category.id_comp]
  exact ⟨⟨a, b, hab, hba⟩, ha⟩

private theorem center_comap_of_compatible_iso {S X : Scheme.{u}} {j : S ⟶ X}
    {sourceSeq : BlowupSequence2 S} {B B' : BlowupSequence2 X}
    (d : SequencePushforwardData j sourceSeq B) (d' : SequencePushforwardData j sourceSeq B')
    (i : ℕ) (hi : i < B.length) (hi' : i < B'.length)
    (f : B.obj2 i ≅ B'.obj2 i) (hf : d.σ i hi.le ≫ f.hom = d'.σ i hi'.le) :
    (B'.center i).comap f.hom = B.center i := by
  rw [d'.center i hi', ← hf, pushforwardIdeal_comp, comap_pushforward_of_iso, d.center i hi]

namespace SequencePushforwardData

theorem nonempty_of_pushforward {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {sourceSeq : BlowupSequence2 S} {B : BlowupSequence2 X} (h : IsSequencePushforward j sourceSeq B) :
    Nonempty (SequencePushforwardData j sourceSeq B) := by
  obtain ⟨hlen, σ, hci, h0, hSquareComm2, hMapCompat, hCompatCond⟩ := h
  refine ⟨⟨hlen, fun i hi => σ i (by omega), fun i hi => hci i _, ?_, ?_, ?_⟩⟩
  · exact h0
  · intro i hi
    exact hSquareComm2 i (by omega)
  · intro i hi
    exact hMapCompat i (by omega)

theorem target_length_eq {S X : Scheme.{u}} {j : S ⟶ X}
    {sourceSeq : BlowupSequence2 S} {B B' : BlowupSequence2 X}
    (d : SequencePushforwardData j sourceSeq B) (d' : SequencePushforwardData j sourceSeq B') :
    B.length = B'.length :=
  d.lengthEq ▸ d'.lengthEq

theorem unique_up_to_iso2 {S X : Scheme.{u}} {j : S ⟶ X} [IsClosedImmersion j]
    {sourceSeq : BlowupSequence2 S} {B B' : BlowupSequence2 X}
    (d : SequencePushforwardData j sourceSeq B) (d' : SequencePushforwardData j sourceSeq B') :
    B.IsSequenceIso B' := by
  have hLengthEq : B.length = B'.length := target_length_eq d d'
  have hSeqLengthEq : sourceSeq.length = B.length := d.lengthEq
  have key : ∀ n : ℕ, n ≤ B.length →
      ∃ e : ∀ i : ℕ, i ≤ n → (B.obj2 i ≅ B'.obj2 i),
        (∀ (i : ℕ) (hi : i ≤ n) (h1 : i ≤ B.length) (h2 : i ≤ B'.length),
            d.σ i h1 ≫ (e i hi).hom = d'.σ i h2) ∧
        ((e 0 (Nat.zero_le n)).hom ≫ B'.isoZero.hom = B.isoZero.hom) ∧
        (∀ (i : ℕ) (hi : i + 1 ≤ n),
            (e (i + 1) hi).hom ≫ B'.stepMap2 i
              = B.stepMap2 i ≫ (e i (Nat.le_of_succ_le hi)).hom) := by
    intro n
    induction n with
    | zero =>
        intro _
        refine ⟨fun i hi => eqToIso (congrArg B.obj2 (Nat.le_zero.mp hi)) ≪≫
          (B.isoZero ≪≫ B'.isoZero.symm) ≪≫
          eqToIso (congrArg B'.obj2 (Nat.le_zero.mp hi).symm), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          obtain rfl : i = 0 := Nat.le_zero.mp hi
          have hz : d.σ 0 h1 ≫ B.isoZero.hom = d'.σ 0 h2 ≫ B'.isoZero.hom :=
            d.zero.trans d'.zero.symm
          have hgoal : d.σ 0 h1 ≫ B.isoZero.hom ≫ B'.isoZero.inv = d'.σ 0 h2 := by
            rw [← Category.assoc, hz, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          simpa using hgoal
        · simp
        · intro i hi
          exact absurd hi (Nat.not_succ_le_zero i)
    | succ n ih =>
        intro hn1
        obtain ⟨e, hσ, h0, hsq⟩ := ih (by omega)
        have hnB : n < B.length := by omega
        have hnBPrime : n < B'.length := by omega
        have hnS : n < sourceSeq.length := by omega
        have hCenterComap : (B'.center n).comap (e n le_rfl).hom = B.center n :=
          center_comap_of_compatible_iso d d' n hnB hnBPrime (e n le_rfl)
            (hσ n le_rfl hnB.le hnBPrime.le)
        obtain ⟨g, hg⟩ := exists_next_iso_of_center_comap B B' n hnB hnBPrime (e n le_rfl) hCenterComap
        refine ⟨fun i hi => if hiLeN3 : i ≤ n then e i hiLeN3 else
            eqToIso (congrArg B.obj2 (by omega : i = n + 1)) ≪≫ g ≪≫
              eqToIso (congrArg B'.obj2 (by omega : n + 1 = i)), ?_, ?_, ?_⟩
        · intro i hi h1 h2
          by_cases hiLeN3 : i ≤ n
          · simp only [dif_pos hiLeN3]
            exact hσ i hiLeN3 h1 h2
          · have hiEqSucc : i = n + 1 := by omega
            subst hiEqSucc
            simp only [dif_neg hiLeN3, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            have hCenterComapEq : (B'.center n).comap (d'.σ n hnBPrime.le) = sourceSeq.center n := by
              have := d'.closedImmersion            n hnBPrime.le
              rw [d'.center n hnBPrime, show pushforwardIdeal (d'.σ n hnBPrime.le) (sourceSeq.center n)
                  = (sourceSeq.center n).map (d'.σ n hnBPrime.le) from map_eq_pushforwardIdeal ..,
                comap_map_of_closed_immersion]
            have hCartierComap : isEffectiveCartierIdeal
                ((B'.center n).comap (sourceSeq.stepMap2 n ≫ d'.σ n hnBPrime.le)) := by
              rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hCenterComapEq]
              exact (sourceSeq.step_center_spec        n hnS).1
            have hSquareComm2 : (d.σ (n + 1) hnB ≫ g.hom) ≫ B'.stepMap2 n
                = sourceSeq.stepMap2 n ≫ d'.σ  n hnBPrime.le := by
              rw [Category.assoc, hg, ←     Category.assoc, d.square n hnB, Category.assoc,
                hσ n le_rfl hnB.le hnBPrime.le]
            exact ((B'.step_center_spec              n hnBPrime).2 _
              (sourceSeq.stepMap2 n ≫ d'.σ n hnBPrime.le) hCartierComap).unique hSquareComm2 (d'.square n hnBPrime)
        · have hZeroLe : (0 : ℕ) ≤ n := Nat.zero_le n
          simp only [dif_pos hZeroLe]
          exact h0
        · intro i hi
          by_cases hiLeN3 : i + 1 ≤ n
          · have hiLeN : i ≤ n := Nat.le_of_succ_le hiLeN3
            simp only [dif_pos hiLeN3, dif_pos hiLeN]
            exact hsq i hiLeN3
          · have hiEqLast : i = n := by omega
            have hiLeN2 : i ≤ n := le_of_eq hiEqLast
            subst hiEqLast
            simp only [dif_neg hiLeN3, dif_pos hiLeN2, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            exact hg
  obtain ⟨e, hσ, h0, hsq⟩ := key B.length le_rfl
  refine ⟨hLengthEq, e, h0, ?_, ?_⟩
  · intro i hi
    exact hsq i hi
  · intro i hi
    exact center_comap_of_compatible_iso d d' i hi (by omega) (e i hi.le)
      (hσ i hi.le hi.le (by omega))

end SequencePushforwardData

theorem IsSequencePushforward.unique_up_to_sequence_iso {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {sourceSeq : BlowupSequence2 S} {B B' : BlowupSequence2 X}
    (h : IsSequencePushforward j sourceSeq B) (h' : IsSequencePushforward j sourceSeq B') :
    B.IsSequenceIso B' := by
  obtain ⟨d⟩ := SequencePushforwardData.nonempty_of_pushforward j h
  obtain ⟨d'⟩ := SequencePushforwardData.nonempty_of_pushforward j h'
  exact d.unique_up_to_iso2 d'

end SchemeGeometry
