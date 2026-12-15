/- Reading edition
Bounds the defect of a set by the dimension gap to any containing special set and uses
least special supersets to deduce the stated defect principle for Noetherian closed
structures.
-/

import Mathlib
import P.Siegel.A.AbstractAtypicalIntersectionFramework
set_option autoImplicit false

namespace Siegel2.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {SpecialSet2 : Set A → Prop}

private theorem defect_le_dim_sub {W T : Set A} (hT : SpecialSet2 T) (hSubset40 : W ⊆ T) :
    sectionMassDefect X 𝓕 SpecialSet2 W ≤ (dim X 𝓕 T : ℤ) - dim X 𝓕 W := by
  unfold sectionMassDefect
  have h : sInf {n | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} ≤ dim X 𝓕 T :=
    Nat.sInf_le ⟨T, hT, hSubset40, rfl⟩
  omega

private theorem exists_least_special_superset
    (hmono : ∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W')
    (hLeastExists : ∀ W, Subvariety2 X 𝓕 W → ∃ S, IsLeast {S | SpecialSet2 S ∧ W ⊆ S} S) {W : Set A}
    (hW : Subvariety2 X 𝓕 W) :
    ∃ T, SpecialSet2 T ∧ W ⊆ T ∧ (∀ T', SpecialSet2 T' → W ⊆ T' → T ⊆ T') ∧
      sectionMassDefect X 𝓕 SpecialSet2 W = (dim X 𝓕 T : ℤ) - dim X 𝓕 W := by
  obtain ⟨T, ⟨hT, hSubset40⟩, hMinimal⟩ := hLeastExists W hW
  refine ⟨T, hT, hSubset40, fun T' h₁ h₂ => hMinimal ⟨h₁, h₂⟩, ?_⟩
  unfold sectionMassDefect
  have hDimNonempty : ({n | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : Set ℕ).Nonempty :=
    ⟨_, T, hT, hSubset40, rfl⟩
  obtain ⟨S, hS, hWSub, hSn⟩ := Nat.sInf_mem hDimNonempty
  have h₁ : sInf {n | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} ≤ dim X 𝓕 T :=
    Nat.sInf_le ⟨T, hT, hSubset40, rfl⟩
  have h₂ : dim X 𝓕 T ≤ dim X 𝓕 S := hmono _ _ (hMinimal ⟨hS, hWSub⟩)
  have h₃ : sInf {n | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} = dim X 𝓕 T := by omega
  rw [h₃]

theorem special_defect_principle : hNPos4 → ApproximateQuadraticFormPrinciple := by
  intro h1 A X 𝓕 SpecialSet2 hN hS0 hSpecialSet S V hS hV hStrict
  obtain ⟨-, -, -, hmono, hDimStrict⟩ := h1 A X 𝓕 hN
  have hlt : ∀ W W', Subvariety2 X 𝓕 W → Subvariety2 X 𝓕 W' → W ⊂ W' →
      dim X 𝓕 W < dim X 𝓕 W' := fun W W' hW hW' h => (hDimStrict W hW).2 W' hW' h
  refine ⟨{Q | Optimal2 X 𝓕 SpecialSet2 V Q ∧ Atypical2 X 𝓕 SpecialSet2 S V Q},
    (hSpecialSet V hV).subset fun Q hQ => hQ.1, fun Q hQ => hQ.2, ?_⟩
  rintro W ⟨T, hT, -, hWMem, hdim⟩
  have hW : Subvariety2 X 𝓕 W := hWMem.prop.1
  have hWV : W ⊆ V := fun x hx => (hWMem.prop.2 hx).1
  have hSubset40 : W ⊆ T := fun x hx => (hWMem.prop.2 hx).2
  have hDiffLt : sectionMassDefect X 𝓕 SpecialSet2 W < (dim X 𝓕 S : ℤ) - dim X 𝓕 V := by
    have := defect_le_dim_sub (X := X) (𝓕 := 𝓕) hT hSubset40
    omega
  set D : Set ℕ := {d | ∃ W', Subvariety2 X 𝓕 W' ∧ W ⊆ W' ∧ W' ⊆ V ∧
    sectionMassDefect X 𝓕 SpecialSet2 W' ≤ sectionMassDefect X 𝓕 SpecialSet2 W ∧ dim X 𝓕 W' = d}
  have hDNonempty : D.Nonempty := ⟨_, W, hW, subset_rfl, hWV, le_rfl, rfl⟩
  have hDBdd : BddAbove D := ⟨dim X 𝓕 V, by
    rintro _ ⟨W', -, -, hWVSub, -, rfl⟩
    exact hmono _ _ hWVSub⟩
  obtain ⟨U, hU, hWU, hUV, hUSpec, hdU⟩ := Nat.sSup_mem hDNonempty hDBdd
  have hMaximal : Optimal2 X 𝓕 SpecialSet2 V U := by
    refine ⟨hU, hUV, fun U' hU' hUU' hUSub => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : dim X 𝓕 U' ∈ D := ⟨U', hU', hWU.trans hUU'.subset, hUSub, hcon.trans hUSpec, rfl⟩
    have h₁ := le_csSup hDBdd hmem
    have h₂ := hlt _ _ hU hU' hUU'
    omega
  obtain ⟨T', hT', hUT', hLeastExists, hStrictSpec⟩ := exists_least_special_superset hmono hS0.2 hU
  refine ⟨U, ⟨hMaximal, T', hT', hLeastExists S hS (hUV.trans hStrict),
    ⟨⟨hU, Set.subset_inter hUV hUT'⟩, ?_⟩, ?_⟩, hWU⟩
  · rintro Y ⟨hY, hYSpec⟩ hUY
    by_contra hYNotSubset
    have hss : U ⊂ Y := ⟨hUY, hYNotSubset⟩
    have h₁ := hMaximal.2.2 Y hY hss (hYSpec.trans Set.inter_subset_left)
    have h₂ := defect_le_dim_sub (X := X) (𝓕 := 𝓕) hT'
      (hYSpec.trans Set.inter_subset_right)
    have h₃ := hlt _ _ hU hY hss
    omega
  · omega

end Siegel2.F
