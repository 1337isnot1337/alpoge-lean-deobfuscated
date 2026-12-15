/- Reading edition
Studies closed sets cut out by function families, chain dimensions of subvarieties, and
maps preserving unions and closed sets bijectively, showing they preserve strict
inclusion, irreducibility and dimension.
-/

import Mathlib
import P.MixedShimura.O.OptimalSubvarietyFinitenessStatements

set_option autoImplicit false

namespace MixedShimura2.K.ClosedLatticeEmbedding

open Siegel2

section Gen
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}

theorem subset_of_closed5 {W : Set A} (h : F.Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

theorem closed_inter3 {Y Z : Set A} (hY : F.Closed2 X 𝓕 Y) (hDataZ : F.Closed2 X 𝓕 Z) : F.Closed2 X 𝓕 (Y ∩ Z) := by
  obtain ⟨T1, h1, rfl⟩ := hY
  obtain ⟨otherSet, h2, rfl⟩ := hDataZ
  refine ⟨T1 ∪ otherSet, Set.union_subset h1 h2, ?_⟩
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hx, ha⟩, -, hb⟩
    exact ⟨hx, fun f hf => hf.elim (ha f) (hb f)⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun f hf => h f (Or.inl hf)⟩, hx, fun f hf => h f (Or.inr hf)⟩

theorem chains_mono {W₁ W₂ : Set A} (h : W₁ ⊆ W₂) : F.chains2 X 𝓕 W₁ ⊆ F.chains2 X 𝓕 W₂ := by
  rintro n ⟨c, hc, hcs⟩
  exact ⟨c, hc, fun i => ⟨(hcs i).1, (hcs i).2.trans h⟩⟩

theorem zero_mem_chains {W : Set A} (hW : F.Subvariety2 X 𝓕 W) : 0 ∈ F.chains2 X 𝓕 W :=
  ⟨fun _ => W, fun i j hij => absurd hij (by rw [Fin.lt_def]; have := i.2; have := j.2; omega), fun _ => ⟨hW, subset_rfl⟩⟩

theorem dim_mono2 {W₁ W₂ : Set A} (hb : BddAbove (F.chains2 X 𝓕 W₂)) (hW₁ : F.Subvariety2 X 𝓕 W₁) (h : W₁ ⊆ W₂) :
    F.dim X 𝓕 W₁ ≤ F.dim X 𝓕 W₂ :=
  csSup_le_csSup hb ⟨0, zero_mem_chains hW₁⟩ (chains_mono h)

theorem sInf_dim_eq_least {SpecialSet2 : Set A → Prop} (hb : BddAbove (F.chains2 X 𝓕 X)) (hSubvariety3 : ∀ S, SpecialSet2 S → F.Subvariety2 X 𝓕 S)
    {W S0 : Set A} (h : IsLeast {S | SpecialSet2 S ∧ W ⊆ S} S0) :
    sInf {n | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ F.dim X 𝓕 S = n} = F.dim X 𝓕 S0 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨S0, h.1.1, h.1.2, rfl⟩
  · refine le_csInf ⟨F.dim X 𝓕 S0, S0, h.1.1, h.1.2, rfl⟩ ?_
    rintro n ⟨S, hS, hSub21, rfl⟩
    exact dim_mono2 (hb.mono (chains_mono (subset_of_closed5 (hSubvariety3 S hS).1))) (hSubvariety3 S0 h.1.1) (h.2 ⟨hS, hSub21⟩)

end Gen

structure ClosedSetUnionIsomorphism {A A' : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (X' : Set A') (𝓕' : Set (A' → ℂ)) (φ : Set A → Set A') :
    Prop where
  U : ∀ W W₁, φ (W ∪ W₁) = φ W ∪ φ W₁
  e : φ ∅ = ∅
  B : Set.BijOn φ {W | F.Closed2 X 𝓕 W} {W' | F.Closed2 X' 𝓕' W' ∧ W' ⊆ φ X}
  Uc : ∀ W W₁, F.Closed2 X 𝓕 W → F.Closed2 X 𝓕 W₁ → F.Closed2 X 𝓕 (W ∪ W₁)
  c0 : F.Closed2 X 𝓕 ∅
  hTotal2 : F.Closed2 X 𝓕 X

section Iso
variable {A A' : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {X' : Set A'} {𝓕' : Set (A' → ℂ)} {φ : Set A → Set A'}
  (h : ClosedSetUnionIsomorphism X 𝓕 X' 𝓕' φ)
include h

theorem mono {W W₁ : Set A} (hs : W ⊆ W₁) : φ W ⊆ φ W₁ := by
  have e := h.U W W₁
  rw [Set.union_eq_right.2 hs] at e
  rw [e]
  exact Set.subset_union_left

theorem subset_of_image_subset {W W₁ : Set A} (hW : F.Closed2 X 𝓕 W) (hW₁ : F.Closed2 X 𝓕 W₁) (hs : φ W ⊆ φ W₁) : W ⊆ W₁ := by
  have e : φ (W ∪ W₁) = φ W₁ := by rw [h.U, Set.union_eq_right.2 hs]
  have e2 : W ∪ W₁ = W₁ := h.B.injOn (h.Uc W W₁ hW hW₁) hW₁ e
  rw [← e2]
  exact Set.subset_union_left

theorem ssubset_iff_map_ssubset {W W₁ : Set A} (hW : F.Closed2 X 𝓕 W) (hW₁ : F.Closed2 X 𝓕 W₁) : W ⊂ W₁ ↔ φ W ⊂ φ W₁ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mono h h1, fun h3 => h2 (subset_of_image_subset h hW₁ hW h3)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨subset_of_image_subset h hW hW₁ h1, fun h3 => h2 (mono h h3)⟩

theorem commutant_bound_of_pow_sub {W : Set A} (hW : F.Closed2 X 𝓕 W) : F.Closed2 X' 𝓕' (φ W) ∧ φ W ⊆ φ X := h.B.mapsTo hW

theorem exists_closed_preimage {W' : Set A'} (hW' : F.Closed2 X' 𝓕' W') (hs : W' ⊆ φ X) : ∃ W, F.Closed2 X 𝓕 W ∧ φ W = W' := by
  obtain ⟨W, hW, e⟩ := h.B.surjOn ⟨hW', hs⟩
  exact ⟨W, hW, e⟩

theorem nonempty_iff_image_nonempty {W : Set A} (hW : F.Closed2 X 𝓕 W) : W.Nonempty ↔ (φ W).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty, not_iff_not]
  constructor
  · rintro rfl
    exact h.e
  · intro e
    rw [← h.e] at e
    exact h.B.injOn hW h.c0 e

theorem subvariety_iff_map {W : Set A} (hW : F.Closed2 X 𝓕 W) : F.Subvariety2 X 𝓕 W ↔ F.Subvariety2 X' 𝓕' (φ W) := by
  constructor
  · rintro ⟨-, hNonzero, hirr⟩
    refine ⟨(commutant_bound_of_pow_sub h hW).1, (nonempty_iff_image_nonempty h hW).1 hNonzero, fun Y' Z' hY' hZ' hs => ?_⟩
    have hPhiProp := (commutant_bound_of_pow_sub h h.hTotal2).1
    obtain ⟨Y, hY, hYSpec⟩ := exists_closed_preimage h (closed_inter3 hY' hPhiProp) Set.inter_subset_right
    obtain ⟨Z, hDataZ, hZSpec⟩ := exists_closed_preimage h (closed_inter3 hZ' hPhiProp) Set.inter_subset_right
    have hPhiSubset : φ W ⊆ φ X := (commutant_bound_of_pow_sub h hW).2
    have h1 : φ W ⊆ φ (Y ∪ Z) := by
      rw [h.U, hYSpec, hZSpec]
      intro a ha
      rcases hs ha with h' | h'
      · exact Or.inl ⟨h', hPhiSubset ha⟩
      · exact Or.inr ⟨h', hPhiSubset ha⟩
    rcases hirr Y Z hY hDataZ (subset_of_image_subset h hW (h.Uc Y Z hY hDataZ) h1) with h3 | h3
    · left
      exact (mono h h3).trans (hYSpec ▸ Set.inter_subset_left)
    · right
      exact (mono h h3).trans (hZSpec ▸ Set.inter_subset_left)
  · rintro ⟨-, hNonzero, hirr⟩
    refine ⟨hW, (nonempty_iff_image_nonempty h hW).2 hNonzero, fun Y Z hY hDataZ hs => ?_⟩
    have h1 := mono h hs
    rw [h.U] at h1
    rcases hirr (φ Y) (φ Z) (commutant_bound_of_pow_sub h hY).1 (commutant_bound_of_pow_sub h hDataZ).1 h1 with h3 | h3
    · exact Or.inl (subset_of_image_subset h hW hY h3)
    · exact Or.inr (subset_of_image_subset h hW hDataZ h3)

theorem chains_siegel_eq {W : Set A} (hW : F.Closed2 X 𝓕 W) : F.chains2 X 𝓕 W = F.chains2 X' 𝓕' (φ W) := by
  ext n
  constructor
  · rintro ⟨c, hc, hcs⟩
    refine ⟨φ ∘ c, fun i j hij => ?_, fun i => ⟨(subvariety_iff_map h (hcs i).1.1).1 (hcs i).1, mono h (hcs i).2⟩⟩
    exact (ssubset_iff_map_ssubset h (hcs i).1.1 (hcs j).1.1).1 (hc hij)
  · rintro ⟨c', hc', hcs'⟩
    have hd : ∀ i, ∃ D, F.Closed2 X 𝓕 D ∧ φ D = c' i := fun i =>
      exists_closed_preimage h (hcs' i).1.1 ((hcs' i).2.trans (commutant_bound_of_pow_sub h hW).2)
    choose d hdc hde using hd
    refine ⟨d, fun i j hij => (ssubset_iff_map_ssubset h (hdc i) (hdc j)).2 (by rw [hde, hde]; exact hc' hij), fun i =>
      ⟨(subvariety_iff_map h (hdc i)).2 (by rw [hde]; exact (hcs' i).1), subset_of_image_subset h (hdc i) hW (by rw [hde]; exact (hcs' i).2)⟩⟩

theorem dim_eq3 {W : Set A} (hW : F.Closed2 X 𝓕 W) : F.dim X 𝓕 W = F.dim X' 𝓕' (φ W) := by
  unfold F.dim
  rw [chains_siegel_eq h hW]

end Iso

theorem translation_action_coordinates : MixedShimura2.ProjectedTransportBound := by
  intro A A' X 𝓕 SpecialSet2 X' 𝓕' otherIsSpecial φ hN' hS' hSIdentity hU h0 hB hUc hZeroBound hCompactSlice
  classical
  have hNX : F.Closed2 X 𝓕 X := ((hCompactSlice X).1 hSIdentity).1
  have h : ClosedSetUnionIsomorphism X 𝓕 X' 𝓕' φ := ⟨hU, h0, hB, hUc, hZeroBound, hNX⟩
  have hPhiX3 : otherIsSpecial (φ X) := ((hCompactSlice X).1 hSIdentity).2
  have hSubvariety3 : ∀ S, SpecialSet2 S → F.Subvariety2 X 𝓕 S := fun S hS =>
    (subvariety_iff_map h ((hCompactSlice S).1 hS).1).2 (hS'.1 _ ((hCompactSlice S).1 hS).2)
  have hLeastExists : ∀ W, F.Subvariety2 X 𝓕 W → ∃ S0, IsLeast {S | SpecialSet2 S ∧ W ⊆ S} S0 ∧
      IsLeast {S' | otherIsSpecial S' ∧ φ W ⊆ S'} (φ S0) ∧ F.Closed2 X 𝓕 S0 := by
    intro W hW
    obtain ⟨S', hSPrimeSpec2⟩ := hS'.2 (φ W) ((subvariety_iff_map h hW.1).1 hW)
    have hSPrimeSubset : S' ⊆ φ X := hSPrimeSpec2.2 ⟨hPhiX3, mono h (subset_of_closed5 hW.1)⟩
    obtain ⟨S0, hSZeroAux2, hS0Spec⟩ := exists_closed_preimage h (hS'.1 S' hSPrimeSpec2.1.1).1 hSPrimeSubset
    have hS0 : SpecialSet2 S0 := (hCompactSlice S0).2 ⟨hSZeroAux2, hS0Spec ▸ hSPrimeSpec2.1.1⟩
    refine ⟨S0, ⟨⟨hS0, subset_of_image_subset h hW.1 hSZeroAux2 (hS0Spec ▸ hSPrimeSpec2.1.2)⟩, ?_⟩, hS0Spec ▸ hSPrimeSpec2, hSZeroAux2⟩
    rintro S ⟨hS, hSub21⟩
    have hSc := ((hCompactSlice S).1 hS).1
    exact subset_of_image_subset h hSZeroAux2 hSc (hS0Spec ▸ hSPrimeSpec2.2 ⟨((hCompactSlice S).1 hS).2, mono h hSub21⟩)
  have hbdd : BddAbove (F.chains2 X 𝓕 X) := by
    rw [chains_siegel_eq h hNX]
    exact hN'.bdd.mono (chains_mono (subset_of_closed5 (commutant_bound_of_pow_sub h hNX).1))
  have hN : F.NoetherianClosedSystem X 𝓕 := by
    refine ⟨hZeroBound, hUc, fun 𝒞 hNonzero hCover => ?_, hbdd⟩
    obtain ⟨Y', hY'⟩ := hN'.wf (φ '' 𝒞) (hNonzero.image φ) (by rintro _ ⟨Y, hY, rfl⟩; exact (commutant_bound_of_pow_sub h (hCover Y hY)).1)
    obtain ⟨⟨Y, hY, rfl⟩, hYMinimal⟩ := hY'
    exact ⟨Y, hY, fun Z hDataZ hZSub => subset_of_image_subset h (hCover Y hY) (hCover Z hDataZ) (hYMinimal ⟨Z, hDataZ, rfl⟩ (mono h hZSub))⟩
  have hDimEq : ∀ W, F.Subvariety2 X 𝓕 W → F.sectionMassDefect X 𝓕 SpecialSet2 W = F.sectionMassDefect X' 𝓕' otherIsSpecial (φ W) := by
    intro W hW
    obtain ⟨S0, hl, hl', hSZeroAux2⟩ := hLeastExists W hW
    unfold F.sectionMassDefect
    rw [sInf_dim_eq_least hbdd hSubvariety3 hl, sInf_dim_eq_least hN'.bdd hS'.1 hl', dim_eq3 h hSZeroAux2, dim_eq3 h hW.1]
  refine ⟨hN, ⟨hSubvariety3, fun W hW => (hLeastExists W hW).elim fun S0 hS0 => ⟨S0, hS0.1⟩⟩, chains_siegel_eq h hNX, fun otherSet2 V hV => ?_⟩
  have hRelMap : ∀ W, F.Optimal2 X 𝓕 SpecialSet2 V W → F.Optimal2 X' 𝓕' otherIsSpecial (φ V) (φ W) := by
    rintro W ⟨hW, hWV, hmax⟩
    refine ⟨(subvariety_iff_map h hW.1).1 hW, mono h hWV, fun W'' hWMem hlt hle => ?_⟩
    obtain ⟨W₂, hWTwo, rfl⟩ := exists_closed_preimage h hWMem.1 (hle.trans (commutant_bound_of_pow_sub h hV.1).2)
    have hW₂ := (subvariety_iff_map h hWTwo).2 hWMem
    have := hmax W₂ hW₂ ((ssubset_iff_map_ssubset h hW.1 hWTwo).2 hlt) (subset_of_image_subset h hWTwo hV.1 hle)
    rwa [hDimEq W hW, hDimEq W₂ hW₂] at this
  refine Set.Finite.of_finite_image (f := φ) ((otherSet2 (φ V) ((subvariety_iff_map h hV.1).1 hV) (commutant_bound_of_pow_sub h hV.1).2).subset ?_) ?_
  · rintro _ ⟨W, hW, rfl⟩
    exact hRelMap W hW
  · intro W hW W₁ hW₁ e
    exact h.B.injOn hW.1.1 hW₁.1.1 e

end MixedShimura2.K.ClosedLatticeEmbedding
