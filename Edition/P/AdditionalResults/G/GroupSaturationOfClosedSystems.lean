/- Reading edition
Develops orbit saturation of closed sets under a group acting with finite orbits, proving
saturation preserves irreducibility, chains and dimension, and transfers optimal
subvarieties between the original and saturated closed systems.
-/

import Mathlib
import P.Siegel.A.AbstractAtypicalIntersectionFramework
set_option autoImplicit false

namespace GrowthBounds.FixedField
open Siegel2.F

open Set

variable {A G : Type} [Group G] {a : G → A → A} {Γ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

def isActionOn (a : G → A → A) (Γ : Subgroup G) (X : Set A) : Prop :=
  ∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)

def FiniteOrbitClosed2 (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ W, Closed2 X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, Closed2 X 𝓕 (a γ '' W)

lemma arithmeticAction_mem_of_terms (h : isActionOn a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) : a γ τ ∈ X :=
  ((h τ hτ).2 γ hγ).1

lemma inv_apply_apply (h : isActionOn a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) :
    a γ⁻¹ (a γ τ) = τ := by
  have := ((h τ hτ).2 γ hγ).2 γ⁻¹ (inv_mem hγ)
  rw [inv_mul_cancel, (h τ hτ).1] at this
  exact this.symm

lemma image_subset3 (h : isActionOn a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A}
    (hW : W ⊆ X) :
    a γ '' W ⊆ X := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact arithmeticAction_mem_of_terms h hγ (hW hτ)

lemma image_inv_image2 (h : isActionOn a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ⁻¹ '' (a γ '' W) = W := by
  rw [image_image]
  conv_rhs => rw [← image_id W]
  exact image_congr fun τ hτ => inv_apply_apply h hγ (hW hτ)

lemma image_image_inv2 (h : isActionOn a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ '' (a γ⁻¹ '' W) = W := by
  have := image_inv_image2 h (inv_mem hγ) hW
  rwa [inv_inv] at this

lemma subset_saturation (h : isActionOn a Γ X) {W : Set A} (hW : W ⊆ X) : W ⊆ hom_isSaturated a Γ W :=
  fun τ hτ => ⟨1, Γ.one_mem, τ, hτ, (h τ (hW hτ)).1.symm⟩

lemma saturation_mono {W W' : Set A} (hW : W ⊆ W') : hom_isSaturated a Γ W ⊆ hom_isSaturated a Γ W' := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact ⟨γ, hγ, τ, hW hτ, rfl⟩

lemma saturation_subset (h : isActionOn a Γ X) {W : Set A} (hW : W ⊆ X) : hom_isSaturated a Γ W ⊆ X := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact arithmeticAction_mem_of_terms h hγ (hW hτ)

lemma saturation_idem (h : isActionOn a Γ X) {W : Set A} (hW : W ⊆ X) :
    hom_isSaturated a Γ (hom_isSaturated a Γ W) = hom_isSaturated a Γ W := by
  refine subset_antisymm ?_ (subset_saturation h (saturation_subset h hW))
  rintro _ ⟨δ, hδ, _, ⟨γ, hγ, τ, hτ, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩

lemma saturation_image (h : isActionOn a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    hom_isSaturated a Γ (a γ '' W) = hom_isSaturated a Γ W := by
  apply subset_antisymm
  · rintro _ ⟨δ, hδ, _, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩
  · rintro _ ⟨δ, hδ, τ, hτ, rfl⟩
    refine ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), a γ τ, ⟨τ, hτ, rfl⟩, ?_⟩
    rw [((h (a γ τ) (arithmeticAction_mem_of_terms h hγ (hW hτ))).2 γ⁻¹ (inv_mem hγ)).2 δ hδ, inv_apply_apply h hγ (hW hτ)]

lemma saturation_eq_sUnion (W : Set A) : hom_isSaturated a Γ W = ⋃₀ {Y | ∃ γ ∈ Γ, Y = a γ '' W} := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨a γ '' W, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', hτ', rfl⟩

lemma saturation_union (Y Z : Set A) : hom_isSaturated a Γ (Y ∪ Z) = hom_isSaturated a Γ Y ∪ hom_isSaturated a Γ Z := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ' | hτ', rfl⟩
    exacts [Or.inl ⟨γ, hγ, τ', hτ', rfl⟩, Or.inr ⟨γ, hγ, τ', hτ', rfl⟩]
  · rintro (⟨γ, hγ, τ', hτ', rfl⟩ | ⟨γ, hγ, τ', hτ', rfl⟩)
    exacts [⟨γ, hγ, τ', Or.inl hτ', rfl⟩, ⟨γ, hγ, τ', Or.inr hτ', rfl⟩]

lemma saturation_empty : hom_isSaturated a Γ (∅ : Set A) = ∅ := by
  ext τ
  constructor
  · rintro ⟨_, _, _, hτ, _⟩
    exact hτ.elim
  · intro hτ
    exact hτ.elim

lemma subset_of_closed3 {W : Set A} (hW : Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

lemma exists_mem_cover_of_irreducible2 (hempty : Closed2 X 𝓕 ∅)
    (hunion : ∀ Y Z, Closed2 X 𝓕 Y → Closed2 X 𝓕 Z → Closed2 X 𝓕 (Y ∪ Z)) {W : Set A}
    (hW : Subvariety2 X 𝓕 W) {𝒞 : Set (Set A)} (h𝒞 : 𝒞.Finite) (hClosed4 : ∀ Y ∈ 𝒞, Closed2 X 𝓕 Y)
    (hsub : W ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, W ⊆ Y := by
  suffices H : (∀ Y ∈ 𝒞, Closed2 X 𝓕 Y) → Closed2 X 𝓕 (⋃₀ 𝒞) ∧ (W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) from
    (H hClosed4).2 hsub
  clear hClosed4 hsub
  induction 𝒞, h𝒞 using Set.Finite.induction_on with
  | empty =>
    intro _
    refine ⟨by rw [sUnion_empty]; exact hempty, fun hW' => ?_⟩
    obtain ⟨τ, hτ⟩ := hW.2.1
    exact absurd (hW' hτ) (by simp)
  | @insert Y 𝒞 _ _ ih =>
    intro hClosed4
    obtain ⟨h1, h2⟩ := ih fun Z hDataZ => hClosed4 Z (mem_insert_of_mem _ hDataZ)
    have hY := hClosed4 Y (mem_insert _ _)
    rw [sUnion_insert]
    refine ⟨hunion _ _ hY h1, fun hsub => ?_⟩
    rcases hW.2.2 _ _ hY h1 hsub with hWY | hWY
    · exact ⟨Y, mem_insert _ _, hWY⟩
    · obtain ⟨Z, hDataZ, hZSpec19⟩ := h2 hWY
      exact ⟨Z, mem_insert_of_mem _ hDataZ, hZSpec19⟩

lemma chains_mono {W W' : Set A} (hW : W ⊆ W') : chains2 X 𝓕 W ⊆ chains2 X 𝓕 W' := by
  rintro n ⟨c, hc, hc'⟩
  exact ⟨c, hc, fun i => ⟨(hc' i).1, (hc' i).2.trans hW⟩⟩

lemma chains_downward_closed {W : Set A} {m n : ℕ} (hmn : m ≤ n) (hn : n ∈ chains2 X 𝓕 W) :
    m ∈ chains2 X 𝓕 W := by
  obtain ⟨c, hc, hc'⟩ := hn
  exact ⟨c ∘ Fin.castLE (by omega), hc.comp (Fin.strictMono_castLE _), fun i => hc' _⟩

lemma optimal_image (h : isActionOn a Γ X) (hfin : FiniteOrbitClosed2 a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : Subvariety2 X 𝓕 W) : Subvariety2 X 𝓕 (a γ '' W) := by
  have hWSat := subset_of_closed3 hW.1
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨(hfin W hW.1).2 γ hγ, hW.2.1.image _, fun Y Z hY hDataZ hsub => ?_⟩
  have hWSubsetUnion : W ⊆ a γ⁻¹ '' Y ∪ a γ⁻¹ '' Z := by
    intro w hw
    have hw' := inv_apply_apply h hγ (hWSat hw)
    rcases hsub (mem_image_of_mem _ hw) with hy | hy
    · exact Or.inl ⟨_, hy, hw'⟩
    · exact Or.inr ⟨_, hy, hw'⟩
  rcases hW.2.2 _ _ ((hfin Y hY).2 _ hγ') ((hfin Z hDataZ).2 _ hγ') hWSubsetUnion with hWY | hZSpec19
  · exact Or.inl ((image_mono hWY).trans (image_image_inv2 h hγ (subset_of_closed3 hY)).subset)
  · exact Or.inr ((image_mono hZSpec19).trans (image_image_inv2 h hγ (subset_of_closed3 hDataZ)).subset)

lemma chains_image_subset2 (h : isActionOn a Γ X) (hfin : FiniteOrbitClosed2 a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) : chains2 X 𝓕 (a γ '' W) ⊆ chains2 X 𝓕 W := by
  rintro n ⟨c, hc, hChain13⟩
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hChainSubsetX : ∀ i, c i ⊆ X := fun i => (hChain13 i).2.trans (image_subset3 h hγ hW)
  refine ⟨fun i => a γ⁻¹ '' c i, fun i j hij => ?_,
    fun i => ⟨optimal_image h hfin hγ' (hChain13 i).1, ?_⟩⟩
  · refine lt_of_le_of_ne (image_mono (hc hij).le) fun heq => (hc hij).ne ?_
    have heq' : a γ⁻¹ '' c i = a γ⁻¹ '' c j := heq
    calc c i = a γ '' (a γ⁻¹ '' c i) := (image_image_inv2 h hγ (hChainSubsetX i)).symm
      _ = a γ '' (a γ⁻¹ '' c j) := by rw [heq']
      _ = c j := image_image_inv2 h hγ (hChainSubsetX j)
  · exact (image_mono (hChain13 i).2).trans (image_inv_image2 h hγ hW).subset

lemma closed_saturation (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (hfin : FiniteOrbitClosed2 a Γ X 𝓕) {W : Set A}
    (hW : Closed2 X 𝓕 W) : Closed2 X 𝓕 (hom_isSaturated a Γ W) := by
  rw [saturation_eq_sUnion]
  refine ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 ?_).1
  rintro Y ⟨γ, hγ, rfl⟩
  exact (hfin W hW).2 γ hγ

lemma exists_translate_containing (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (hfin : FiniteOrbitClosed2 a Γ X 𝓕)
    {Z W : Set A} (hDataZ : Subvariety2 X 𝓕 Z) (hW : Closed2 X 𝓕 W) (hZW : Z ⊆ hom_isSaturated a Γ W) :
    ∃ γ ∈ Γ, Z ⊆ a γ '' W := by
  have hClosed4 : ∀ Y ∈ {Y | ∃ γ ∈ Γ, Y = a γ '' W}, Closed2 X 𝓕 Y := by
    rintro Y ⟨γ, hγ, rfl⟩
    exact (hfin W hW).2 γ hγ
  obtain ⟨Y, ⟨γ, hγ, rfl⟩, hY⟩ :=
    ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 hClosed4).2 Z hDataZ (by rwa [← saturation_eq_sUnion])
  exact ⟨γ, hγ, hY⟩

lemma chains_saturation (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X)
    (hfin : FiniteOrbitClosed2 a Γ X 𝓕) {Z : Set A} (hDataZ : Subvariety2 X 𝓕 Z) :
    chains2 X 𝓕 (hom_isSaturated a Γ Z) = chains2 X 𝓕 Z := by
  refine Subset.antisymm ?_ (chains_mono (subset_saturation h (subset_of_closed3 hDataZ.1)))
  rintro n ⟨c, hc, hChainEnd⟩
  obtain ⟨γ, hγ, hlast⟩ :=
    exists_translate_containing n1 hno hfin (hChainEnd (Fin.last n)).1 hDataZ.1 (hChainEnd (Fin.last n)).2
  exact chains_image_subset2 h hfin hγ (subset_of_closed3 hDataZ.1)
    ⟨c, hc, fun i => ⟨(hChainEnd i).1, (hc.monotone (Fin.le_last i)).trans hlast⟩⟩

lemma saturation_ssubset (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X)
    (hfin : FiniteOrbitClosed2 a Γ X 𝓕) {Y Z : Set A} (hY : Subvariety2 X 𝓕 Y) (hDataZ : Subvariety2 X 𝓕 Z)
    (hSSubset4 : Y ⊂ Z) : hom_isSaturated a Γ Y ⊂ hom_isSaturated a Γ Z := by
  refine lt_of_le_of_ne (saturation_mono hSSubset4.le) fun heq => ?_
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 Y hY).2 Z hDataZ hSSubset4
  have hc : chains2 X 𝓕 Y = chains2 X 𝓕 Z := by
    rw [← chains_saturation n1 hno h hfin hY, ← chains_saturation n1 hno h hfin hDataZ, heq]
  have hd : dim X 𝓕 Y = dim X 𝓕 Z := by simp only [dim, hc]
  omega

lemma optimal_saturation (hClosedIff2 : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W)
    (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X) (hfin : FiniteOrbitClosed2 a Γ X 𝓕) {W : Set A}
    (hW : Subvariety2 X 𝓕 W) :
    Subvariety2 X 𝓕' (hom_isSaturated a Γ W) := by
  have hWSat := subset_of_closed3 hW.1
  refine ⟨(hClosedIff2 _).2 ⟨closed_saturation n1 hno hfin hW.1, saturation_idem h hWSat⟩,
    hW.2.1.mono (subset_saturation h hWSat), ?_⟩
  intro Y Z hY hDataZ hsub
  rw [hClosedIff2] at hY hDataZ
  rcases hW.2.2 Y Z hY.1 hDataZ.1 ((subset_saturation h hWSat).trans hsub) with hWY | hZSpec19
  · left
    rw [← hY.2]
    exact saturation_mono hWY
  · right
    rw [← hDataZ.2]
    exact saturation_mono hZSpec19

lemma exists_preimage_optimal (hClosedIff2 : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W)
    (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X) (hfin : FiniteOrbitClosed2 a Γ X 𝓕) {W' : Set A}
    (hW' : Subvariety2 X 𝓕' W') :
    ∃ Y, Subvariety2 X 𝓕 Y ∧ hom_isSaturated a Γ Y = W' := by
  obtain ⟨hClosed4, hst⟩ := (hClosedIff2 W').1 hW'.1
  have hClosedEmpty : Closed2 X 𝓕' ∅ := (hClosedIff2 ∅).2 ⟨hno.empty, saturation_empty⟩
  have hClosedUnion : ∀ Y Z, Closed2 X 𝓕' Y → Closed2 X 𝓕' Z → Closed2 X 𝓕' (Y ∪ Z) := fun Y Z hY hDataZ => by
    rw [hClosedIff2] at hY hDataZ ⊢
    exact ⟨hno.union _ _ hY.1 hDataZ.1, by rw [saturation_union, hY.2, hDataZ.2]⟩
  obtain ⟨hCoverFinite, hcover⟩ := (n1 A X 𝓕 hno).2.1 W' hClosed4
  set maximalSets := {Y | Maximal (fun Y => Subvariety2 X 𝓕 Y ∧ Y ⊆ W') Y}
  have hMaximalSetsSpec : ∀ Y ∈ maximalSets, Subvariety2 X 𝓕 Y ∧ Y ⊆ W' := fun Y hY =>
    Maximal.prop (P := fun Y => Subvariety2 X 𝓕 Y ∧ Y ⊆ W') hY
  have hsub : W' ⊆ ⋃₀ (hom_isSaturated a Γ '' maximalSets) := by
    intro x hx
    rw [hcover] at hx
    obtain ⟨Y, hY, hXMemY⟩ := hx
    exact ⟨hom_isSaturated a Γ Y, mem_image_of_mem _ hY, subset_saturation h (subset_of_closed3 (hMaximalSetsSpec Y hY).1.1) hXMemY⟩
  have hImageProperty : ∀ Y' ∈ hom_isSaturated a Γ '' maximalSets, Closed2 X 𝓕' Y' := by
    rintro _ ⟨Y, hY, rfl⟩
    exact (hClosedIff2 _).2 ⟨closed_saturation n1 hno hfin (hMaximalSetsSpec Y hY).1.1,
      saturation_idem h (subset_of_closed3 (hMaximalSetsSpec Y hY).1.1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, hImageCover⟩ :=
    exists_mem_cover_of_irreducible2 hClosedEmpty hClosedUnion hW' (hCoverFinite.image _) hImageProperty hsub
  refine ⟨Y, (hMaximalSetsSpec Y hY).1, Subset.antisymm ?_ hImageCover⟩
  calc hom_isSaturated a Γ Y ⊆ hom_isSaturated a Γ W' := saturation_mono (hMaximalSetsSpec Y hY).2
    _ = W' := hst

lemma exists_optimal_component_lift (hClosedIff2 : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W)
    (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X) (hfin : FiniteOrbitClosed2 a Γ X 𝓕) {W' V : Set A}
    (hW' : Subvariety2 X 𝓕' W') (hV : Closed2 X 𝓕 V)
    (hsub : W' ⊆ hom_isSaturated a Γ V) : ∃ W, Subvariety2 X 𝓕 W ∧ W ⊆ V ∧ hom_isSaturated a Γ W = W' := by
  obtain ⟨Z, hDataZ, rfl⟩ := exists_preimage_optimal hClosedIff2 n1 hno h hfin hW'
  have hSubsetX := subset_of_closed3 hDataZ.1
  obtain ⟨γ, hγ, hTranslateSubset⟩ := exists_translate_containing n1 hno hfin hDataZ hV ((subset_saturation h hSubsetX).trans hsub)
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨a γ⁻¹ '' Z, optimal_image h hfin hγ' hDataZ, ?_, saturation_image h hγ' hSubsetX⟩
  calc a γ⁻¹ '' Z ⊆ a γ⁻¹ '' (a γ '' V) := image_mono hTranslateSubset
    _ = V := image_inv_image2 h hγ (subset_of_closed3 hV)

lemma dim_lt_of_ssubset (hClosedIff2 : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W)
    (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X) (hfin : FiniteOrbitClosed2 a Γ X 𝓕) {W' V' : Set A}
    (hW' : Subvariety2 X 𝓕' W')
    (hV' : Subvariety2 X 𝓕' V') (hWV : W' ⊂ V') : dim X 𝓕 W' < dim X 𝓕 V' := by
  obtain ⟨Y, hY, rfl⟩ := exists_preimage_optimal hClosedIff2 n1 hno h hfin hV'
  obtain ⟨W, hW, hWY, rfl⟩ := exists_optimal_component_lift hClosedIff2 n1 hno h hfin hW' hY.1 hWV.subset
  have hWNeY : W ≠ Y := by
    rintro rfl
    exact hWV.ne rfl
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 W hW).2 Y hY (ssubset_iff_subset_ne.2 ⟨hWY, hWNeY⟩)
  unfold dim at hlt ⊢
  rwa [chains_saturation n1 hno h hfin hW, chains_saturation n1 hno h hfin hY]

lemma chains_eq_of_saturated (hClosedIff2 : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W)
    (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X) (hfin : FiniteOrbitClosed2 a Γ X 𝓕) {W : Set A}
    (hW : hom_isSaturated a Γ W ⊆ W) :
    chains2 X 𝓕' W = chains2 X 𝓕 W := by
  apply Subset.antisymm
  · rintro n ⟨c, hc, hChain13⟩
    have hd : StrictMono fun i => dim X 𝓕 (c i) := fun i j hij =>
      dim_lt_of_ssubset hClosedIff2 n1 hno h hfin (hChain13 i).1 (hChain13 j).1 (hc hij)
    have key : ∀ k (hk : k < n + 1), k ≤ dim X 𝓕 (c ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro hk
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (hd (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))))
    obtain ⟨Y, hY, hImageEq⟩ := exists_preimage_optimal hClosedIff2 n1 hno h hfin (hChain13 (Fin.last n)).1
    have hdim : dim X 𝓕 (c (Fin.last n)) = dim X 𝓕 Y := by
      unfold dim
      rw [← hImageEq, chains_saturation n1 hno h hfin hY]
    have hYW : Y ⊆ W := (subset_saturation h (subset_of_closed3 hY.1)).trans (hImageEq ▸ (hChain13 _).2)
    refine chains_downward_closed (key n (Nat.lt_succ_self n)) ?_
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hdim]
    exact chains_mono hYW ((n1 A X 𝓕 hno).2.2.2.2 Y hY).1.1
  · rintro n ⟨c, hc, hChain13⟩
    exact ⟨fun i => hom_isSaturated a Γ (c i),
      fun i j hij => saturation_ssubset n1 hno h hfin (hChain13 i).1 (hChain13 j).1 (hc hij),
      fun i => ⟨optimal_saturation hClosedIff2 n1 hno h hfin (hChain13 i).1, (saturation_mono (hChain13 i).2).trans hW⟩⟩

lemma dim_saturation (hClosedIff2 : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W)
    (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X) (hfin : FiniteOrbitClosed2 a Γ X 𝓕) {W : Set A}
    (hW : Subvariety2 X 𝓕 W) : dim X 𝓕' (hom_isSaturated a Γ W) = dim X 𝓕 W := by
  have hWSat := subset_of_closed3 hW.1
  unfold dim
  rw [chains_eq_of_saturated hClosedIff2 n1 hno h hfin (saturation_idem h hWSat).subset,
    chains_saturation n1 hno h hfin hW]

lemma dim_image2 (h : isActionOn a Γ X) (hfin : FiniteOrbitClosed2 a Γ X 𝓕) {γ : G} (hγ : γ ∈ Γ)
    {W : Set A} (hW : W ⊆ X) : dim X 𝓕 (a γ '' W) = dim X 𝓕 W := by
  unfold dim
  congr 1
  refine Subset.antisymm (chains_image_subset2 h hfin hγ hW) ?_
  have := chains_image_subset2 (𝓕 := 𝓕) h hfin (Γ.inv_mem hγ) (image_subset3 h hγ hW)
  rwa [image_inv_image2 h hγ hW] at this

lemma sectionMassDefect_saturation (hClosedIff2 : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W)
    (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X) (hfin : FiniteOrbitClosed2 a Γ X 𝓕)
    {SpecialSet2 isSpecial : Set A → Prop}
    (hSpecialInvariant : ∀ S, SpecialSet2 S → ∀ γ ∈ Γ, SpecialSet2 (a γ '' S))
    (hSpecialIff2 : ∀ S', isSpecial S' ↔ ∃ S, SpecialSet2 S ∧ S' = hom_isSaturated a Γ S) (hs : hasSpecialClosure X 𝓕 SpecialSet2) {W : Set A}
    (hW : Subvariety2 X 𝓕 W) : sectionMassDefect X 𝓕' isSpecial (hom_isSaturated a Γ W) = sectionMassDefect X 𝓕 SpecialSet2 W := by
  have hWSat := subset_of_closed3 hW.1
  have hDimSetEq : {n | ∃ S', isSpecial S' ∧ hom_isSaturated a Γ W ⊆ S' ∧ dim X 𝓕' S' = n} =
      {n | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} := by
    ext n
    constructor
    · rintro ⟨S', hS', hImageWSubset, rfl⟩
      obtain ⟨S, hS, rfl⟩ := (hSpecialIff2 S').1 hS'
      have hSProperty := hs.1 S hS
      obtain ⟨γ, hγ, hSubLe6⟩ :=
        exists_translate_containing n1 hno hfin hW hSProperty.1 ((subset_saturation h hWSat).trans hImageWSubset)
      exact ⟨a γ '' S, hSpecialInvariant S hS γ hγ, hSubLe6, by
        rw [dim_image2 h hfin hγ (subset_of_closed3 hSProperty.1), dim_saturation hClosedIff2 n1 hno h hfin hSProperty]⟩
    · rintro ⟨S, hS, hSubLe6, rfl⟩
      exact ⟨hom_isSaturated a Γ S, (hSpecialIff2 _).2 ⟨S, hS, rfl⟩, saturation_mono hSubLe6,
        dim_saturation hClosedIff2 n1 hno h hfin (hs.1 S hS)⟩
  unfold sectionMassDefect
  rw [hDimSetEq, dim_saturation hClosedIff2 n1 hno h hfin hW]

theorem exists_optimal_lift_of_saturated (hClosedIff2 : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W)
    (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X) (hfin : FiniteOrbitClosed2 a Γ X 𝓕) {SpecialSet2 isSpecial : Set A → Prop}
    (hSpecialInvariant : ∀ S, SpecialSet2 S → ∀ γ ∈ Γ, SpecialSet2 (a γ '' S))
    (hSpecialIff2 : ∀ S', isSpecial S' ↔ ∃ S, SpecialSet2 S ∧ S' = hom_isSaturated a Γ S) (hs : hasSpecialClosure X 𝓕 SpecialSet2) {V W' : Set A}
    (hV : Closed2 X 𝓕' V) (hW' : Optimal2 X 𝓕' isSpecial V W') :
    (∃ W, Optimal2 X 𝓕 SpecialSet2 V W ∧ hom_isSaturated a Γ W = W' ∧
      ∀ S, IsLeast {S | SpecialSet2 S ∧ W ⊆ S} S → IsLeast {S | isSpecial S ∧ W' ⊆ S} (hom_isSaturated a Γ S)) ∧
    ∀ τ ∈ W', ∃ W, Optimal2 X 𝓕 SpecialSet2 V W ∧ τ ∈ W ∧ dim X 𝓕 W = dim X 𝓕' W' := by
  obtain ⟨Y, hY, rfl⟩ := exists_preimage_optimal hClosedIff2 n1 hno h hfin hW'.1
  have key : ∀ W, Subvariety2 X 𝓕 W → hom_isSaturated a Γ W = hom_isSaturated a Γ Y → Optimal2 X 𝓕 SpecialSet2 V W := fun W hW e => by
    refine ⟨hW, (subset_saturation h (subset_of_closed3 hW.1)).trans (e ▸ hW'.2.1), fun U hU hWU hUV => ?_⟩
    have := hW'.2.2 (hom_isSaturated a Γ U) (optimal_saturation hClosedIff2 n1 hno h hfin hU)
      (e ▸ saturation_ssubset n1 hno h hfin hW hU hWU) (((hClosedIff2 V).1 hV).2 ▸ saturation_mono hUV)
    rwa [← e, sectionMassDefect_saturation hClosedIff2 n1 hno h hfin hSpecialInvariant hSpecialIff2 hs hW,
      sectionMassDefect_saturation hClosedIff2 n1 hno h hfin hSpecialInvariant hSpecialIff2 hs hU] at this
  have hYX := subset_of_closed3 hY.1
  refine ⟨⟨Y, key Y hY rfl, rfl, ?_⟩, ?_⟩
  · rintro S ⟨⟨hS, hSProp⟩, hSNot⟩
    refine ⟨⟨(hSpecialIff2 _).2 ⟨S, hS, rfl⟩, saturation_mono hSProp⟩, ?_⟩
    rintro S' ⟨hS', hImageSubset⟩
    obtain ⟨T, hT, rfl⟩ := (hSpecialIff2 S').1 hS'
    obtain ⟨γ, hγ, hGammaEq⟩ := exists_translate_containing n1 hno hfin hY (hs.1 T hT).1 ((subset_saturation h hYX).trans hImageSubset)
    exact (saturation_mono (hSNot ⟨hSpecialInvariant T hT γ hγ, hGammaEq⟩)).trans (saturation_image h hγ (subset_of_closed3 (hs.1 T hT).1)).subset
  · rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
    exact ⟨_, key _ (optimal_image h hfin hγ hY) (saturation_image h hγ hYX), ⟨τ, hτ, rfl⟩, by
      rw [dim_image2 h hfin hγ hYX, dim_saturation hClosedIff2 n1 hno h hfin hY]⟩

end GrowthBounds.FixedField
