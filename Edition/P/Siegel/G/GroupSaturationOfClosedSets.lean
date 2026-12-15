/- Reading edition
Studies orbit saturation of closed sets under a group action preserving a Noetherian
closed-set structure, showing saturations are closed, irreducibles lift, and dimension,
chains and special defect pass to invariant closed sets.
-/

import Mathlib
import P.Siegel.A.AbstractAtypicalIntersectionFramework
set_option autoImplicit false

namespace Siegel2.F

open Set

variable {A G : Type} [Group G] {a : G → A → A} {Γ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

private def isActionOn (a : G → A → A) (Γ : Subgroup G) (X : Set A) : Prop :=
  ∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)

private def closedOrbitsFinite (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ W, Closed2 X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, Closed2 X 𝓕 (a γ '' W)

private lemma act_mem (h : isActionOn a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) : a γ τ ∈ X :=
  ((h τ hτ).2 γ hγ).1

private lemma act_inv_act3 (h : isActionOn a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) :
    a γ⁻¹ (a γ τ) = τ := by
  have := ((h τ hτ).2 γ hγ).2 γ⁻¹ (inv_mem hγ)
  rw [inv_mul_cancel, (h τ hτ).1] at this
  exact this.symm

private lemma act_image_subset (h : isActionOn a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A}
    (hW : W ⊆ X) :
    a γ '' W ⊆ X := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact act_mem h hγ (hW hτ)

private lemma inv_act_image_act_image (h : isActionOn a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ⁻¹ '' (a γ '' W) = W := by
  rw [image_image]
  conv_rhs => rw [← image_id W]
  exact image_congr fun τ hτ => act_inv_act3 h hγ (hW hτ)

private lemma act_image_inv_act_image (h : isActionOn a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ '' (a γ⁻¹ '' W) = W := by
  have := inv_act_image_act_image h (inv_mem hγ) hW
  rwa [inv_inv] at this

private lemma subset_saturate (h : isActionOn a Γ X) {W : Set A} (hW : W ⊆ X) : W ⊆ hom_isSaturated a Γ W :=
  fun τ hτ => ⟨1, Γ.one_mem, τ, hτ, (h τ (hW hτ)).1.symm⟩

private lemma saturation_mono4 {W W' : Set A} (hW : W ⊆ W') : hom_isSaturated a Γ W ⊆ hom_isSaturated a Γ W' := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact ⟨γ, hγ, τ, hW hτ, rfl⟩

private lemma saturate_subset (h : isActionOn a Γ X) {W : Set A} (hW : W ⊆ X) : hom_isSaturated a Γ W ⊆ X := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact act_mem h hγ (hW hτ)

private lemma saturation_idem3 (h : isActionOn a Γ X) {W : Set A} (hW : W ⊆ X) :
    hom_isSaturated a Γ (hom_isSaturated a Γ W) = hom_isSaturated a Γ W := by
  refine subset_antisymm ?_ (subset_saturate h (saturate_subset h hW))
  rintro _ ⟨δ, hδ, _, ⟨γ, hγ, τ, hτ, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩

private lemma saturate_act_image (h : isActionOn a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    hom_isSaturated a Γ (a γ '' W) = hom_isSaturated a Γ W := by
  apply subset_antisymm
  · rintro _ ⟨δ, hδ, _, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩
  · rintro _ ⟨δ, hδ, τ, hτ, rfl⟩
    refine ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), a γ τ, ⟨τ, hτ, rfl⟩, ?_⟩
    rw [((h (a γ τ) (act_mem h hγ (hW hτ))).2 γ⁻¹ (inv_mem hγ)).2 δ hδ, act_inv_act3 h hγ (hW hτ)]

private lemma saturate_eq_sUnion_images (W : Set A) : hom_isSaturated a Γ W = ⋃₀ {Y | ∃ γ ∈ Γ, Y = a γ '' W} := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨a γ '' W, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', hτ', rfl⟩

private lemma saturate_union (Y Z : Set A) : hom_isSaturated a Γ (Y ∪ Z) = hom_isSaturated a Γ Y ∪ hom_isSaturated a Γ Z := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ' | hτ', rfl⟩
    exacts [Or.inl ⟨γ, hγ, τ', hτ', rfl⟩, Or.inr ⟨γ, hγ, τ', hτ', rfl⟩]
  · rintro (⟨γ, hγ, τ', hτ', rfl⟩ | ⟨γ, hγ, τ', hτ', rfl⟩)
    exacts [⟨γ, hγ, τ', Or.inl hτ', rfl⟩, ⟨γ, hγ, τ', Or.inr hτ', rfl⟩]

private lemma saturate_empty : hom_isSaturated a Γ (∅ : Set A) = ∅ := by
  ext τ
  constructor
  · rintro ⟨_, _, _, hτ, _⟩
    exact hτ.elim
  · intro hτ
    exact hτ.elim

private lemma subset_of_closed3 {W : Set A} (hW : Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma irreducible_subset_of_finite_cover (hempty : Closed2 X 𝓕 ∅)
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

private lemma chains_mono {W W' : Set A} (hW : W ⊆ W') : chains2 X 𝓕 W ⊆ chains2 X 𝓕 W' := by
  rintro n ⟨c, hc, hc'⟩
  exact ⟨c, hc, fun i => ⟨(hc' i).1, (hc' i).2.trans hW⟩⟩

private lemma mem_chains_of_le {W : Set A} {m n : ℕ} (hmn : m ≤ n) (hn : n ∈ chains2 X 𝓕 W) :
    m ∈ chains2 X 𝓕 W := by
  obtain ⟨c, hc, hc'⟩ := hn
  exact ⟨c ∘ Fin.castLE (by omega), hc.comp (Fin.strictMono_castLE _), fun i => hc' _⟩

private lemma irreducible_act_image (h : isActionOn a Γ X) (hfin : closedOrbitsFinite a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : Subvariety2 X 𝓕 W) : Subvariety2 X 𝓕 (a γ '' W) := by
  have hWSat := subset_of_closed3 hW.1
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨(hfin W hW.1).2 γ hγ, hW.2.1.image _, fun Y Z hY hDataZ hsub => ?_⟩
  have hWSubsetUnion : W ⊆ a γ⁻¹ '' Y ∪ a γ⁻¹ '' Z := by
    intro w hw
    have hw' := act_inv_act3 h hγ (hWSat hw)
    rcases hsub (mem_image_of_mem _ hw) with hy | hy
    · exact Or.inl ⟨_, hy, hw'⟩
    · exact Or.inr ⟨_, hy, hw'⟩
  rcases hW.2.2 _ _ ((hfin Y hY).2 _ hγ') ((hfin Z hDataZ).2 _ hγ') hWSubsetUnion with hWY | hZSpec19
  · exact Or.inl ((image_mono hWY).trans (act_image_inv_act_image h hγ (subset_of_closed3 hY)).subset)
  · exact Or.inr ((image_mono hZSpec19).trans (act_image_inv_act_image h hγ (subset_of_closed3 hDataZ)).subset)

private lemma chains_act_image_subset (h : isActionOn a Γ X) (hfin : closedOrbitsFinite a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) : chains2 X 𝓕 (a γ '' W) ⊆ chains2 X 𝓕 W := by
  rintro n ⟨c, hc, hChain13⟩
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hChainSubsetX : ∀ i, c i ⊆ X := fun i => (hChain13 i).2.trans (act_image_subset h hγ hW)
  refine ⟨fun i => a γ⁻¹ '' c i, fun i j hij => ?_,
    fun i => ⟨irreducible_act_image h hfin hγ' (hChain13 i).1, ?_⟩⟩
  · refine lt_of_le_of_ne (image_mono (hc hij).le) fun heq => (hc hij).ne ?_
    have heq' : a γ⁻¹ '' c i = a γ⁻¹ '' c j := heq
    calc c i = a γ '' (a γ⁻¹ '' c i) := (act_image_inv_act_image h hγ (hChainSubsetX i)).symm
      _ = a γ '' (a γ⁻¹ '' c j) := by rw [heq']
      _ = c j := act_image_inv_act_image h hγ (hChainSubsetX j)
  · exact (image_mono (hChain13 i).2).trans (inv_act_image_act_image h hγ hW).subset

private lemma closed_saturate (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (hfin : closedOrbitsFinite a Γ X 𝓕) {W : Set A}
    (hW : Closed2 X 𝓕 W) : Closed2 X 𝓕 (hom_isSaturated a Γ W) := by
  rw [saturate_eq_sUnion_images]
  refine ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 ?_).1
  rintro Y ⟨γ, hγ, rfl⟩
  exact (hfin W hW).2 γ hγ

private lemma exists_translate_containing (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (hfin : closedOrbitsFinite a Γ X 𝓕)
    {Z W : Set A} (hDataZ : Subvariety2 X 𝓕 Z) (hW : Closed2 X 𝓕 W) (hZW : Z ⊆ hom_isSaturated a Γ W) :
    ∃ γ ∈ Γ, Z ⊆ a γ '' W := by
  have hClosed4 : ∀ Y ∈ {Y | ∃ γ ∈ Γ, Y = a γ '' W}, Closed2 X 𝓕 Y := by
    rintro Y ⟨γ, hγ, rfl⟩
    exact (hfin W hW).2 γ hγ
  obtain ⟨Y, ⟨γ, hγ, rfl⟩, hY⟩ :=
    ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 hClosed4).2 Z hDataZ (by rwa [← saturate_eq_sUnion_images])
  exact ⟨γ, hγ, hY⟩

private lemma chains_saturate_eq (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X)
    (hfin : closedOrbitsFinite a Γ X 𝓕) {Z : Set A} (hDataZ : Subvariety2 X 𝓕 Z) :
    chains2 X 𝓕 (hom_isSaturated a Γ Z) = chains2 X 𝓕 Z := by
  refine Subset.antisymm ?_ (chains_mono (subset_saturate h (subset_of_closed3 hDataZ.1)))
  rintro n ⟨c, hc, hChainEnd⟩
  obtain ⟨γ, hγ, hlast⟩ :=
    exists_translate_containing n1 hno hfin (hChainEnd (Fin.last n)).1 hDataZ.1 (hChainEnd (Fin.last n)).2
  exact chains_act_image_subset h hfin hγ (subset_of_closed3 hDataZ.1)
    ⟨c, hc, fun i => ⟨(hChainEnd i).1, (hc.monotone (Fin.le_last i)).trans hlast⟩⟩

private lemma saturate_strict_mono (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X)
    (hfin : closedOrbitsFinite a Γ X 𝓕) {Y Z : Set A} (hY : Subvariety2 X 𝓕 Y) (hDataZ : Subvariety2 X 𝓕 Z)
    (hSSubset4 : Y ⊂ Z) : hom_isSaturated a Γ Y ⊂ hom_isSaturated a Γ Z := by
  refine lt_of_le_of_ne (saturation_mono4 hSSubset4.le) fun heq => ?_
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 Y hY).2 Z hDataZ hSSubset4
  have hc : chains2 X 𝓕 Y = chains2 X 𝓕 Z := by
    rw [← chains_saturate_eq n1 hno h hfin hY, ← chains_saturate_eq n1 hno h hfin hDataZ, heq]
  have hd : dim X 𝓕 Y = dim X 𝓕 Z := by simp only [dim, hc]
  omega

private lemma irreducible_saturate_invariant (hClosedIff : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W)
    (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X) (hfin : closedOrbitsFinite a Γ X 𝓕) {W : Set A}
    (hW : Subvariety2 X 𝓕 W) :
    Subvariety2 X 𝓕' (hom_isSaturated a Γ W) := by
  have hWSat := subset_of_closed3 hW.1
  refine ⟨(hClosedIff _).2 ⟨closed_saturate n1 hno hfin hW.1, saturation_idem3 h hWSat⟩,
    hW.2.1.mono (subset_saturate h hWSat), ?_⟩
  intro Y Z hY hDataZ hsub
  rw [hClosedIff] at hY hDataZ
  rcases hW.2.2 Y Z hY.1 hDataZ.1 ((subset_saturate h hWSat).trans hsub) with hWY | hZSpec19
  · left
    rw [← hY.2]
    exact saturation_mono4 hWY
  · right
    rw [← hDataZ.2]
    exact saturation_mono4 hZSpec19

private lemma exists_irreducible_lift (hClosedIff : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W)
    (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X) (hfin : closedOrbitsFinite a Γ X 𝓕) {W' : Set A}
    (hW' : Subvariety2 X 𝓕' W') :
    ∃ Y, Subvariety2 X 𝓕 Y ∧ hom_isSaturated a Γ Y = W' := by
  obtain ⟨hClosed4, hst⟩ := (hClosedIff W').1 hW'.1
  have hEmpty : Closed2 X 𝓕' ∅ := (hClosedIff ∅).2 ⟨hno.empty, saturate_empty⟩
  have hClosedUnion2 : ∀ Y Z, Closed2 X 𝓕' Y → Closed2 X 𝓕' Z → Closed2 X 𝓕' (Y ∪ Z) := fun Y Z hY hDataZ => by
    rw [hClosedIff] at hY hDataZ ⊢
    exact ⟨hno.union _ _ hY.1 hDataZ.1, by rw [saturate_union, hY.2, hDataZ.2]⟩
  obtain ⟨hCoverFinite, hcover⟩ := (n1 A X 𝓕 hno).2.1 W' hClosed4
  set maximalSets := {Y | Maximal (fun Y => Subvariety2 X 𝓕 Y ∧ Y ⊆ W') Y}
  have hMaximalSetsSpec : ∀ Y ∈ maximalSets, Subvariety2 X 𝓕 Y ∧ Y ⊆ W' := fun Y hY =>
    Maximal.prop (P := fun Y => Subvariety2 X 𝓕 Y ∧ Y ⊆ W') hY
  have hsub : W' ⊆ ⋃₀ (hom_isSaturated a Γ '' maximalSets) := by
    intro x hx
    rw [hcover] at hx
    obtain ⟨Y, hY, hXMemY⟩ := hx
    exact ⟨hom_isSaturated a Γ Y, mem_image_of_mem _ hY, subset_saturate h (subset_of_closed3 (hMaximalSetsSpec Y hY).1.1) hXMemY⟩
  have hImageProperty : ∀ Y' ∈ hom_isSaturated a Γ '' maximalSets, Closed2 X 𝓕' Y' := by
    rintro _ ⟨Y, hY, rfl⟩
    exact (hClosedIff _).2 ⟨closed_saturate n1 hno hfin (hMaximalSetsSpec Y hY).1.1,
      saturation_idem3 h (subset_of_closed3 (hMaximalSetsSpec Y hY).1.1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, hImageCover⟩ :=
    irreducible_subset_of_finite_cover hEmpty hClosedUnion2 hW' (hCoverFinite.image _) hImageProperty hsub
  refine ⟨Y, (hMaximalSetsSpec Y hY).1, Subset.antisymm ?_ hImageCover⟩
  calc hom_isSaturated a Γ Y ⊆ hom_isSaturated a Γ W' := saturation_mono4 (hMaximalSetsSpec Y hY).2
    _ = W' := hst

private lemma exists_irreducible_lift_subset (hClosedIff : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W)
    (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X) (hfin : closedOrbitsFinite a Γ X 𝓕) {W' V : Set A}
    (hW' : Subvariety2 X 𝓕' W') (hV : Closed2 X 𝓕 V)
    (hsub : W' ⊆ hom_isSaturated a Γ V) : ∃ W, Subvariety2 X 𝓕 W ∧ W ⊆ V ∧ hom_isSaturated a Γ W = W' := by
  obtain ⟨Z, hDataZ, rfl⟩ := exists_irreducible_lift hClosedIff n1 hno h hfin hW'
  have hSubsetX := subset_of_closed3 hDataZ.1
  obtain ⟨γ, hγ, hTranslateSubset⟩ := exists_translate_containing n1 hno hfin hDataZ hV ((subset_saturate h hSubsetX).trans hsub)
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨a γ⁻¹ '' Z, irreducible_act_image h hfin hγ' hDataZ, ?_, saturate_act_image h hγ' hSubsetX⟩
  calc a γ⁻¹ '' Z ⊆ a γ⁻¹ '' (a γ '' V) := image_mono hTranslateSubset
    _ = V := inv_act_image_act_image h hγ (subset_of_closed3 hV)

private lemma dim_strictMono_of_ssubset (hClosedIff : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W)
    (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X) (hfin : closedOrbitsFinite a Γ X 𝓕) {W' V' : Set A}
    (hW' : Subvariety2 X 𝓕' W')
    (hV' : Subvariety2 X 𝓕' V') (hWV : W' ⊂ V') : dim X 𝓕 W' < dim X 𝓕 V' := by
  obtain ⟨Y, hY, rfl⟩ := exists_irreducible_lift hClosedIff n1 hno h hfin hV'
  obtain ⟨W, hW, hWY, rfl⟩ := exists_irreducible_lift_subset hClosedIff n1 hno h hfin hW' hY.1 hWV.subset
  have hNonzero : W ≠ Y := by
    rintro rfl
    exact hWV.ne rfl
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 W hW).2 Y hY (ssubset_iff_subset_ne.2 ⟨hWY, hNonzero⟩)
  unfold dim at hlt ⊢
  rwa [chains_saturate_eq n1 hno h hfin hW, chains_saturate_eq n1 hno h hfin hY]

private lemma chains_invariant_eq (hClosedIff : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W)
    (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X) (hfin : closedOrbitsFinite a Γ X 𝓕) {W : Set A}
    (hW : hom_isSaturated a Γ W ⊆ W) :
    chains2 X 𝓕' W = chains2 X 𝓕 W := by
  apply Subset.antisymm
  · rintro n ⟨c, hc, hChain13⟩
    have hd : StrictMono fun i => dim X 𝓕 (c i) := fun i j hij =>
      dim_strictMono_of_ssubset hClosedIff n1 hno h hfin (hChain13 i).1 (hChain13 j).1 (hc hij)
    have key : ∀ k (hk : k < n + 1), k ≤ dim X 𝓕 (c ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro hk
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (hd (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))))
    obtain ⟨Y, hY, hImageEq⟩ := exists_irreducible_lift hClosedIff n1 hno h hfin (hChain13 (Fin.last n)).1
    have hdim : dim X 𝓕 (c (Fin.last n)) = dim X 𝓕 Y := by
      unfold dim
      rw [← hImageEq, chains_saturate_eq n1 hno h hfin hY]
    have hYW : Y ⊆ W := (subset_saturate h (subset_of_closed3 hY.1)).trans (hImageEq ▸ (hChain13 _).2)
    refine mem_chains_of_le (key n (Nat.lt_succ_self n)) ?_
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hdim]
    exact chains_mono hYW ((n1 A X 𝓕 hno).2.2.2.2 Y hY).1.1
  · rintro n ⟨c, hc, hChain13⟩
    exact ⟨fun i => hom_isSaturated a Γ (c i),
      fun i j hij => saturate_strict_mono n1 hno h hfin (hChain13 i).1 (hChain13 j).1 (hc hij),
      fun i => ⟨irreducible_saturate_invariant hClosedIff n1 hno h hfin (hChain13 i).1, (saturation_mono4 (hChain13 i).2).trans hW⟩⟩

private lemma dim_saturate_eq (hClosedIff : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W)
    (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X) (hfin : closedOrbitsFinite a Γ X 𝓕) {W : Set A}
    (hW : Subvariety2 X 𝓕 W) : dim X 𝓕' (hom_isSaturated a Γ W) = dim X 𝓕 W := by
  have hWSat := subset_of_closed3 hW.1
  unfold dim
  rw [chains_invariant_eq hClosedIff n1 hno h hfin (saturation_idem3 h hWSat).subset,
    chains_saturate_eq n1 hno h hfin hW]

private lemma dim_act_image (h : isActionOn a Γ X) (hfin : closedOrbitsFinite a Γ X 𝓕) {γ : G} (hγ : γ ∈ Γ)
    {W : Set A} (hW : W ⊆ X) : dim X 𝓕 (a γ '' W) = dim X 𝓕 W := by
  unfold dim
  congr 1
  refine Subset.antisymm (chains_act_image_subset h hfin hγ hW) ?_
  have := chains_act_image_subset (𝓕 := 𝓕) h hfin (Γ.inv_mem hγ) (act_image_subset h hγ hW)
  rwa [inv_act_image_act_image h hγ hW] at this

private lemma defect_saturate_eq (hClosedIff : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ hom_isSaturated a Γ W = W)
    (n1 : hNPos4) (hno : NoetherianClosedSystem X 𝓕) (h : isActionOn a Γ X) (hfin : closedOrbitsFinite a Γ X 𝓕)
    {SpecialSet2 isSpecial : Set A → Prop}
    (hSpecialInv : ∀ S, SpecialSet2 S → ∀ γ ∈ Γ, SpecialSet2 (a γ '' S))
    (hSpecialIff : ∀ S', isSpecial S' ↔ ∃ S, SpecialSet2 S ∧ S' = hom_isSaturated a Γ S) (hs : hasSpecialClosure X 𝓕 SpecialSet2) {W : Set A}
    (hW : Subvariety2 X 𝓕 W) : sectionMassDefect X 𝓕' isSpecial (hom_isSaturated a Γ W) = sectionMassDefect X 𝓕 SpecialSet2 W := by
  have hWSat := subset_of_closed3 hW.1
  have hDimSetEq : {n | ∃ S', isSpecial S' ∧ hom_isSaturated a Γ W ⊆ S' ∧ dim X 𝓕' S' = n} =
      {n | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} := by
    ext n
    constructor
    · rintro ⟨S', hS', hImageWSubset, rfl⟩
      obtain ⟨S, hS, rfl⟩ := (hSpecialIff S').1 hS'
      have hSProperty := hs.1 S hS
      obtain ⟨γ, hγ, hSubLe6⟩ :=
        exists_translate_containing n1 hno hfin hW hSProperty.1 ((subset_saturate h hWSat).trans hImageWSubset)
      exact ⟨a γ '' S, hSpecialInv S hS γ hγ, hSubLe6, by
        rw [dim_act_image h hfin hγ (subset_of_closed3 hSProperty.1), dim_saturate_eq hClosedIff n1 hno h hfin hSProperty]⟩
    · rintro ⟨S, hS, hSubLe6, rfl⟩
      exact ⟨hom_isSaturated a Γ S, (hSpecialIff _).2 ⟨S, hS, rfl⟩, saturation_mono4 hSubLe6,
        dim_saturate_eq hClosedIff n1 hno h hfin (hs.1 S hS)⟩
  unfold sectionMassDefect
  rw [hDimSetEq, dim_saturate_eq hClosedIff n1 hno h hfin hW]

end Siegel2.F

theorem Siegel2.F.invariant_closed_structure_transfer : Siegel2.F.hNPos4 → Siegel2.F.QuotientByGroupTransfer := by
  intro n1 A G _ a Γ X 𝓕 𝓕' SpecialSet2 isSpecial hno h hfin hClosedIff hSpecialInv hSpecialIff hs
  have hEmpty : Closed2 X 𝓕' ∅ := (hClosedIff ∅).2 ⟨hno.empty, saturate_empty⟩
  have hClosedUnion2 : ∀ Y Z, Closed2 X 𝓕' Y → Closed2 X 𝓕' Z → Closed2 X 𝓕' (Y ∪ Z) := fun Y Z hY hDataZ => by
    rw [hClosedIff] at hY hDataZ ⊢
    exact ⟨hno.union _ _ hY.1 hDataZ.1, by rw [saturate_union, hY.2, hDataZ.2]⟩
  have hX : chains2 X 𝓕' X = chains2 X 𝓕 X :=
    chains_invariant_eq hClosedIff n1 hno h hfin (saturate_subset h subset_rfl)
  refine ⟨⟨hEmpty, hClosedUnion2, fun 𝒞 hNonzero h𝒞 => hno.wf 𝒞 hNonzero fun Y hY => ((hClosedIff Y).1 (h𝒞 Y hY)).1,
    hX ▸ hno.bdd⟩, fun W hW => irreducible_saturate_invariant hClosedIff n1 hno h hfin hW, hX, ?_, ?_⟩
  · refine ⟨fun S' hS' => ?_, fun W' hW' => ?_⟩
    · obtain ⟨S, hS, rfl⟩ := (hSpecialIff S').1 hS'
      exact irreducible_saturate_invariant hClosedIff n1 hno h hfin (hs.1 S hS)
    · obtain ⟨Y, hY, rfl⟩ := exists_irreducible_lift hClosedIff n1 hno h hfin hW'
      obtain ⟨S, ⟨hS, hSSubset⟩, hSWitness⟩ := hs.2 Y hY
      refine ⟨hom_isSaturated a Γ S, ⟨(hSpecialIff _).2 ⟨S, hS, rfl⟩, saturation_mono4 hSSubset⟩, ?_⟩
      rintro S' ⟨hS', hImageSubset⟩
      obtain ⟨T, hT, rfl⟩ := (hSpecialIff S').1 hS'
      have hTSubsetX : T ⊆ X := subset_of_closed3 (hs.1 T hT).1
      obtain ⟨γ, hγ, hTranslateSubset2⟩ := exists_translate_containing n1 hno hfin hY (hs.1 T hT).1
        ((subset_saturate h (subset_of_closed3 hY.1)).trans hImageSubset)
      calc hom_isSaturated a Γ S ⊆ hom_isSaturated a Γ (a γ '' T) := saturation_mono4 (hSWitness ⟨hSpecialInv T hT γ hγ, hTranslateSubset2⟩)
        _ = hom_isSaturated a Γ T := saturate_act_image h hγ hTSubsetX
  · intro hInput V' hV'
    obtain ⟨V, hV, rfl⟩ := exists_irreducible_lift hClosedIff n1 hno h hfin hV'
    refine ((hInput V hV).image (hom_isSaturated a Γ)).subset ?_
    rintro W' ⟨hW', hWSubsetV, hmax⟩
    obtain ⟨W, hW, hWV, rfl⟩ := exists_irreducible_lift_subset hClosedIff n1 hno h hfin hW' hV.1 hWSubsetV
    refine ⟨W, ⟨hW, hWV, fun U hU hWU hUV => ?_⟩, rfl⟩
    have := hmax (hom_isSaturated a Γ U) (irreducible_saturate_invariant hClosedIff n1 hno h hfin hU)
      (saturate_strict_mono n1 hno h hfin hW hU hWU) (saturation_mono4 hUV)
    rwa [defect_saturate_eq hClosedIff n1 hno h hfin hSpecialInv hSpecialIff hs hW,
      defect_saturate_eq hClosedIff n1 hno h hfin hSpecialInv hSpecialIff hs hU] at this
