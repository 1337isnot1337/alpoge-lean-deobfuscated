/- Reading edition
Proves permutation invariance of normal crossings and uses compatible coordinate charts to
lift a center from a hypersurface to the ambient scheme with its full boundary.
-/

import Mathlib
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

section Perm

variable {X : Scheme.{u}} {k : Type u} [Field k]

private def shiftWithZero (f : ℕ → ℕ) (i : ℕ) : ℕ := if i = 0 then 0 else f (i - 1) + 1

private def swapFirstTwoIndices (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else i

private theorem shiftIndexSucc_injective {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (shiftWithZero f) := by
  intro i i' hii
  simp only [shiftWithZero] at hii
  by_cases h1 : i = 0
  · by_cases h2 : i' = 0
    · omega
    · rw [if_pos h1, if_neg h2] at hii
      omega
  · by_cases h2 : i' = 0
    · rw [if_neg h1, if_pos h2] at hii
      omega
    · rw [if_neg h1, if_neg h2] at hii
      have h3 : f (i - 1) = f (i' - 1) := by omega
      have h4 := hf h3
      omega

private theorem swapFirstTwoIndices_injective : Function.Injective swapFirstTwoIndices := by
  intro i i' hii
  simp only [swapFirstTwoIndices] at hii
  split_ifs at hii <;> omega

private theorem exists_injective_reindex_of_perm {α : Type*} {l l' : List α} (hp : l.Perm l') :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i : ℕ, l'[i]? = l[f i]? := by
  induction hp with
  | nil => exact ⟨id, Function.injective_id, fun i => by simp⟩
  | cons _b _hq ih =>
      obtain ⟨f, hfinj, hfSpec3⟩ := ih
      refine ⟨shiftWithZero f, shiftIndexSucc_injective hfinj, ?_⟩
      intro i
      simp only [shiftWithZero]
      by_cases h1 : i = 0
      · subst h1
        simp
      · rw [if_neg h1]
        obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 1 := ⟨i - 1, by omega⟩
        simpa using hfSpec3 j
  | swap _u _v _t =>
      refine ⟨swapFirstTwoIndices, swapFirstTwoIndices_injective, ?_⟩
      intro i
      simp only [swapFirstTwoIndices]
      by_cases h1 : i = 0
      · subst h1
        simp
      · by_cases h2 : i = 1
        · subst h2
          simp
        · rw [if_neg h1, if_neg h2]
          obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 2 := ⟨i - 2, by omega⟩
          simp
  | trans hSecondAux4 hTransRight ih₁ ih₂ =>
      obtain ⟨f₁, hf₁, hg₁⟩ := ih₁
      obtain ⟨f₂, hf₂, hg₂⟩ := ih₂
      refine ⟨fun i => f₁ (f₂ i), ?_, ?_⟩
      · intro i i' hii
        exact hf₂ (hf₁ hii)
      · intro i
        rw [hg₂ i]
        exact hg₁ (f₂ i)

theorem hasNormalCrossingsAt_of_perm (p : X ⟶ Spec (CommRingCat.of k))
    {E E' : List X.IdealSheafData} (h : E.Perm E') (x : X)
    (hE : HasNormalCrossingsAt p E x) : HasNormalCrossingsAt p E' x := by
  obtain ⟨f, hfinj, hfSpec3⟩ := exists_injective_reindex_of_perm h
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.exists_adapted_coordinates
  have hflt : ∀ i, i < E'.length → f i < E.length := by
    intro i hi
    by_contra hcon
    have hnone : E[f i]? = none := List.getElem?_eq_none (by omega)
    have hg := hfSpec3 i
    rw [hnone, List.getElem?_eq_getElem hi] at hg
    exact Option.some_ne_none _ hg
  have hGetEq : ∀ (i : ℕ) (hi : i < E'.length), E'[i]'hi = E[f i]'(hflt i hi) := by
    intro i hi
    have hg := hfSpec3 i
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hflt i hi)] at hg
    exact Option.some.inj hg
  refine normal_crossings_at_of_chart ⟨U, hxU, m, c, fun i => a (f i), ?_, ?_, ?_⟩
  · intro i hi j hj t hti htNe6
    exact hfinj (h1 (f i) (hflt i hi) (f j) (hflt j hj) t hti htNe6)
  · intro i hi ha
    rw [hGetEq i hi]
    exact h2 (f i) (hflt i hi) ha
  · intro i hi t ht
    rw [hGetEq i hi]
    exact h3 (f i) (hflt i hi) t ht

theorem isSimpleNormalCrossings_of_perm (p : X ⟶ Spec (CommRingCat.of k))
    {E E' : List X.IdealSheafData} (h : E.Perm E')
    (hE : IsSimpleNormalCrossings p E) : IsSimpleNormalCrossings p E' := by
  obtain ⟨hSorted, hpos⟩ := (simple_normal_crossings_iff p E).mp hE
  exact (simple_normal_crossings_iff p E').mpr
    ⟨fun D hD => hSorted D (h.mem_iff.mpr hD), fun x => hasNormalCrossingsAt_of_perm p h x (hpos x)⟩

private theorem exists_bounded_reindex_of_perm {α : Type*} {l l' : List α} (hPerm4 : l.Perm l') :
    ∃ g : ℕ → ℕ,
      (∀ i, i < l'.length → g i < l.length) ∧
      (∀ i, i < l'.length → l[g i]? = l'[i]?) ∧
      (∀ i i', i < l'.length → i' < l'.length → g i = g i' → i = i') := by
  induction hPerm4 with
  | nil =>
    refine ⟨id, fun i hi => ?_, fun i hi => ?_, fun i i' hi _ _ => ?_⟩
    · exact absurd hi (Nat.not_lt_zero i)
    · exact absurd hi (Nat.not_lt_zero i)
    · exact absurd hi (Nat.not_lt_zero i)
  | cons _x _hp ih =>
    obtain ⟨g, hg1, hg2, hg3⟩ := ih
    obtain ⟨G, hGZero11, hGSucc2⟩ : ∃ G : ℕ → ℕ, G 0 = 0 ∧ ∀ j, G (j + 1) = g j + 1 := by
      refine ⟨fun i => if i = 0 then 0 else g (i - 1) + 1, by simp, fun j => ?_⟩
      simp
    refine ⟨G, fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        rw [hGZero11]
        simp only [List.length_cons]
        omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hgOne := hg1 j (by simp only [List.length_cons] at hi; omega)
        rw [hGSucc2 j]
        simp only [List.length_cons]
        omega
    · by_cases h0 : i = 0
      · subst h0
        rw [hGZero11, List.getElem?_cons_zero, List.getElem?_cons_zero]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [hGSucc2 j, List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact hg2 j (by simp only [List.length_cons] at hi; omega)
    · by_cases h0 : i = 0
      · by_cases hiZero2 : i' = 0
        · rw [h0, hiZero2]
        · obtain ⟨j', rfl⟩ : ∃ j', i' = j' + 1 := ⟨i' - 1, by omega⟩
          rw [h0, hGZero11, hGSucc2 j'] at he
          omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        by_cases hiZero2 : i' = 0
        · rw [hiZero2, hGZero11, hGSucc2 j] at he
          omega
        · obtain ⟨j', rfl⟩ : ∃ j', i' = j' + 1 := ⟨i' - 1, by omega⟩
          rw [hGSucc2 j, hGSucc2 j'] at he
          have hgThree := hg3 j j' (by simp only [List.length_cons] at hi; omega)
            (by simp only [List.length_cons] at hi'; omega) (by omega)
          omega
  | swap _a _b tail2 =>
    obtain ⟨G, hGZero11, hGOne, hGSucc2⟩ :
        ∃ G : ℕ → ℕ, G 0 = 0 + 1 ∧ G (0 + 1) = 0 ∧ ∀ j, G (j + 1 + 1) = j + 1 + 1 := by
      refine ⟨fun i => if i = 0 then 1 else if i = 1 then 0 else i, by simp, by simp,
        fun j => ?_⟩
      simp
    have hGInvol : ∀ n, G (G n) = n := by
      intro n
      by_cases h0 : n = 0
      · subst h0
        rw [hGZero11, hGOne]
      · by_cases h1 : n = 0 + 1
        · subst h1
          rw [hGOne, hGZero11]
        · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
          rw [hGSucc2 j, hGSucc2 j]
    refine ⟨G, fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        rw [hGZero11]
        simp only [List.length_cons]
        omega
      · by_cases h1 : i = 0 + 1
        · subst h1
          rw [hGOne]
          simp only [List.length_cons]
          omega
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
          simp only [List.length_cons] at hi
          rw [hGSucc2 j]
          simp only [List.length_cons]
          omega
    · by_cases h0 : i = 0
      · subst h0
        rw [hGZero11, List.getElem?_cons_succ, List.getElem?_cons_zero,
          List.getElem?_cons_zero]
      · by_cases h1 : i = 0 + 1
        · subst h1
          rw [hGOne, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.getElem?_cons_zero]
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
          rw [hGSucc2 j, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_succ]
    · rw [← hGInvol i, he, hGInvol i']
  | trans hLeft5 hRight7 ih₁ ih₂ =>
    obtain ⟨g₁, hA1, hA2, hAInj⟩ := ih₁
    obtain ⟨g₂, hB1, hBSecond, hBInj⟩ := ih₂
    refine ⟨fun i => g₁ (g₂ i), fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · exact hA1 (g₂ i) (hB1 i hi)
    · exact (hA2 (g₂ i) (hB1 i hi)).trans (hBSecond i hi)
    · exact hBInj i i' hi hi' (hAInj (g₂ i) (g₂ i') (hB1 i hi) (hB1 i' hi') he)

theorem centerHasNormalCrossings_of_perm (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    {E E' : List X.IdealSheafData} (h : E.Perm E')
    (hDataZ : CenterHasNormalCrossings p Z E) : CenterHasNormalCrossings p Z E' := by
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_bounded_reindex_of_perm h
  have heq : ∀ (i : ℕ) (hi : i < E'.length), E[g i]'(hg1 i hi) = E'[i]'hi := by
    intro i hi
    have hh := hg2 i hi
    rw [List.getElem?_eq_getElem (hg1 i hi), List.getElem?_eq_getElem hi] at hh
    exact Option.some.inj hh
  refine center_normal_crossings_of_charts ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := hDataZ x hx
  refine ⟨U, hxU, m, c, fun i => a (g i), S, ?_, ?_, ?_, h4⟩
  · intro i hi j hj t hti htNe6
    exact hg3 i j hi hj (h1 (g i) (hg1 i hi) (g j) (hg1 j hj) t hti htNe6)
  · intro i hi hnone
    rw [← heq i hi]
    exact h2 (g i) (hg1 i hi) hnone
  · intro i hi t hti
    rw [← heq i hi]
    exact h3 (g i) (hg1 i hi) t hti

end Perm

section Pushforward

variable {P : Scheme.{u}}

private theorem ker_ideal_eq_ker_appLE {A B : Scheme.{u}} (f : A ⟶ B) [QuasiCompact f]
    (V : B.affineOpens) :
    f.ker.ideal V = RingHom.ker (f.appLE (V : B.Opens) (f ⁻¹ᵁ (V : B.Opens)) le_rfl).hom := by
  simp only [Scheme.Hom.appLE_eq_app]
  simp

private theorem ker_appLE_congr {A B : Scheme.{u}} (f : A ⟶ B) (W : B.Opens)
    {V₁ V₂ : A.Opens} (h : V₁ = V₂) (e₁ : V₁ ≤ f ⁻¹ᵁ W) (e₂ : V₂ ≤ f ⁻¹ᵁ W) :
    RingHom.ker (f.appLE W V₁ e₁).hom = RingHom.ker (f.appLE W V₂ e₂).hom := by
  subst h
  rfl

theorem subscheme_comp_ker_ideal (H : P.IdealSheafData) (Z : H.subscheme.IdealSheafData)
    {U : P.Opens} (hU : IsAffineOpen U) :
    (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, affine_open_preimage_subscheme H hU⟩) := by
  have hSubschemeQC : QuasiCompact Z.subschemeι := inferInstance
  have hCompQuasiCompact : QuasiCompact (Z.subschemeι ≫ H.subschemeι) := inferInstance
  have hopen : (Z.subschemeι ≫ H.subschemeι) ⁻¹ᵁ U
      = Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U) :=
    Scheme.Hom.comp_preimage ..
  have hle : Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)
      ≤ (Z.subschemeι ≫ H.subschemeι) ⁻¹ᵁ U := le_of_eq hopen.symm
  have h1 : (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      RingHom.ker ((Z.subschemeι ≫ H.subschemeι).appLE U
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) hle).hom :=
    (ker_ideal_eq_ker_appLE (Z.subschemeι ≫ H.subschemeι) ⟨U, hU⟩).trans
      (ker_appLE_congr (Z.subschemeι ≫ H.subschemeι) U hopen le_rfl hle)
  have h2 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, affine_open_preimage_subscheme H hU⟩ =
      RingHom.ker (Z.subschemeι.appLE (H.subschemeι ⁻¹ᵁ U)
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) le_rfl).hom :=
    (congrArg (fun I : H.subscheme.IdealSheafData =>
        I.ideal ⟨H.subschemeι ⁻¹ᵁ U, affine_open_preimage_subscheme H hU⟩)
      (Scheme.IdealSheafData.ker_subschemeι Z)).symm.trans
      (ker_ideal_eq_ker_appLE Z.subschemeι
        ⟨H.subschemeι ⁻¹ᵁ U, affine_open_preimage_subscheme H hU⟩)
  have hcomp : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl ≫
      Z.subschemeι.appLE (H.subschemeι ⁻¹ᵁ U)
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) le_rfl
      = (Z.subschemeι ≫ H.subschemeι).appLE U
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) hle := by
    simp only [Scheme.Hom.appLE_comp_appLE]
  rw [h1, h2, ← hcomp, CommRingCat.hom_comp]
  ext x
  simp only [RingHom.mem_ker, Ideal.mem_comap, RingHom.comp_apply]

private theorem comp_app_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (U : C.Opens) (x : Γ(C, U)) :
    ((f ≫ g).app U).hom x = (f.app (g ⁻¹ᵁ U)).hom ((g.app U).hom x) := rfl

private theorem subscheme_app_eq_zero_of_mem {P : Scheme.{u}} (H : P.IdealSheafData)
    (U : P.affineOpens) (x : Γ(P, U.1)) (hx : x ∈ H.ideal U) :
    (H.subschemeι.app U.1).hom x = 0 := by
  have hAppEqMk : (H.subschemeι.app U.1).hom x
      = (H.subschemeObjIso U).inv.hom (Ideal.Quotient.mk (H.ideal U) x) :=
    congrArg (fun g => CommRingCat.Hom.hom g x) (Scheme.IdealSheafData.subschemeι_app H U)
  rw [hAppEqMk, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

theorem ideal_le_subscheme_comp_ker (H : P.IdealSheafData) (Z : H.subscheme.IdealSheafData) :
    H ≤ (Z.subschemeι ≫ H.subschemeι).ker := by
  simp only [Scheme.Hom.ker]
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U x hx
  simp only [RingHom.mem_ker]
  rw [comp_app_apply Z.subschemeι H.subschemeι U.1 x,
    subscheme_app_eq_zero_of_mem H U x hx]
  exact map_zero _

variable {k : Type u} [Field k]

theorem subscheme_comp_ker_eq_span_insert (p : P ⟶ Spec (CommRingCat.of k)) (H : P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData) {U : P.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : EtaleCoordinateChart p U n) (j₀ : Fin n) (S : Finset (Fin n))
    (hH : restrictIdeal2 H U = c.coordinateIdeal {j₀})
    (hDataZ : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, affine_open_preimage_subscheme H hU⟩ =
      Ideal.span
        ((fun j : Fin n =>
          (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord2 j)) ''
            (S : Set (Fin n)))) :
    (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      Ideal.span (c.coord2 '' ((insert j₀ S : Finset (Fin n)) : Set (Fin n))) := by
  classical
  have happ : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl = H.subschemeι.app U := by
    rw [Scheme.Hom.appLE_eq_app]
  have hsurj : Function.Surjective (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom := by
    rw [happ]
    exact Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩
  have hcomap : Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ⊥
      = H.ideal ⟨U, hU⟩ := by
    rw [happ, ← RingHom.ker_eq_comap_bot]
    exact Scheme.IdealSheafData.ker_subschemeι_app H ⟨U, hU⟩
  have hIdealEqSpan : H.ideal ⟨U, hU⟩ = Ideal.span {c.coord2 j₀} := by
    rw [c.ideal_eq_span_coords hU H {j₀} hH, Finset.coe_singleton, Set.image_singleton]
  have key := subscheme_comp_ker_ideal H Z hU
  rw [hDataZ] at key
  have hCoordImage : ((fun j : Fin n =>
        (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord2 j)) ''
          (S : Set (Fin n)))
      = (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.coord2 '' (S : Set (Fin n))) :=
    (Set.image_image _ _ _).symm
  have hMapIdeal : Ideal.map (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (Ideal.span (c.coord2 '' (S : Set (Fin n))))
      = Ideal.span ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.coord2 '' (S : Set (Fin n)))) :=
    Ideal.map_span _ _
  rw [key, hCoordImage, ← hMapIdeal, Ideal.comap_map_of_surjective _ hsurj, hcomap, hIdealEqSpan,
    Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
  exact le_antisymm (sup_le le_sup_right le_sup_left) (sup_le le_sup_right le_sup_left)

end Pushforward

section AuxLemmas9

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem jacobianChart_dimension_eq (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] {U : X.Opens} (hU : IsAffineOpen U) (x : X)
    (hx : x ∈ U) {m m' : ℕ} (c : EtaleCoordinateChart p U m) (c' : EtaleCoordinateChart p U m') : m = m' := by
  let fieldAlgebra : Algebra k Γ(X, U) := sectionsAlgebra4 k p U
  let polyAlgebra2 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let polyAlgebra : Algebra (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) := c'.algebra
  have hTower : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.is_scalar_tower
  have hScalarTowerPrime : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.is_scalar_tower
  have hFormallyEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.algebra_formally_etale hU
  have hFormallyEtalePrime : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.algebra_formally_etale hU
  have hSectionsNontrivial2 : Nontrivial Γ(X, U) :=
    RingHom.domain_nontrivial (X.presheaf.germ U x hx).hom
  have h1 : Module.finrank Γ(X, U) (KaehlerDifferential k Γ(X, U))
      = Fintype.card (ULift.{u} (Fin m)) :=
    Module.finrank_eq_card_basis (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin m)) Γ(X, U))
  have h2 : Module.finrank Γ(X, U) (KaehlerDifferential k Γ(X, U))
      = Fintype.card (ULift.{u} (Fin m')) :=
    Module.finrank_eq_card_basis (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin m')) Γ(X, U))
  have h3 : Fintype.card (ULift.{u} (Fin m)) = Fintype.card (ULift.{u} (Fin m')) :=
    h1.symm.trans h2
  simpa using h3

end AuxLemmas9

section BoundaryCoordinates

variable {P : Scheme.{u}} {k : Type u} [Field k]

theorem hypersurface_chart_dimension_succ (p : P ⟶ Spec (CommRingCat.of k))
    (H : P.IdealSheafData)
    [AlgebraicGeometry.LocallyOfFiniteType (H.subschemeι ≫ p)]
    {U : P.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : EtaleCoordinateChart p U n) (j₁ : Fin n)
    (hH : restrictIdeal2 H U = c.coordinateIdeal {j₁})
    {V : H.subscheme.Opens} (_hV : IsAffineOpen V) {m' : ℕ}
    (c' : EtaleCoordinateChart (H.subschemeι ≫ p) V m')
    (y : H.subscheme) (hyU : y ∈ H.subschemeι ⁻¹ᵁ U) (hyV : y ∈ V) :
    m' + 1 = n := by
  have hyMemInter : y ∈ (H.subschemeι ⁻¹ᵁ U) ⊓ V := ⟨hyU, hyV⟩
  obtain ⟨W, hWAffine, hyMemW, hWLeInter⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp H.subscheme.isBasis_affineOpens hyMemInter
  have hW : IsAffineOpen W := hWAffine
  have hWLePreimage : W ≤ H.subschemeι ⁻¹ᵁ U := le_trans hWLeInter inf_le_left
  have hWLeV : W ≤ V := le_trans hWLeInter inf_le_right
  have key := jacobianChart_dimension_eq (H.subschemeι ≫ p) hW y hyMemW
    ((c.coordinateSubschemeChart hU H {j₁} hH).restrict2 hWLePreimage) (c'.restrict2 hWLeV)
  have hcard : ({j₁} : Finset (Fin n)).card = 1 := Finset.card_singleton j₁
  have hlt : (j₁ : ℕ) < n := j₁.isLt
  omega

def HypersurfaceCenterChartData (p : P ⟶ Spec (CommRingCat.of k)) (H : P.IdealSheafData)
    (N : List P.IdealSheafData) (Z : H.subscheme.IdealSheafData) : Prop :=
  ∀ x ∈ (Z.subschemeι ≫ H.subschemeι).ker.support,
    ∃ (U : P.Opens) (hU : IsAffineOpen U) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n)
      (j₀ : Fin n) (assignment6 : ℕ → Option (Fin n)) (S : Finset (Fin n)),
      restrictIdeal2 H U = c.coordinateIdeal {j₀} ∧
      (∀ i, ∀ hi : i < N.length, assignment6 i = none → restrictIdeal2 (N[i]'hi) U = ⊤) ∧
      (∀ i, ∀ hi : i < N.length, ∀ j : Fin n, assignment6 i = some j →
        restrictIdeal2 (N[i]'hi) U = c.coordinateIdeal {j}) ∧
      (∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
        assignment6 i = some j → assignment6 i' = some j → i = i') ∧
      Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, affine_open_preimage_subscheme H hU⟩ =
        Ideal.span
          ((fun j : Fin n =>
            (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord2 j)) ''
              (S : Set (Fin n)))

private theorem comp_presheaf_map_map2 {X₁ : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C : (X₁.Opens)ᵒᵖ} (h : R ⟶ X₁.presheaf.obj A) (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ C) :
    (h ≫ X₁.presheaf.map g₁) ≫ X₁.presheaf.map g₂ = h ≫ X₁.presheaf.map g₃ := by
  rw [Category.assoc, ← Functor.map_comp, X₁.presheaf_map_eq_of_parallel (g₁ ≫ g₂) g₃]

private theorem appLE_eq_appLE_restrict {X₁ Y₁ : Scheme.{u}} (f : X₁ ⟶ Y₁) (U : Y₁.Opens)
    {A B : X₁.Opens} (e : A ≤ f ⁻¹ᵁ U) (e' : B ≤ f ⁻¹ᵁ U) (hAB : A ≤ B) :
    f.appLE U A e = f.appLE U B e' ≫ X₁.presheaf.map (homOfLE hAB).op := by
  have h1 : f.appLE U A e = f.app U ≫ X₁.presheaf.map (homOfLE e).op := rfl
  have h2 : f.appLE U B e' = f.app U ≫ X₁.presheaf.map (homOfLE e').op := rfl
  rw [h1, h2]
  exact (comp_presheaf_map_map2 (f.app U) (homOfLE e').op (homOfLE hAB).op (homOfLE e).op).symm

private theorem inclusion_app_le_eq_top_iso_inv {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact X₁.presheaf_map_eq_of_parallel _ _

private theorem appLE_topIso_hom_appTop {X₁ Y₁ : Scheme.{u}} (V : X₁.Opens)
    (g : V.toScheme ⟶ Y₁) {W : V.toScheme.Opens} (e1 : W ≤ V.ι ⁻¹ᵁ V)
    (e2 : W ≤ g ⁻¹ᵁ (⊤ : Y₁.Opens)) (x : Γ(Y₁, ⊤)) :
    (V.ι.appLE V W e1).hom (V.topIso.hom.hom (g.appTop.hom x))
      = (g.appLE ⊤ W e2).hom x := by
  have htop : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro y _
    exact y.2
  have ha : V.ι.appLE V W e1
      = V.topIso.inv ≫ V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    rw [appLE_eq_appLE_restrict V.ι V e1 htop le_top, inclusion_app_le_eq_top_iso_inv V htop]
  have hb : g.appLE (⊤ : Y₁.Opens) W e2
      = g.appTop ≫ V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    have h1 : g.appLE (⊤ : Y₁.Opens) W e2
        = g.appTop ≫ V.toScheme.presheaf.map (homOfLE e2).op := rfl
    rw [h1]
    exact congrArg (fun z => g.appTop ≫ z) (V.toScheme.presheaf_map_eq_of_parallel _ _)
  rw [ha, hb]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [Iso.hom_inv_id_apply]

private theorem of_ideal_top_ideal_top {Y : Scheme.{u}} [IsAffine Y] (J : Ideal Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top Y⟩ = J := by
  simp

private theorem appLE_chart_coord {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {U : X₁.Opens} {m : ℕ} (c : EtaleCoordinateChart q U m)
    {W : U.toScheme.Opens} (e1 : W ≤ U.ι ⁻¹ᵁ U)
    (e2 : W ≤ c.map ⁻¹ᵁ (⊤ : (affineCoordinateSpace K m).Opens)) (j : Fin m) :
    (U.ι.appLE U W e1).hom (c.coord2 j)
      = (c.map.appLE ⊤ W e2).hom
          (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin m))) := by
  rw [EtaleCoordinateChart.coord_def]
  exact appLE_topIso_hom_appTop U c.map e1 e2 _

private theorem restrictIdeal_eq_coordinateIdeal {X₁ : Scheme.{u}} {K : Type u}
    [Field K] {q : X₁ ⟶ Spec (CommRingCat.of K)} {U : X₁.Opens} {m : ℕ}
    (c : EtaleCoordinateChart q U m) (hU : IsAffineOpen U) (I : X₁.IdealSheafData) (S : Finset (Fin m))
    (h : I.ideal ⟨U, hU⟩ = Ideal.span (c.coord2 '' (S : Set (Fin m)))) :
    restrictIdeal2 I U = c.coordinateIdeal S := by
  have hAffineSpace : IsAffine (affineCoordinateSpace K m) := inferInstance
  have hSubspaceIdeal : (coordinateSubspaceIdeal K m S).ideal ⟨⊤, isAffineOpen_top (affineCoordinateSpace K m)⟩
      = Ideal.span ((fun i : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up i)) '' (S : Set (Fin m))) := by
    rw [coordinate_subspace_ideal_eq]
    exact of_ideal_top_ideal_top _
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro W
  have htop : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by
    intro y _
    exact y.2
  have hWLePreimage2 : (W.1 : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := le_trans le_top htop
  have hWLeMapPreimage : (W.1 : U.toScheme.Opens) ≤ c.map ⁻¹ᵁ (⊤ : (affineCoordinateSpace K m).Opens) := by
    intro y _
    trivial
  show (I.comap U.ι).ideal W = ((coordinateSubspaceIdeal K m S).comap c.map).ideal W
  rw [I.comap_ideal_eq_map U.ι ⟨U, hU⟩ W hWLePreimage2,
    (coordinateSubspaceIdeal K m S).comap_ideal_eq_map c.map
      ⟨⊤, isAffineOpen_top (affineCoordinateSpace K m)⟩ W hWLeMapPreimage,
    h, hSubspaceIdeal, Ideal.map_span, Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
  refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
  exact appLE_chart_coord c hWLePreimage2 hWLeMapPreimage j

theorem center_crossings_of_hypersurface_data (p : P ⟶ Spec (CommRingCat.of k))
    (H : P.IdealSheafData) (N : List P.IdealSheafData) (Z : H.subscheme.IdealSheafData)
    (hCompat67 : HypersurfaceCenterChartData p H N Z) :
    CenterHasNormalCrossings p (Z.subschemeι ≫ H.subschemeι).ker N := by
  refine center_normal_crossings_of_charts ?_
  intro x hx
  obtain ⟨U, hU, hxU, n, c, j₀, assignment6, S, h1, h2, h3, h4, h5⟩ := hCompat67 x hx
  refine ⟨U, hxU, n, c, assignment6, insert j₀ S, ?_, h2, h3, ?_⟩
  · intro i hi j hj t hti htNe6
    exact h4 i j hi hj t hti htNe6
  · exact restrictIdeal_eq_coordinateIdeal c hU _ (insert j₀ S)
      (subscheme_comp_ker_eq_span_insert p H Z hU c j₀ S h1 h5)

private theorem ideal_ne_top_of_mem_support {Y : Scheme.{u}} (I : Y.IdealSheafData) {V : Y.Opens}
    (hV : IsAffineOpen V) {x : Y} (hxV : x ∈ V) (hx : x ∈ I.support) :
    I.ideal ⟨V, hV⟩ ≠ ⊤ := by
  obtain ⟨y, hy⟩ : ∃ y : I.subscheme, I.subschemeι.base y = x := by
    have hxs : x ∈ (I.support : Set Y) := hx
    have hxr : x ∈ Set.range I.subschemeι.base := by simpa using hxs
    exact hxr
  have hyV : y ∈ I.subschemeι ⁻¹ᵁ V := by
    show I.subschemeι.base y ∈ V
    rw [hy]
    exact hxV
  have hnt : Nontrivial Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V) :=
    RingHom.domain_nontrivial (I.subscheme.presheaf.germ (I.subschemeι ⁻¹ᵁ V) y hyV).hom
  intro htop
  have hKerEqIdeal : RingHom.ker (I.subschemeι.app V).hom = I.ideal ⟨V, hV⟩ :=
    Scheme.IdealSheafData.ker_subschemeι_app I ⟨V, hV⟩
  have hOneMemKer : (1 : Γ(Y, V)) ∈ RingHom.ker (I.subschemeι.app V).hom := by
    rw [hKerEqIdeal, htop]
    exact Submodule.mem_top
  have hOneEqZero : (1 : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V)) = 0 := by
    have h' := RingHom.mem_ker.mp hOneMemKer
    rwa [map_one] at h'
  exact one_ne_zero hOneEqZero

private theorem ideal_eq_top_of_restrict_ideal_eq_top2 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : restrictIdeal2 I V = ⊤) :
    I.ideal ⟨V, hV⟩ = ⊤ := by
  have hVAffine2 : IsAffine V.toScheme := hV
  have htop : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro y _
    exact y.2
  have key := I.comap_ideal_eq_map V.ι ⟨V, hV⟩ ⟨⊤, isAffineOpen_top V.toScheme⟩ htop
  rw [inclusion_app_le_eq_top_iso_inv V htop] at key
  have h' : I.comap V.ι = ⊤ := h
  rw [h'] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  rw [Ideal.eq_top_iff_one]
  have hOneMemMap : (1 : Γ(V.toScheme, ⊤)) ∈ Ideal.map V.topIso.inv.hom (I.ideal ⟨V, hV⟩) := by
    rw [← key]
    exact Submodule.mem_top
  have hsurj : Function.Surjective V.topIso.inv.hom :=
    V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  have hinj : Function.Injective V.topIso.inv.hom :=
    V.topIso.symm.commRingCatIsoToRingEquiv.injective
  obtain ⟨a, haI, haImageEq⟩ :=
    (Ideal.mem_map_iff_of_surjective _ hsurj).mp hOneMemMap
  have hAEqOne : a = 1 := hinj (by rw [haImageEq, map_one])
  exact hAEqOne ▸ haI

private theorem restrict_ideal_eq_top_of_le {Y : Scheme.{u}} (I : Y.IdealSheafData) {U V : Y.Opens}
    (hVU : V ≤ U) (h : restrictIdeal2 I U = ⊤) : restrictIdeal2 I V = ⊤ := by
  have e1 : I.comap V.ι = (I.comap U.ι).comap (Y.homOfLE hVU) := by
    rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
  have h' : I.comap U.ι = ⊤ := h
  show I.comap V.ι = ⊤
  rw [e1, h']
  simp

private theorem restrict_coordinateIdeal_of_le {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {U V : X₁.Opens} (hVU : V ≤ U) {m : ℕ}
    (c : EtaleCoordinateChart q U m) (I : X₁.IdealSheafData) (S : Finset (Fin m))
    (h : restrictIdeal2 I U = c.coordinateIdeal S) :
    restrictIdeal2 I V = (c.restrict2 hVU).coordinateIdeal S := by
  have h' : I.comap U.ι = (coordinateSubspaceIdeal K m S).comap c.map := by
    rw [← restrict_ideal_eq_comap, h, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  rw [restrict_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.restrict_map4,
    Scheme.IdealSheafData.comap_comp, ← h', ← Scheme.IdealSheafData.comap_comp,
    Scheme.homOfLE_ι]

private theorem mem_span_X_of_other_X_mul_mem2 {σ : Type u} {K : Type u} [Field K]
    {j s : σ} (hjs : j ≠ s) (r : MvPolynomial σ K)
    (hr : MvPolynomial.X s * r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}) :
    r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)} := by
  classical
  obtain ⟨ψ, hPsiC, hPsiAux, hPsiX⟩ : ∃ ψ : MvPolynomial σ K →+* MvPolynomial σ K,
      (∀ a : K, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        ψ (MvPolynomial.X j) = 0 ∧
        ∀ i : σ, i ≠ j → ψ (MvPolynomial.X i) = MvPolynomial.X i := by
    refine ⟨MvPolynomial.eval₂Hom (MvPolynomial.C : K →+* MvPolynomial σ K)
        (fun i : σ => if i = j then (0 : MvPolynomial σ K) else MvPolynomial.X i), ?_, ?_, ?_⟩
    · intro a
      simp
    · simp
    · intro i hi
      simp [hi]
  have hXMemSpan : (MvPolynomial.X j : MvPolynomial σ K)
      ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)} := Ideal.mem_span_singleton_self _
  have key : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)})).comp ψ
      = Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, hPsiC]
    · intro i
      rw [RingHom.comp_apply]
      by_cases h : i = j
      · subst h
        rw [hPsiAux, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr hXMemSpan).symm
      · rw [hPsiX i h]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hr
  have h0 : ψ (MvPolynomial.X s * r) = 0 := by
    rw [ht, map_mul, hPsiAux, zero_mul]
  rw [map_mul, hPsiX s (Ne.symm hjs)] at h0
  have hXs : (MvPolynomial.X s : MvPolynomial σ K) ≠ 0 := MvPolynomial.X_ne_zero _
  have hPsiEqZero : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hXs
    · exact h
  have h3 := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, hPsiEqZero, map_zero] at h3
  exact Ideal.Quotient.eq_zero_iff_mem.mp h3.symm

private theorem other_X_mul_cancel_mod_span_X {σ : Type u} {K : Type u} [Field K] {j s : σ} (hjs : j ≠ s)
    (a b : MvPolynomial σ K ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)})
    (h : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}))
            (MvPolynomial.X s) * a
        = (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}))
            (MvPolynomial.X s) * b) : a = b := by
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (mem_span_X_of_other_X_mul_mem2 hjs (a' - b') h)

private theorem mem_map_of_etale_mul_mem2 {baseRing2 A : Type u} [CommRing baseRing2] [CommRing A]
    {f : baseRing2 →+* A} (hf : f.Etale) (I : Ideal baseRing2) (w : baseRing2)
    (hw : ∀ a b : baseRing2 ⧸ I,
      (Ideal.Quotient.mk I) w * a = (Ideal.Quotient.mk I) w * b → a = b)
    (x : A) (hx : f w * x ∈ Ideal.map f I) : x ∈ Ideal.map f I := by
  have hg : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale :=
    etale_quotient_map_of_etale hf I
  have hy : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let quotientAlgebra3 : Algebra (baseRing2 ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have hEtaleQuot : Algebra.Etale (baseRing2 ⧸ I) (A ⧸ Ideal.map f I) := hg
  have hQuotientFlat : Module.Flat (baseRing2 ⧸ I) (A ⧸ Ideal.map f I) := inferInstance
  have hreg : IsSMulRegular (baseRing2 ⧸ I) ((Ideal.Quotient.mk I) w) := fun a b h => hw a b h
  have hRegularQuot : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := hreg.of_flat
  have hSmulMk : (Ideal.Quotient.mk I) w • (Ideal.Quotient.mk (Ideal.map f I)) x
      = (Ideal.Quotient.mk I) w • (0 : A ⧸ Ideal.map f I) := by
    rw [smul_zero]
    exact hy
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hRegularQuot hSmulMk)

private theorem span_coord_eq_top_of_other_coord_mem {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {V : X₁.Opens} (hV : IsAffineOpen V) {m : ℕ}
    (c : EtaleCoordinateChart q V m) {j s : Fin m} (hjs : j ≠ s)
    (hmem : c.coord2 s ∈ Ideal.span {c.coord2 j}) :
    Ideal.span {c.coord2 j} = (⊤ : Ideal Γ(X₁, V)) := by
  classical
  have hMapSpanX : Ideal.map c.polynomialMap
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)})
      = Ideal.span {c.coord2 j} := by
    rw [Ideal.map_span, Set.image_singleton, c.polynomial_map_X]
  have hUpNe : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
    intro h
    exact hjs (congrArg ULift.down h)
  have hu : ∀ a b : MvPolynomial (ULift.{u} (Fin m)) K ⧸
        Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)},
      (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}))
          (MvPolynomial.X (ULift.up s)) * a
        = (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}))
          (MvPolynomial.X (ULift.up s)) * b → a = b :=
    fun a b h => other_X_mul_cancel_mod_span_X hUpNe a b h
  have hx' : c.polynomialMap (MvPolynomial.X (ULift.up s)) * 1
      ∈ Ideal.map c.polynomialMap
        (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}) := by
    rw [hMapSpanX, c.polynomial_map_X, mul_one]
    exact hmem
  have hfin := mem_map_of_etale_mul_mem2 (c.polynomial_map_etale hV)
    (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)})
    (MvPolynomial.X (ULift.up s)) hu 1 hx'
  rw [hMapSpanX] at hfin
  exact (Ideal.eq_top_iff_one _).mpr hfin

theorem lift_center_crossings_to_full_boundary [CharZero k] (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (H : P.IdealSheafData) (N : List P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData)
    (hN : IsSimpleNormalCrossings p (H :: N))
    (hCenterSnc : CenterHasNormalCrossings (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι))
    (hCompat67 : HypersurfaceCenterChartData p H N Z) :
    CenterHasNormalCrossings p (Z.subschemeι ≫ H.subschemeι).ker (H :: N) := by
  classical
  refine center_normal_crossings_of_charts ?_
  intro x hx
  obtain ⟨U, hU, hxU, n, c, j₀, assignment6, S, h1, h2, h3, h4, h5⟩ := hCompat67 x hx
  obtain ⟨-, hTailSpec⟩ := (simple_normal_crossings_iff p (H :: N)).mp hN
  have hAvoidIndex : ∀ i : ℕ, i < N.length → assignment6 i ≠ some j₀ := by
    intro i hi hIndexSome
    obtain ⟨U', hxMemOpen, m', c', a', hInjective, hNoneEq, hSomeCoord⟩ := (hTailSpec x).exists_adapted_coordinates
    obtain ⟨V, hVAffine, hxV, hVLe⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp P.isBasis_affineOpens
        (show x ∈ U ⊓ U' from ⟨hxU, hxMemOpen⟩)
    have hV : IsAffineOpen V := hVAffine
    have hVU : V ≤ U := le_trans hVLe inf_le_left
    have hVU' : V ≤ U' := le_trans hVLe inf_le_right
    have hRestrictEq : restrictIdeal2 (N[i]'hi) U = restrictIdeal2 H U := by
      rw [h3 i hi j₀ hIndexSome, h1]
    have hRestrictEq8 : restrictIdeal2 (N[i]'hi) V = restrictIdeal2 H V :=
      restrict_ideal_eq_of_le hVU hRestrictEq
    have hKerIdealNeTop : (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨V, hV⟩ ≠ ⊤ :=
      ideal_ne_top_of_mem_support _ hV hxV hx
    have hIdealNeTop : H.ideal ⟨V, hV⟩ ≠ ⊤ := by
      intro htop
      have hle := ideal_le_subscheme_comp_ker H Z ⟨V, hV⟩
      rw [htop] at hle
      exact hKerIdealNeTop (top_le_iff.mp hle)
    have hlen0 : 0 < (H :: N).length := by simp
    have hSuccLtLength : i + 1 < (H :: N).length := by simpa using hi
    cases hFirst18 : a' 0 with
    | none =>
      have hRestrictTop : restrictIdeal2 H U' = ⊤ := by simpa using hNoneEq 0 hlen0 hFirst18
      exact hIdealNeTop (ideal_eq_top_of_restrict_ideal_eq_top2 H hV
        (restrict_ideal_eq_top_of_le H hVU' hRestrictTop))
    | some t₀ =>
      cases hOpAux : a' (i + 1) with
      | none =>
        have hRestrictStepTop : restrictIdeal2 (N[i]'hi) U' = ⊤ := by
          simpa using hNoneEq (i + 1) hSuccLtLength hOpAux
        have hRestrictVTop : restrictIdeal2 (N[i]'hi) V = ⊤ := restrict_ideal_eq_top_of_le _ hVU' hRestrictStepTop
        rw [hRestrictEq8] at hRestrictVTop
        exact hIdealNeTop (ideal_eq_top_of_restrict_ideal_eq_top2 H hV hRestrictVTop)
      | some t₁ =>
        have hIndexNe : t₀ ≠ t₁ := by
          intro hIndexEq
          have hInjApplied := hInjective 0 hlen0 (i + 1) hSuccLtLength t₀ hFirst18 (by rw [hOpAux, hIndexEq])
          exact absurd hInjApplied (by omega)
        have hRestrictCoord : restrictIdeal2 H U' = c'.coordinateIdeal {t₀} := by
          simpa using hSomeCoord 0 hlen0 t₀ hFirst18
        have hNCoord : restrictIdeal2 (N[i]'hi) U' = c'.coordinateIdeal {t₁} := by
          simpa using hSomeCoord (i + 1) hSuccLtLength t₁ hOpAux
        have hHRestrictFirst : restrictIdeal2 H V = (c'.restrict2 hVU').coordinateIdeal {t₀} :=
          restrict_coordinateIdeal_of_le hVU' c' H {t₀} hRestrictCoord
        have hSecond4 : restrictIdeal2 H V = (c'.restrict2 hVU').coordinateIdeal {t₁} := by
          rw [← hRestrictEq8]
          exact restrict_coordinateIdeal_of_le hVU' c' (N[i]'hi) {t₁} hNCoord
        have hA : H.ideal ⟨V, hV⟩ = Ideal.span {(c'.restrict2 hVU').coord2 t₀} := by
          simpa using (c'.restrict2 hVU').ideal_eq_span_coords hV H {t₀} hHRestrictFirst
        have hB : H.ideal ⟨V, hV⟩ = Ideal.span {(c'.restrict2 hVU').coord2 t₁} := by
          simpa using (c'.restrict2 hVU').ideal_eq_span_coords hV H {t₁} hSecond4
        have hmem : (c'.restrict2 hVU').coord2 t₁
            ∈ Ideal.span {(c'.restrict2 hVU').coord2 t₀} := by
          rw [← hA, hB]
          exact Ideal.mem_span_singleton_self _
        exact hIdealNeTop (hA.trans (span_coord_eq_top_of_other_coord_mem hV (c'.restrict2 hVU') hIndexNe hmem))
  obtain ⟨a, ha0, haSucc⟩ : ∃ a : ℕ → Option (Fin n), a 0 = some j₀ ∧ ∀ i, a (i + 1) = assignment6 i :=
    ⟨fun i => if i = 0 then some j₀ else assignment6 (i - 1), if_pos rfl, fun i => by
      show (if i + 1 = 0 then some j₀ else assignment6 (i + 1 - 1)) = assignment6 i
      rw [if_neg (by omega : ¬ (i + 1 = 0)), Nat.add_sub_cancel]⟩
  refine ⟨U, hxU, n, c, a, insert j₀ S, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti htNe6
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        have heq : j₀ = t := by
          rw [ha0] at hti
          exact Option.some.inj hti
        rw [haSucc j'] at htNe6
        rw [← heq] at htNe6
        exact absurd htNe6 (hAvoidIndex j' (by simpa using hj))
    | succ i' =>
      cases j with
      | zero =>
        have heq : j₀ = t := by
          rw [ha0] at htNe6
          exact Option.some.inj htNe6
        rw [haSucc i'] at hti
        rw [← heq] at hti
        exact absurd hti (hAvoidIndex i' (by simpa using hi))
      | succ j' =>
        rw [haSucc i'] at hti
        rw [haSucc j'] at htNe6
        have hij := h4 i' j' (by simpa using hi) (by simpa using hj) t hti htNe6
        omega
  · intro i hi hn
    cases i with
    | zero =>
      rw [ha0] at hn
      exact absurd hn (by simp)
    | succ i' =>
      rw [haSucc i'] at hn
      have hi' : i' < N.length := by simpa using hi
      simpa using h2 i' hi' hn
  · intro i hi t ht
    cases i with
    | zero =>
      have heq : j₀ = t := by
        rw [ha0] at ht
        exact Option.some.inj ht
      rw [← heq]
      simpa using h1
    | succ i' =>
      rw [haSucc i'] at ht
      have hi' : i' < N.length := by simpa using hi
      simpa using h3 i' hi' t ht
  · exact restrictIdeal_eq_coordinateIdeal c hU _ (insert j₀ S)
      (subscheme_comp_ker_eq_span_insert p H Z hU c j₀ S h1 h5)

end BoundaryCoordinates

end SchemeGeometry
