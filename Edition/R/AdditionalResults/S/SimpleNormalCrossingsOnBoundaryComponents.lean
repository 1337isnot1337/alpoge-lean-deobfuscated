/- Reading edition
Uses local Jacobian charts to show that simple normal crossings persist when restricting
the remaining boundary to one component or taking an initial segment.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private def skipIndex2 (j i : ℕ) : ℕ := if i < j then i else i + 1

private theorem shift_index_ne_erased (j i : ℕ) : skipIndex2 j i ≠ j := by
  unfold skipIndex2
  split_ifs with h <;> omega

private theorem shift_index_injective (j i i' : ℕ) (h : skipIndex2 j i = skipIndex2 j i') : i = i' := by
  unfold skipIndex2 at h
  split_ifs at h <;> omega

private theorem getElem_eraseIdx_eq_shift_index {α : Type u} (l : List α) (j i : ℕ)
    (hi : i < (l.eraseIdx j).length) (hs : skipIndex2 j i < l.length) :
    (l.eraseIdx j)[i]'hi = l[skipIndex2 j i]'hs := by
  unfold skipIndex2 at hs ⊢
  rw [List.getElem_eraseIdx]
  split <;> simp [*]

private def complementIndex3 (m : ℕ) (S : Finset (Fin m)) (s : Fin m) : Option (Fin (m - S.card)) :=
  if hs : s ∈ S then none else some (Classical.choose (exists_complement_index m S hs))

private theorem mem_of_complement_index_option_none (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (h : complementIndex3 m S s = none) : s ∈ S := by
  by_contra hs
  unfold complementIndex3 at h
  rw [dif_neg hs] at h
  simp at h

private theorem complement_index_of_option_some (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (u : Fin (m - S.card)) (h : complementIndex3 m S s = some u) : complementIndex2 m S u = s := by
  by_cases hs : s ∈ S
  · exfalso
    unfold complementIndex3 at h
    rw [dif_pos hs] at h
    simp at h
  · unfold complementIndex3 at h
    rw [dif_neg hs] at h
    have hu : Classical.choose (exists_complement_index m S hs) = u := Option.some.inj h
    rw [← hu]
    exact Classical.choose_spec (exists_complement_index m S hs)

private def restrictedCoordinateAssignment {m : ℕ} (S : Finset (Fin m)) (j : ℕ) (a : ℕ → Option (Fin m))
    (i : ℕ) : Option (Fin (m - S.card)) :=
  (a (skipIndex2 j i)).bind (complementIndex3 m S)

private theorem assignment_of_restricted_some {m : ℕ} (S : Finset (Fin m)) (j : ℕ)
    (a : ℕ → Option (Fin m)) (i : ℕ) (u : Fin (m - S.card))
    (h : restrictedCoordinateAssignment S j a i = some u) : a (skipIndex2 j i) = some (complementIndex2 m S u) := by
  rcases hs : a (skipIndex2 j i) with _ | s
  · exfalso
    unfold restrictedCoordinateAssignment at h
    rw [hs] at h
    simp at h
  · have h' : complementIndex3 m S s = some u := by
      unfold restrictedCoordinateAssignment at h
      rw [hs] at h
      exact h
    rw [complement_index_of_option_some m S s u h']

private theorem assignment_of_restricted_none {m : ℕ} (S : Finset (Fin m)) (j : ℕ)
    (a : ℕ → Option (Fin m)) (i : ℕ) (h : restrictedCoordinateAssignment S j a i = none) :
    a (skipIndex2 j i) = none ∨ ∃ s, a (skipIndex2 j i) = some s ∧ s ∈ S := by
  rcases hs : a (skipIndex2 j i) with _ | s
  · exact Or.inl rfl
  · refine Or.inr ⟨s, rfl, ?_⟩
    have h' : complementIndex3 m S s = none := by
      unfold restrictedCoordinateAssignment at h
      rw [hs] at h
      exact h
    exact mem_of_complement_index_option_none m S s h'

theorem snc_of_local_coordinate_assignments {Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (L : List Y.IdealSheafData)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (_ : x ∈ U) (m : ℕ) (c : EtaleCoordinateChart q U m)
      (a : ℕ → Option (Fin m)),
      (∀ i < L.length, ∀ i' < L.length, ∀ t : Fin m, a i = some t → a i' = some t → i = i') ∧
      (∀ (i : ℕ) (hi : i < L.length), a i = none → restrictIdeal2 L[i] U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < L.length) (t : Fin m),
        a i = some t → restrictIdeal2 L[i] U = c.coordinateIdeal {t})) :
    IsSimpleNormalCrossings q L := by
  refine (simple_normal_crossings_iff q L).mpr ⟨?_, fun x => normal_crossings_at_of_chart (h x)⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine smooth_cartier_of_local_coordinate _ ?_
  intro x
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := h x
  refine ⟨U, hxU, m, c, ?_⟩
  rcases hai : a i with _ | t
  · exact Or.inl (h2 i hi hai)
  · exact Or.inr ⟨t, h3 i hi t hai⟩

theorem exists_chart_on_boundary_component {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
    (j : ℕ) (hj : j < E.length) (z : ↥((E[j]'hj).subscheme)) :
    ∃ (U : ((E[j]'hj).subscheme).Opens) (_ : z ∈ U) (m : ℕ)
      (c : EtaleCoordinateChart ((E[j]'hj).subschemeι ≫ p) U m) (a : ℕ → Option (Fin m)),
      (∀ i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length,
        ∀ i' < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length,
        ∀ t : Fin m, a i = some t → a i' = some t → i = i') ∧
      (∀ (i : ℕ) (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length),
        a i = none →
          restrictIdeal2 (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]) U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length)
        (t : Fin m), a i = some t →
          restrictIdeal2 (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]) U =
            c.coordinateIdeal {t}) := by
  classical
  obtain ⟨-, hpos⟩ := (simple_normal_crossings_iff p E).mp hE
  have hx : (E[j]'hj).subschemeι.base z ∈ (E[j]'hj).support := by
    have hmem : (E[j]'hj).subschemeι.base z ∈ Set.range (E[j]'hj).subschemeι.base :=
      Set.mem_range_self z
    simpa using hmem
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := (hpos ((E[j]'hj).subschemeι.base z)).exists_adapted_coordinates
  obtain ⟨V, hVAffine, hxV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU
  have hV : IsAffineOpen V := hVAffine
  rcases haj : a j with _ | t
  · refine absurd hx ?_
    refine AlgebraicGeometry.Scheme.IdealSheafData.not_mem_support_of_comap_eq_top _ ?_ hxU
    rw [← restrict_ideal_eq_comap]
    exact h2 j hj haj
  · have hzPreimage : z ∈ (E[j]'hj).subschemeι ⁻¹ᵁ V := hxV
    have hNoneTop : ∀ (i : ℕ) (hi : i < E.length), a i = none → restrictIdeal2 (E[i]'hi) V = ⊤ :=
      fun i hi hn => restrict_ideal_top_of_le _ hVU (h2 i hi hn)
    have hSomeSpanPrime : ∀ (i : ℕ) (hi : i < E.length) (s : Fin m), a i = some s →
        restrictIdeal2 (E[i]'hi) V = (c.restrict2 hVU).coordinateIdeal {s} :=
      fun i hi s hSmooth31 => restrict_coordinate_ideal_of_le hVU c (E[i]'hi) {s} (h3 i hi s hSmooth31)
    have hRestrictEq : restrictIdeal2 (E[j]'hj) V = (c.restrict2 hVU).coordinateIdeal {t} := hSomeSpanPrime j hj t haj
    have hlen : ∀ i, i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length →
        skipIndex2 j i < E.length := by
      intro i hi
      rw [List.length_map] at hi
      have h0 := List.length_eraseIdx_add_one hj
      unfold skipIndex2
      split_ifs with hc <;> omega
    have helem : ∀ (i : ℕ)
        (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length),
        ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]'hi =
          (E[skipIndex2 j i]'(hlen i hi)).comap (E[j]'hj).subschemeι := by
      intro i hi
      have hi' : i < (E.eraseIdx j).length := by
        rw [List.length_map] at hi
        exact hi
      have he : (E.eraseIdx j)[i]'hi' = E[skipIndex2 j i]'(hlen i hi) :=
        getElem_eraseIdx_eq_shift_index E j i hi' (hlen i hi)
      rw [List.getElem_map]
      exact congrArg (fun D => D.comap (E[j]'hj).subschemeι) he
    refine ⟨(E[j]'hj).subschemeι ⁻¹ᵁ V, hzPreimage, m - ({t} : Finset (Fin m)).card,
      (c.restrict2 hVU).coordinateSubschemeChart hV (E[j]'hj) {t} hRestrictEq,
      restrictedCoordinateAssignment {t} j a, ?_, ?_, ?_⟩
    · intro i hi i' hi' u hu hu'
      exact shift_index_injective j i i'
        (h1 (skipIndex2 j i) (hlen i hi) (skipIndex2 j i') (hlen i' hi')
          (complementIndex2 m {t} u) (assignment_of_restricted_some {t} j a i u hu)
          (assignment_of_restricted_some {t} j a i' u hu'))
    · intro i hi hn
      rw [helem i hi]
      rcases assignment_of_restricted_none {t} j a i hn with hnone | ⟨s, hsome, hsMem2⟩
      · exact restrict_comap_subscheme_top (E[j]'hj) V _
          (hNoneTop (skipIndex2 j i) (hlen i hi) hnone)
      · exfalso
        have h0 : a (skipIndex2 j i) = some t := by
          rw [hsome, Finset.mem_singleton.mp hsMem2]
        exact shift_index_ne_erased j i (h1 (skipIndex2 j i) (hlen i hi) j hj t h0 haj)
    · intro i hi u hu
      rw [helem i hi]
      exact (c.restrict2 hVU).restrict_remaining_coordinate_ideal hV (E[j]'hj) {t} hRestrictEq u
        (E[skipIndex2 j i]'(hlen i hi))
        (hSomeSpanPrime (skipIndex2 j i) (hlen i hi) (complementIndex2 m {t} u)
          (assignment_of_restricted_some {t} j a i u hu))

theorem snc_on_boundary_component {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
    (j : ℕ) (hj : j < E.length) :
    IsSimpleNormalCrossings ((E[j]'hj).subschemeι ≫ p)
      ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι) :=
  snc_of_local_coordinate_assignments ((E[j]'hj).subschemeι ≫ p)
    ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)
    (exists_chart_on_boundary_component p E hE j hj)

theorem snc_take {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
    (n : ℕ) : IsSimpleNormalCrossings p (E.take n) := by
  obtain ⟨hSmooth31, hpos⟩ := (simple_normal_crossings_iff p E).mp hE
  have hlen : (E.take n).length ≤ E.length := List.length_take_le' ..
  refine (simple_normal_crossings_iff p (E.take n)).mpr
    ⟨fun D hD => hSmooth31 D (List.mem_of_mem_take hD), fun x => ?_⟩
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := (hpos x).exists_adapted_coordinates
  refine normal_crossings_at_of_chart ⟨U, hxU, m, c, a, ?_, ?_, ?_⟩
  · intro i hi i' hi' t hai hNe7
    exact h1 i (lt_of_lt_of_le hi hlen) i' (lt_of_lt_of_le hi' hlen) t hai hNe7
  · intro i hi hn
    rw [List.getElem_take]
    exact h2 i _ hn
  · intro i hi t hai
    rw [List.getElem_take]
    exact h3 i _ t hai

theorem snc_on_component_of_getElem_eq {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
    (j : ℕ) (hj : j < E.length) (D : X.IdealSheafData) (hD : E[j]'hj = D) :
    IsSimpleNormalCrossings (D.subschemeι ≫ p)
      ((E.eraseIdx j).map fun F => F.comap D.subschemeι) := by
  subst hD
  exact snc_on_boundary_component p E hE j hj

theorem snc_take_on_boundary_component {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
    (j : ℕ) (hj : j < E.length) (n : ℕ) :
    IsSimpleNormalCrossings ((E[j]'hj).subschemeι ≫ p)
      (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).take n) :=
  snc_take _ _ (snc_on_boundary_component p E hE j hj) n

end SchemeGeometry

end
