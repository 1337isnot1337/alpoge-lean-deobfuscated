/- Reading edition
Derives a uniform dimension witness bound for closed systems from Noetherian and theta
height inputs by extracting chain bounds and closedness of special sets.
-/

import P.SpecialSubvarieties.T.ThetaReductionSubstatements

set_option autoImplicit false
namespace Siegel4.uniformDimensionWitnessBound
open Siegel4.Uniformity2 Set

theorem uniform_dimension_bound_of_noetherian (n1 : Siegel2.F.hNPos4) : uniformDimensionWitnessBound := by
  intro A X S D 𝓕 hNoetherian hN hS0 hS hD h
  obtain ⟨hOneLeTwo, -, -, hSecondConst, -⟩ := n1 A X 𝓕 hN
  have cS : Closed2 X 𝓕 S := (hS0.1 S hS).1
  have hSubsetX : D ⊆ X := fun x hx => cS.elim fun T u => (u.2.subset (hD hx)).1
  have hClosedInter : ∀ Z, Closed2 X 𝓕 Z → Closed2 D 𝓕 (Z ∩ D) := fun Z ⟨T, t, e⟩ =>
    ⟨T, t, Set.ext fun x => ⟨fun u => ⟨u.2, (e.subset u.1).2⟩, fun u => ⟨e.superset ⟨hSubsetX u.1, u.2⟩, u.1⟩⟩⟩
  have up : ∀ Y, Closed2 D 𝓕 Y → ∃ Z, Closed2 X 𝓕 Z ∧ Z ⊆ S ∧ Z ∩ D = Y := fun Y ⟨T, t, e⟩ =>
    ⟨{p ∈ X | ∀ f ∈ T, f p = 0} ∩ S, hOneLeTwo _ _ ⟨T, t, rfl⟩ cS, inter_subset_right, Set.ext fun x =>
      ⟨fun u => e.superset ⟨u.2, u.1.1.2⟩, fun u => ⟨⟨⟨hSubsetX (e.subset u).1, (e.subset u).2⟩, hD (e.subset u).1⟩, (e.subset u).1⟩⟩⟩
  have le : ∀ {Z Z'}, Closed2 X 𝓕 Z → Closed2 X 𝓕 Z' → Z ⊆ S → (Z ∩ D ⊆ Z' ∩ D ↔ Z ⊆ Z') := fun a b c =>
    ⟨fun u => h _ _ a b c (u.trans inter_subset_left), fun u => inter_subset_inter_left _ u⟩
  have lt : ∀ {Z Z'}, Closed2 X 𝓕 Z → Closed2 X 𝓕 Z' → Z ⊆ S → Z' ⊆ S → (Z ∩ D ⊂ Z' ∩ D ↔ Z ⊂ Z') := fun a b c d =>
    and_congr (le a b c) (not_congr (le b a d))
  have s1 : ∀ W, Subvariety2 X 𝓕 W → W ⊆ S → Subvariety2 D 𝓕 (W ∩ D) := fun W w c =>
    ⟨hClosedInter W w.1, by_contra fun u => w.2.1.elim fun x hx => h W ∅ w.1 hN.empty c (not_nonempty_iff_eq_empty.1 u).subset hx,
      fun Y Z y z u => by
        obtain ⟨Y, hYMem24, -, rfl⟩ := up Y y
        obtain ⟨Z, hZMem9, -, rfl⟩ := up Z z
        exact (w.2.2 Y Z hYMem24 hZMem9 (h W _ w.1 (hN.union _ _ hYMem24 hZMem9) c
          (u.trans (union_subset_union inter_subset_left inter_subset_left)))).imp
            (inter_subset_inter_left _) (inter_subset_inter_left _)⟩
  have s2 : ∀ Y, Subvariety2 D 𝓕 Y → ∃ W, Subvariety2 X 𝓕 W ∧ W ⊆ S ∧ W ∩ D = Y := fun Y y => by
    obtain ⟨W, w, c, rfl⟩ := up Y y.1
    exact ⟨W, ⟨w, y.2.1.mono inter_subset_left, fun Y Z a b u => (y.2.2 _ _ (hClosedInter Y a) (hClosedInter Z b) fun x hx =>
      (u hx.1).imp (fun v => ⟨v, hx.2⟩) fun v => ⟨v, hx.2⟩).imp (le w a c).1 (le w b c).1⟩, c, rfl⟩
  have ch : ∀ Z, Closed2 X 𝓕 Z → Z ⊆ S → chains2 D 𝓕 (Z ∩ D) = chains2 X 𝓕 Z := fun Z z c => Set.ext fun n =>
    ⟨fun ⟨k, hkInj, hkSpec4⟩ => by
      choose W basePoint20 hPointMem11 hPointEq8 using fun i => s2 _ (hkSpec4 i).1
      exact ⟨W, fun i i' u => (lt (basePoint20 i).1 (basePoint20 i').1 (hPointMem11 i) (hPointMem11 i')).1 (by rw [hPointEq8, hPointEq8]; exact hkInj u),
        fun i => ⟨basePoint20 i, (le (basePoint20 i).1 z (hPointMem11 i)).1 (by rw [hPointEq8]; exact (hkSpec4 i).2)⟩⟩,
    fun ⟨k, hkInj, hkSpec4⟩ => ⟨fun i => k i ∩ D, fun i i' u => (lt (hkSpec4 i).1.1 (hkSpec4 i').1.1 ((hkSpec4 i).2.trans c)
      ((hkSpec4 i').2.trans c)).2 (hkInj u), fun i => ⟨s1 _ (hkSpec4 i).1 ((hkSpec4 i).2.trans c), inter_subset_inter_left _ (hkSpec4 i).2⟩⟩⟩
  have hDimEq : ∀ Z, Closed2 X 𝓕 Z → Z ⊆ S → dim D 𝓕 (Z ∩ D) = dim X 𝓕 Z := fun Z z c => congrArg sSup (ch Z z c)
  have hCodimEq : ∀ W, Subvariety2 X 𝓕 W → W ⊆ S →
      sectionMassDefect D 𝓕 (fun Y => ∃ T, hNoetherian T ∧ T ⊆ S ∧ Y = T ∩ D) (W ∩ D) = sectionMassDefect X 𝓕 hNoetherian W := fun W w c => by
    obtain ⟨T, ⟨t1, t2⟩, hSubset47⟩ := hS0.2 W w
    have hSubsetS : T ⊆ S := hSubset47 ⟨hS, c⟩
    have a : IsLeast {n | ∃ Y, (∃ T, hNoetherian T ∧ T ⊆ S ∧ Y = T ∩ D) ∧ W ∩ D ⊆ Y ∧ dim D 𝓕 Y = n} (dim X 𝓕 T) :=
      ⟨⟨_, ⟨T, t1, hSubsetS, rfl⟩, inter_subset_inter_left _ t2, hDimEq T (hS0.1 T t1).1 hSubsetS⟩, by
        rintro _ ⟨_, ⟨T', u1, hTProp4, rfl⟩, hxMem15, rfl⟩
        rw [hDimEq T' (hS0.1 T' u1).1 hTProp4]
        exact hSecondConst _ _ (hSubset47 ⟨u1, (le w.1 (hS0.1 T' u1).1 c).1 hxMem15⟩)⟩
    have b : IsLeast {n | ∃ T, hNoetherian T ∧ W ⊆ T ∧ dim X 𝓕 T = n} (dim X 𝓕 T) :=
      ⟨⟨T, t1, t2, rfl⟩, by rintro _ ⟨T', u1, hTProp4, rfl⟩; exact hSecondConst _ _ (hSubset47 ⟨u1, hTProp4⟩)⟩
    unfold sectionMassDefect
    rw [a.csInf_eq, b.csInf_eq, hDimEq W w.1 c]
  have hDimDEq : chains2 D 𝓕 D = chains2 X 𝓕 S := (congrArg _ (inter_eq_right.2 hD).symm).trans (ch S cS subset_rfl)
  refine ⟨⟨empty_inter D ▸ hClosedInter ∅ hN.empty, fun Y Z y z => ?_, fun 𝒞 ⟨Y, hY⟩ c => ?_, ?_⟩, s1, hDimDEq, ⟨?_, fun Y y => ?_⟩,
    fun o V v => ?_⟩
  · obtain ⟨Y, hYMem24, -, rfl⟩ := up Y y
    obtain ⟨Z, hZMem9, -, rfl⟩ := up Z z
    rw [← union_inter_distrib_right]
    exact hClosedInter _ (hN.union _ _ hYMem24 hZMem9)
  · obtain ⟨Z, ⟨hZMem9, hSubsetS2, hInterMem⟩, m⟩ := hN.wf {Z | Closed2 X 𝓕 Z ∧ Z ⊆ S ∧ Z ∩ D ∈ 𝒞}
      ((up Y (c Y hY)).elim fun Z u => ⟨Z, u.1, u.2.1, by rw [u.2.2]; exact hY⟩) fun _ u => u.1
    refine ⟨Z ∩ D, hInterMem, fun Y' y u => ?_⟩
    obtain ⟨Z', a, b, rfl⟩ := up Y' (c Y' y)
    exact inter_subset_inter_left _ (m ⟨a, b, y⟩ ((le a hZMem9 b).1 u))
  · show BddAbove (chains2 D 𝓕 D)
    rw [hDimDEq]
    refine BddAbove.mono (t := chains2 X 𝓕 X) ?_ hN.bdd
    rintro n ⟨k, hkInj, hkSpec4⟩
    exact ⟨k, hkInj, fun i => ⟨(hkSpec4 i).1, (hkSpec4 i).2.trans fun x hx => cS.elim fun T u => (u.2.subset hx).1⟩⟩
  · rintro _ ⟨T, t1, t2, rfl⟩
    exact s1 T (hS0.1 T t1) t2
  · obtain ⟨W, w, c, rfl⟩ := s2 Y y
    obtain ⟨T, ⟨t1, t2⟩, hSubset47⟩ := hS0.2 W w
    refine ⟨T ∩ D, ⟨⟨T, t1, hSubset47 ⟨hS, c⟩, rfl⟩, inter_subset_inter_left _ t2⟩, ?_⟩
    rintro _ ⟨⟨T', u1, hTProp4, rfl⟩, hxMem15⟩
    exact inter_subset_inter_left _ (hSubset47 ⟨u1, (le w.1 (hS0.1 T' u1).1 c).1 hxMem15⟩)
  · obtain ⟨V, v1, v2, rfl⟩ := s2 V v
    refine ((o V v1).image (· ∩ D)).subset fun Y y => ?_
    obtain ⟨W, w, c, rfl⟩ := s2 Y y.1
    refine ⟨W, ⟨w, (le w.1 v1.1 c).1 y.2.1, fun W' w' u u' => ?_⟩, rfl⟩
    rw [← hCodimEq W w c, ← hCodimEq W' w' (u'.trans v2)]
    exact y.2.2 _ (s1 W' w' (u'.trans v2)) ((lt w.1 w'.1 c (u'.trans v2)).2 u) (inter_subset_inter_left _ u')

end Siegel4.uniformDimensionWitnessBound
