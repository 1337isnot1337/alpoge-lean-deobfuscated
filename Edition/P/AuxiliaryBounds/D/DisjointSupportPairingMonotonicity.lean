/- Reading edition
Shows folded sums preserve stabilizer invariance and polar membership, and proves that
adding disjointly supported orthogonal pieces does not decrease the local pairing value.
-/

module
public import P.AuxiliaryBounds.A.AdaptedPathMassDefectOverField
public import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2
public import P.AuxiliaryBounds.D.DisjointRestrictionIndependence
public import P.AuxiliaryBounds.F.FixedProjectionAndPolarDecomposition

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {σ : Type}


theorem foldr_fixedBy {Γ : Type} (Z : SampleDomain → Γ) (u : σ → h.W.M.F) (l : List σ) (hu : ∀ j ∈ l, Invariant2 Z (u j)) :
    Invariant2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (stabilizer_fixed_closed_subcone Z).1.zero
  | cons j l ih =>
    exact (stabilizer_fixed_closed_subcone Z).1.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem foldr_inFixedPolar (u : σ → h.W.M.F) (hu : ∀ j, InFixedPolar (u j)) (l : List σ) :
    InFixedPolar ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact fun _ _ => by simp
  | cons j l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.polar_weighted_box.2.1 _ _ (hu j) ih

theorem fixedBy_restrictTo_mono {I K : Finset CoordSlot} {x : h.W.M.F} (hx : Invariant2 (restrictTo I) x) (hIK : I ⊆ K) : Invariant2 (restrictTo K) x :=
  hx.mono (RenamingInvariance.pair_index_mutual_dependence ((RenamingInvariance.restrict_dependsOn I).mono (by exact_mod_cast hIK)))

variable [DecidableEq σ]

theorem b_le_of_disjoint_additions (hI : AdaptedPathDistanceIdentity h) (p : Place2 L) {y : h.W.M.F} (hy : y.mean2 = 0) (u : σ → h.W.M.F)
    (I : σ → Finset CoordSlot) (hu : ∀ j, InAdaptedPathRange h (u j)) (huf : ∀ j, Invariant2 (restrictTo (I j)) (u j))
    (hu0 : ∀ j, InFixedPolar (u j)) (S : Set σ) (hOrthogonal7 : ∀ j ∈ S, pairing2 y (u j) = 0) :
    ∀ (l : List σ) (K : Finset CoordSlot) (x : h.W.M.F), (∀ j ∈ l, j ∈ S) → (∀ j ∈ l, Disjoint K (I j)) →
      l.Pairwise (fun a b => Disjoint (I a) (I b)) → Invariant2 (restrictTo K) x → InFixedPolar x →
      (h.stageFactor p).b y ((h.stageFactor p).nu2 x) ≤ (h.stageFactor p).b y ((h.stageFactor p).nu2 (x ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)) := by
  intro l
  haveI := h.toExt.isDense
  induction l with
  | nil => intro K x _ _ _ _ _; simp
  | cons j l ih =>
    intro K x hS hK hp hx hx0
    simp only [List.map_cons, List.foldr_cons]
    rw [List.pairwise_cons] at hp
    have hKM : Disjoint K (I j ∪ l.toFinset.biUnion I) := Finset.disjoint_union_right.mpr
      ⟨hK j (by simp), (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hK k (by simp [List.mem_toFinset.mp hk])⟩
    have hHeadFixedOnUnion : Invariant2 (restrictTo (I j ∪ l.toFinset.biUnion I)) (u j) := fixedBy_restrictTo_mono (huf j) Finset.subset_union_left
    have hFoldFixedOnUnion : Invariant2 (restrictTo (I j ∪ l.toFinset.biUnion I)) ((l.map u).foldr (· ⊞₂ ·) 0) :=
      foldr_fixedBy _ u l fun k hk => fixedBy_restrictTo_mono (huf k)
        ((Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk)).trans Finset.subset_union_right)
    have hSecondConclusion := (dist_box_and_assoc_of_indep (ZeroEstimates.indep_restrictTo_of_disjoint hKM) hx0 hx hHeadFixedOnUnion hFoldFixedOnUnion).2
    rw [hSecondConclusion]
    obtain ⟨a, hMem76, hAMem11⟩ := hu j
    have hDisjoint20 : Disjoint (I j) K := (hK j (by simp)).symm
    have hoff := pairing_add_gram_le hI p (ZeroEstimates.indep_restrictTo_of_disjoint hDisjoint20) hMem76 (by rw [hAMem11]; exact huf j) hx hx0.mean2 hy
    rw [hAMem11, hOrthogonal7 j (hS j (by simp)), add_zero] at hoff
    refine hoff.trans (ih (K ∪ I j) (x ⊞₂ u j) (fun k hk => hS k (by simp [hk]))
      (fun k hk => Finset.disjoint_union_left.mpr ⟨hK k (by simp [hk]), hp.1 k hk⟩) hp.2
      ((stabilizer_fixed_closed_subcone _).1.box _ (fixedBy_restrictTo_mono hx Finset.subset_union_left) _
        (fixedBy_restrictTo_mono (huf j) Finset.subset_union_right)) (h.polar_weighted_box.2.1 _ _ hx0 (hu0 j)))

theorem b_single_le_folded_sum (hI : AdaptedPathDistanceIdentity h) (p : Place2 L) {y : h.W.M.F} (hy : y.mean2 = 0) (u : σ → h.W.M.F)
    (I : σ → Finset CoordSlot) (hu : ∀ j, InAdaptedPathRange h (u j)) (huf : ∀ j, Invariant2 (restrictTo (I j)) (u j))
    (hu0 : ∀ j, InFixedPolar (u j)) (i : σ) (hOrthogonal7 : ∀ j, j ≠ i → pairing2 y (u j) = 0) (J : Finset CoordSlot) (ρ : h.W.M.F)
    (hρ : Invariant2 (restrictTo J) ρ) (hPolar7 : InFixedPolar ρ) :
    ∀ l : List σ, i ∈ l → l.Nodup → (∀ j ∈ l, Disjoint J (I j)) → l.Pairwise (fun a b => Disjoint (I a) (I b)) →
      (h.stageFactor p).b y ((h.stageFactor p).nu2 (u i ⊞₂ ρ)) ≤
        (h.stageFactor p).b y ((h.stageFactor p).nu2 ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ)) := by
  intro l
  haveI := h.toExt.isDense
  induction l with
  | nil => intro hi; simp at hi
  | cons j l ih =>
    intro hi hnd hDisjointEach hp
    simp only [List.map_cons, List.foldr_cons]
    rw [List.pairwise_cons] at hp
    rw [List.nodup_cons] at hnd
    have hDisjointTailUnion : Disjoint J (l.toFinset.biUnion I) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hDisjointEach k (by simp [List.mem_toFinset.mp hk])
    have hjl : Disjoint (I j) (l.toFinset.biUnion I) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have hDisjointHead : Disjoint J (I j) := hDisjointEach j (by simp)
    have hFoldFixedOnTail : Invariant2 (restrictTo (l.toFinset.biUnion I)) ((l.map u).foldr (· ⊞₂ ·) 0) :=
      foldr_fixedBy _ u l fun k hk => fixedBy_restrictTo_mono (huf k) (Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk))
    have hF0 := foldr_inFixedPolar u hu0 l
    by_cases hji : j = i
    · subst hji
      have hM : Disjoint J (I j ∪ l.toFinset.biUnion I) := Finset.disjoint_union_right.mpr ⟨hDisjointHead, hDisjointTailUnion⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := box_comm _ _
          _ = (ρ ⊞₂ u j) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 :=
            (dist_box_and_assoc_of_indep (ZeroEstimates.indep_restrictTo_of_disjoint hM) hPolar7 hρ (fixedBy_restrictTo_mono (huf j) Finset.subset_union_left)
              (fixedBy_restrictTo_mono hFoldFixedOnTail Finset.subset_union_right)).2
          _ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by rw [box_comm ρ (u j)]
      rw [he]
      exact b_le_of_disjoint_additions hI p hy u I hu huf hu0 {k | k ≠ j} (fun k hk => hOrthogonal7 k hk) l (I j ∪ J) (u j ⊞₂ ρ)
        (fun k hk => by rintro rfl; exact hnd.1 hk)
        (fun k hk => Finset.disjoint_union_left.mpr ⟨hp.1 k hk, hDisjointEach k (by simp [hk])⟩) hp.2
        ((stabilizer_fixed_closed_subcone _).1.box _ (fixedBy_restrictTo_mono (huf j) Finset.subset_union_left) _
          (fixedBy_restrictTo_mono hρ Finset.subset_union_right)) (h.polar_weighted_box.2.1 _ _ (hu0 j) hPolar7)
    · have hIMemTail : i ∈ l := by
        rcases List.mem_cons.mp hi with h' | h'
        · exact absurd h'.symm hji
        · exact h'
      have hM : Disjoint J (l.toFinset.biUnion I ∪ I j) := Finset.disjoint_union_right.mpr ⟨hDisjointTailUnion, hDisjointHead⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ u j) := by
              rw [box_comm _ ρ, box_comm (u j)]
          _ = (ρ ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ u j :=
            (dist_box_and_assoc_of_indep (ZeroEstimates.indep_restrictTo_of_disjoint hM) hPolar7 hρ (fixedBy_restrictTo_mono hFoldFixedOnTail Finset.subset_union_left)
              (fixedBy_restrictTo_mono (huf j) Finset.subset_union_right)).2
          _ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by rw [box_comm ρ]
      rw [he]
      obtain ⟨a, hMem76, hAMem11⟩ := hu j
      have hDisjoint20 : Disjoint (I j) (l.toFinset.biUnion I ∪ J) := Finset.disjoint_union_right.mpr ⟨hjl, hDisjointHead.symm⟩
      have hoff := pairing_add_gram_le hI p (ZeroEstimates.indep_restrictTo_of_disjoint hDisjoint20) hMem76 (by rw [hAMem11]; exact huf j)
        ((stabilizer_fixed_closed_subcone _).1.box _ (fixedBy_restrictTo_mono hFoldFixedOnTail Finset.subset_union_left) _ (fixedBy_restrictTo_mono hρ Finset.subset_union_right))
        (h.polar_weighted_box.2.1 _ _ hF0 hPolar7).mean2 hy
      rw [hAMem11, hOrthogonal7 j hji, add_zero] at hoff
      exact (ih hIMemTail hnd.2 (fun k hk => hDisjointEach k (by simp [hk])) hp.2).trans hoff

end ZeroEstimates.Field.Quantitative2
