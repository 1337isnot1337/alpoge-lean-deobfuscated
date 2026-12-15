/- Reading edition
Basic facts for iterated pairwise combination over a finite set, including vanishing on
zero data, partial sums as folds, an insertion induction scheme, and superadditivity of
pairings.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.HasVanishingBaseTail
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {σ X : Type} [DecidableEq σ] [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

def coordinateSubmodule (s : Finset σ) (u : σ → X) (A : Finset σ) : X :=
  coneSum s fun j => if j ∈ A then u j else 0

theorem foldr_box_eq_of_all_zero (l : List σ) (v : σ → X) (z : X) (hWitness : ∀ j ∈ l, v j = 0) :
    (l.map v).foldr (· ⊞₂ ·) z = z := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [hWitness a List.mem_cons_self, ih fun j hj => hWitness j (List.mem_cons_of_mem a hj), zero_box]

theorem partialSum_drop_eq_foldr (s : Finset σ) (u : σ → X) (n : ℕ) :
    coordinateSubmodule s u (s.toList.drop n).toFinset = ((s.toList.drop n).map u).foldr (· ⊞₂ ·) 0 := by
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hdis : List.Disjoint (s.toList.take n) (s.toList.drop n) := List.disjoint_take_drop hnd le_rfl
  unfold coordinateSubmodule coneSum
  conv_lhs => rw [← List.take_append_drop n s.toList]
  rw [List.map_append, List.foldr_append, foldr_box_eq_of_all_zero]
  · congr 1
    refine List.map_congr_left fun j hj => ?_
    simp [List.mem_toFinset.2 hj]
  · intro j hj
    have : j ∉ s.toList.drop n := fun h => hdis hj h
    simp [List.mem_toFinset, this]

theorem finset_box_induction (s : Finset σ) (Q : Finset σ → Prop) (h0 : Q ∅)
    (hStepDistLe : ∀ (A : Finset σ) (k : σ), A ⊆ s → k ∈ s → k ∉ A →
      (∀ (Y : Type) [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] (u : σ → Y),
        coordinateSubmodule s u (insert k A) = u k ⊞₂ coordinateSubmodule s u A) →
      Q A → Q (insert k A)) : Q s := by
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have key : ∀ m n : ℕ, n + m = s.toList.length → Q (s.toList.drop n).toFinset := by
    intro m
    induction m with
    | zero =>
      intro n hn
      rw [Nat.add_zero] at hn
      subst hn
      rw [List.drop_length, List.toFinset_nil]
      exact h0
    | succ m ih =>
      intro n hn
      have hlt : n < s.toList.length := by omega
      have hd : s.toList.drop n = s.toList[n] :: s.toList.drop (n + 1) := List.drop_eq_getElem_cons hlt
      have hDropNodup : (s.toList.drop n).Nodup := hnd.sublist (List.drop_sublist _ _)
      rw [hd] at hDropNodup
      have hk : s.toList[n] ∉ (s.toList.drop (n + 1)).toFinset := by
        rw [List.mem_toFinset]; exact (List.nodup_cons.1 hDropNodup).1
      have hsub : (s.toList.drop (n + 1)).toFinset ⊆ s := by
        intro j hj
        rw [List.mem_toFinset] at hj
        exact Finset.mem_toList.1 (List.mem_of_mem_drop hj)
      have hGetElemMem : s.toList[n] ∈ s := Finset.mem_toList.1 (List.getElem_mem hlt)
      have hDropToFinsetEq : (s.toList.drop n).toFinset = insert s.toList[n] (s.toList.drop (n + 1)).toFinset := by
        rw [hd, List.toFinset_cons]
      rw [hDropToFinsetEq]
      refine hStepDistLe _ _ hsub hGetElemMem hk (fun Y _ _ _ u => ?_) (ih (n + 1) (by omega))
      rw [← hDropToFinsetEq, partialSum_drop_eq_foldr, partialSum_drop_eq_foldr, hd, List.map_cons, List.foldr_cons]
  have := key s.toList.length 0 (by omega)
  simpa using this

theorem coordinate_sum_empty (s : Finset σ) (u : σ → X) : coordinateSubmodule s u ∅ = 0 := by
  unfold coordinateSubmodule coneSum
  exact foldr_box_eq_of_all_zero _ _ _ fun j _ => by simp

theorem partialSum_univ_eq_sum (s : Finset σ) (u : σ → X) : coordinateSubmodule s u s = coneSum s u := by
  unfold coordinateSubmodule
  exact finsetBoxSum_congr fun i hi => by simp [hi]

theorem sum_gram_le_gram_total (s : Finset σ) (u : σ → X) (z : X) : ∑ j ∈ s, pairing2 z (u j) ≤ pairing2 z (coneSum s u) := by
  rw [← partialSum_univ_eq_sum s u]
  refine finset_box_induction s (fun A => ∑ j ∈ A, pairing2 z (u j) ≤ pairing2 z (coordinateSubmodule s u A)) ?_ ?_
  · simp [coordinate_sum_empty]
  · intro A k _ _ hkNotMem2 auxiliaryBlockCompatibility hQ
    show ∑ j ∈ insert k A, pairing2 z (u j) ≤ pairing2 z (coordinateSubmodule s u (insert k A))
    rw [Finset.sum_insert hkNotMem2, auxiliaryBlockCompatibility X u]
    linarith [inner_box_left_of_compatible z (u k) (coordinateSubmodule s u A)]

theorem dist_finset_box_sum_le_sum_dist15 (s : Finset σ) (u v : σ → X) :
    dist (coneSum s u) (coneSum s v) ≤ ∑ j ∈ s, dist (u j) (v j) := by
  rw [← partialSum_univ_eq_sum s u, ← partialSum_univ_eq_sum s v]
  refine finset_box_induction s (fun A => dist (coordinateSubmodule s u A) (coordinateSubmodule s v A) ≤ ∑ j ∈ A, dist (u j) (v j)) ?_ ?_
  · simp [coordinate_sum_empty]
  · intro A k _ _ hkNotMem2 auxiliaryBlockCompatibility hQ
    show dist (coordinateSubmodule s u (insert k A)) (coordinateSubmodule s v (insert k A)) ≤ ∑ j ∈ insert k A, dist (u j) (v j)
    rw [Finset.sum_insert hkNotMem2, auxiliaryBlockCompatibility X u, auxiliaryBlockCompatibility X v]
    linarith [dist_box_eq_of_compatible (u k) (coordinateSubmodule s u A) (v k) (coordinateSubmodule s v A)]

end ZetaTheory.ZeroDensityData2.HasVanishingBaseTail

end
