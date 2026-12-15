/- Reading edition
Develops a Noetherian closed-set structure, proving closure under intersection, finite
decomposition into maximal irreducible pieces, bounded chains, and strict growth of
dimension along proper inclusions of irreducible sets.
-/

import Mathlib
import P.Siegel.A.AbstractAtypicalIntersectionFramework
set_option autoImplicit false

namespace Siegel2.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}

private lemma subset_of_closed3 {W : Set A} (hW : Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma closed_inter2 {Y Z : Set A} (hY : Closed2 X 𝓕 Y) (hDataZ : Closed2 X 𝓕 Z) :
    Closed2 X 𝓕 (Y ∩ Z) := by
  obtain ⟨T, hT, rfl⟩ := hY
  obtain ⟨U, hU, rfl⟩ := hDataZ
  refine ⟨T ∪ U, Set.union_subset hT hU, ?_⟩
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hX, hT⟩, -, hU⟩
    exact ⟨hX, fun f hf => hf.elim (hT f) (hU f)⟩
  · rintro ⟨hX, h⟩
    exact ⟨⟨hX, fun f hf => h f (Or.inl hf)⟩, hX, fun f hf => h f (Or.inr hf)⟩

private lemma closed_sUnion_irreducible_cover (hN : NoetherianClosedSystem X 𝓕) (𝒞 : Set (Set A))
    (h𝒞 : 𝒞.Finite) (hc : ∀ Y ∈ 𝒞, Closed2 X 𝓕 Y) :
    Closed2 X 𝓕 (⋃₀ 𝒞) ∧ ∀ W, Subvariety2 X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y := by
  obtain ⟨t, rfl⟩ := h𝒞.exists_finset_coe
  clear h𝒞
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using hN.empty, fun W hW hsub => ?_⟩
    obtain ⟨x, hx⟩ := hW.2.1
    simpa using hsub hx
  | insert a t ha ih =>
    simp only [Finset.coe_insert, Set.mem_insert_iff, forall_eq_or_imp] at hc ⊢
    obtain ⟨hAllDefinable, hsub⟩ := ih hc.2
    rw [Set.sUnion_insert]
    refine ⟨hN.union _ _ hc.1 hAllDefinable, fun W hW hWSubset => ?_⟩
    rcases hW.2.2 _ _ hc.1 hAllDefinable hWSubset with h | h
    · exact ⟨a, Or.inl rfl, h⟩
    · obtain ⟨Y, hY, hWY⟩ := hsub W hW h
      exact ⟨Y, Or.inr hY, hWY⟩

private lemma exists_irreducible_decomposition (hN : NoetherianClosedSystem X 𝓕) (W : Set A) (hW : Closed2 X 𝓕 W) :
    ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, Subvariety2 X 𝓕 D ∧ D ⊆ W) ∧ W = ⋃₀ 𝒟 := by
  by_contra hNonzero
  obtain ⟨Y, ⟨hYClosed, hY⟩, hYMinimal⟩ := hN.wf
    {Y | Closed2 X 𝓕 Y ∧ ¬ ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, Subvariety2 X 𝓕 D ∧ D ⊆ Y) ∧
      Y = ⋃₀ 𝒟} ⟨W, hW, hNonzero⟩ (fun Y hY => hY.1)
  apply hY
  rcases Y.eq_empty_or_nonempty with rfl | hNeBot3
  · exact ⟨∅, Set.finite_empty, by simp, by simp⟩
  by_cases hirr : ∀ Y₁ Y₂, Closed2 X 𝓕 Y₁ → Closed2 X 𝓕 Y₂ → Y ⊆ Y₁ ∪ Y₂ → Y ⊆ Y₁ ∨ Y ⊆ Y₂
  · refine ⟨{Y}, Set.finite_singleton Y, fun D hD => ?_, (Set.sUnion_singleton Y).symm⟩
    rw [Set.mem_singleton_iff.mp hD]
    exact ⟨⟨hYClosed, hNeBot3, hirr⟩, le_rfl⟩
  push Not at hirr
  obtain ⟨Y₁, Y₂, h₁, h₂, hsub, hn₁, hn₂⟩ := hirr
  have cover : ∀ Z, Closed2 X 𝓕 Z → ¬ Y ⊆ Z → ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧
      (∀ D ∈ 𝒟, Subvariety2 X 𝓕 D ∧ D ⊆ Y ∩ Z) ∧ Y ∩ Z = ⋃₀ 𝒟 := by
    intro Z hDataZ hZProper
    by_contra hno
    have hle := hYMinimal ⟨closed_inter2 hYClosed hDataZ, hno⟩ Set.inter_subset_left
    exact hZProper fun x hx => (hle hx).2
  obtain ⟨leftCover, hf₁, hLeftPieces, he₁⟩ := cover Y₁ h₁ hn₁
  obtain ⟨rightCover, hf₂, hRightPieces, he₂⟩ := cover Y₂ h₂ hn₂
  refine ⟨leftCover ∪ rightCover, hf₁.union hf₂, ?_, ?_⟩
  · rintro D (hD | hD)
    · exact ⟨(hLeftPieces D hD).1, (hLeftPieces D hD).2.trans Set.inter_subset_left⟩
    · exact ⟨(hRightPieces D hD).1, (hRightPieces D hD).2.trans Set.inter_subset_left⟩
  · rw [Set.sUnion_union, ← he₁, ← he₂, ← Set.inter_union_distrib_left,
      Set.inter_eq_left.mpr hsub]

private lemma maximal_irreducibles_finite_cover (hN : NoetherianClosedSystem X 𝓕) (W : Set A) (hW : Closed2 X 𝓕 W) :
    {Y | Maximal (fun Y => Subvariety2 X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
      W = ⋃₀ {Y | Maximal (fun Y => Subvariety2 X 𝓕 Y ∧ Y ⊆ W) Y} := by
  obtain ⟨𝒟, hf, hD, he⟩ := exists_irreducible_decomposition hN W hW
  have hAllDefinable : ∀ D ∈ 𝒟, Closed2 X 𝓕 D := fun D hD' => (hD D hD').1.1
  have key : ∀ M, Maximal (· ∈ 𝒟) M → Maximal (fun Y => Subvariety2 X 𝓕 Y ∧ Y ⊆ W) M := by
    intro M hM
    refine ⟨hD M hM.1, fun Y hY hYSubset => ?_⟩
    obtain ⟨D, hD', hYSubsetD⟩ := (closed_sUnion_irreducible_cover hN 𝒟 hf hAllDefinable).2 Y hY.1
      (he ▸ hY.2)
    exact hYSubsetD.trans (hM.2 hD' (hYSubset.trans hYSubsetD))
  refine ⟨hf.subset fun M hM => ?_, ?_⟩
  · obtain ⟨D, hD', hMSubsetD⟩ := (closed_sUnion_irreducible_cover hN 𝒟 hf hAllDefinable).2 M hM.1.1
      (he ▸ hM.1.2)
    have hDSubM : D ⊆ M := hM.2 (hD D hD') hMSubsetD
    exact (Set.Subset.antisymm hMSubsetD hDSubM) ▸ hD'
  · refine Set.Subset.antisymm (fun x hx => ?_) (Set.sUnion_subset fun M hM => hM.1.2)
    rw [he] at hx
    obtain ⟨D, hD', hxD⟩ := hx
    obtain ⟨M, hDSubM, hM⟩ := hf.exists_le_maximal hD'
    exact ⟨M, key M hM, hDSubM hxD⟩

private lemma chains_bddAbove (hN : NoetherianClosedSystem X 𝓕) (W : Set A) : BddAbove (chains2 X 𝓕 W) :=
by
  refine BddAbove.mono ?_ hN.bdd
  rintro _ ⟨c, hc, hChainSpec3⟩
  exact ⟨c, hc, fun i => ⟨(hChainSpec3 i).1, subset_of_closed3 (hChainSpec3 i).1.1⟩⟩

private lemma dim_mono2 (hN : NoetherianClosedSystem X 𝓕) {W W' : Set A} (h : W ⊆ W') : dim X 𝓕 W ≤ dim X 𝓕 W' :=
  csSup_le_csSup' (chains_bddAbove hN W') fun _ ⟨c, hc, hChainSpec3⟩ =>
    ⟨c, hc, fun i => ⟨(hChainSpec3 i).1, (hChainSpec3 i).2.trans h⟩⟩

private lemma dim_isGreatest_chains (hN : NoetherianClosedSystem X 𝓕) {W : Set A} (hW : Subvariety2 X 𝓕 W) :
    IsGreatest (chains2 X 𝓕 W) (dim X 𝓕 W) := by
  have hNonzero : (chains2 X 𝓕 W).Nonempty :=
    ⟨0, fun _ => W, fun i j hij => absurd hij (by omega), fun _ => ⟨hW, le_rfl⟩⟩
  exact ⟨Nat.sSup_mem hNonzero (chains_bddAbove hN W), fun _ hm => le_csSup (chains_bddAbove hN W) hm⟩

private lemma succ_mem_chains_of_ssubset {W W' : Set A} {n : ℕ} (hn : n ∈ chains2 X 𝓕 W)
    (hW' : Subvariety2 X 𝓕 W') (h : W ⊂ W') : n + 1 ∈ chains2 X 𝓕 W' := by
  obtain ⟨c, hc, hChainSpec3⟩ := hn
  let c' : Fin (n + 2) → Set A := Fin.snoc (α := fun _ => Set A) c W'
  refine ⟨c', fun i j hij => ?_, fun i => ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast k => simpa [c'] using Set.ssubset_of_subset_of_ssubset (hChainSpec3 k).2 h
    | cast k =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
      | cast l => simpa [c'] using hc (Fin.castSucc_lt_castSucc_iff.mp hij)
  · induction i using Fin.lastCases with
    | last => simpa [c'] using hW'
    | cast k => simpa [c'] using ⟨(hChainSpec3 k).1, (hChainSpec3 k).2.trans h.subset⟩

private lemma dim_lt_of_ssubset_irreducible (hN : NoetherianClosedSystem X 𝓕) {W W' : Set A} (hW : Subvariety2 X 𝓕 W)
    (hW' : Subvariety2 X 𝓕 W') (h : W ⊂ W') : dim X 𝓕 W < dim X 𝓕 W' :=
  Nat.lt_of_succ_le
    (le_csSup (chains_bddAbove hN W') (succ_mem_chains_of_ssubset (dim_isGreatest_chains hN hW).1 hW' h))

theorem noetherian_dimension_theory : hNPos4 := by
  intro A X 𝓕 hN
  exact ⟨fun _ _ => closed_inter2, maximal_irreducibles_finite_cover hN,
    closed_sUnion_irreducible_cover hN, fun _ _ => dim_mono2 hN,
    fun _ hW => ⟨dim_isGreatest_chains hN hW, fun _ hW' => dim_lt_of_ssubset_irreducible hN hW hW'⟩⟩

end Siegel2.F
