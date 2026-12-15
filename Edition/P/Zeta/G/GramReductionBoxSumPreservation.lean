/- Reading edition
Proves step-cancellation closure under iterated box addition and establishes by list
induction that reduction preserves the Gram pairing against nonempty finite box sums of
mutually cancelling filtrations with opposites.
-/

module

public import P.Zeta.H.HeightTransferSiteReductionLaws

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ImportedHeightTransferSite.GramBoxSumPreservation
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L}
  (S : ImportedHeightTransferSite h c p)

theorem gram_reduce_boxAdd_eq_of_cancels {u u' x t : h.W.M.F} (hu : Quantitative2.InAdaptedPathRange h u) (hu' : Quantitative2.InAdaptedPathRange h u') (hTopNegCompatible : Filtration2.IsOpposite u u')
    (hx : Filtration2.CancelsOnSteps u u' x) (ht : Filtration2.CancelsOnSteps u u' t) (e : pairing2 (S.reduce2 x) (S.reduce2 t) = pairing2 x t) :
    pairing2 (S.reduce2 x) (S.reduce2 (t ⊞₂ u)) = pairing2 x (t ⊞₂ u) := by
  obtain ⟨kt, -, hKtSpec⟩ := reduce_preserves_cancel_gram_box S hu hu' hTopNegCompatible ht
  obtain ⟨kx, hKxSpec, -⟩ := reduce_preserves_cancel_gram_box S hu hu' hTopNegCompatible hx
  rw [hKtSpec, (isOpposite_reduce S hu hu' hTopNegCompatible).inner_box_left_of_compatible kt kx, hTopNegCompatible.inner_box_left_of_compatible ht hx, e, hKxSpec]

theorem cancelsOnSteps_foldr_boxAdd {n n' : h.W.M.F} (hTopNegCompatible : Filtration2.IsOpposite n n') {σ : Type} (u : σ → h.W.M.F) :
    ∀ l : List σ, (∀ i ∈ l, Filtration2.CancelsOnSteps n n' (u i)) → Filtration2.CancelsOnSteps n n' ((l.map u).foldr (· ⊞₂ ·) 0)
  | [], _ => hTopNegCompatible.compatible_const 0
  | a :: l, hl => hTopNegCompatible.compatible_box (hl a List.mem_cons_self)
      (cancelsOnSteps_foldr_boxAdd hTopNegCompatible u l fun i hi => hl i (List.mem_cons_of_mem _ hi))

theorem gram_reduce_foldr_boxAdd_eq {σ : Type} (u u' : σ → h.W.M.F) (x : h.W.M.F) :
    ∀ l : List σ, l ≠ [] → (∀ i ∈ l, Quantitative2.InAdaptedPathRange h (u i) ∧ Quantitative2.InAdaptedPathRange h (u' i) ∧ Filtration2.IsOpposite (u i) (u' i) ∧
      Filtration2.CancelsOnSteps (u i) (u' i) x ∧ ∀ j ∈ l, Filtration2.CancelsOnSteps (u i) (u' i) (u j)) →
    pairing2 (S.reduce2 x) (S.reduce2 ((l.map u).foldr (· ⊞₂ ·) 0)) = pairing2 x ((l.map u).foldr (· ⊞₂ ·) 0)
  | [], h0, _ => absurd rfl h0
  | [a], _, hl => by
      obtain ⟨hu, hu', hTopNegCompatible, hx, -⟩ := hl a List.mem_cons_self
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, box_zero]
      exact (reduce_preserves_cancel_gram_box S hu hu' hTopNegCompatible hx).2.1
  | a :: b :: l, _, hl => by
      obtain ⟨hu, hu', hTopNegCompatible, hx, hj⟩ := hl a List.mem_cons_self
      have ht : Filtration2.CancelsOnSteps (u a) (u' a) (((b :: l).map u).foldr (· ⊞₂ ·) 0) :=
        cancelsOnSteps_foldr_boxAdd hTopNegCompatible u (b :: l) fun j hj' => hj j (List.mem_cons_of_mem _ hj')
      have ih := gram_reduce_foldr_boxAdd_eq u u' x (b :: l) (List.cons_ne_nil _ _) fun i hi => by
        obtain ⟨p1, p2, hLeft13, hRight11, hOthers⟩ := hl i (List.mem_cons_of_mem _ hi)
        exact ⟨p1, p2, hLeft13, hRight11, fun j hj' => hOthers j (List.mem_cons_of_mem _ hj')⟩
      rw [List.map_cons, List.foldr_cons, box_comm (u a)]
      exact gram_reduce_boxAdd_eq_of_cancels S hu hu' hTopNegCompatible hx ht ih

theorem gram_reduce_finsetBoxSum_eq {σ : Type} (s : Finset σ) (u u' : σ → h.W.M.F) (x : h.W.M.F) (hs : s.Nonempty)
    (hg : ∀ i ∈ s, Quantitative2.InAdaptedPathRange h (u i) ∧ Quantitative2.InAdaptedPathRange h (u' i) ∧ Filtration2.IsOpposite (u i) (u' i) ∧ Filtration2.CancelsOnSteps (u i) (u' i) x ∧
      ∀ j ∈ s, Filtration2.CancelsOnSteps (u i) (u' i) (u j)) :
    pairing2 (S.reduce2 x) (S.reduce2 (coneSum s u)) = pairing2 x (coneSum s u) := by
  unfold coneSum
  refine gram_reduce_foldr_boxAdd_eq S u u' x s.toList (fun h0 => hs.ne_empty (Finset.toList_eq_nil.1 h0)) fun i hi => ?_
  obtain ⟨p1, p2, hLeft13, hRight11, hOthers⟩ := hg i (Finset.mem_toList.1 hi)
  exact ⟨p1, p2, hLeft13, hRight11, fun j hj => hOthers j (Finset.mem_toList.1 hj)⟩

end ZetaTheory.ImportedHeightTransferSite.GramBoxSumPreservation

end
