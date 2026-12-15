/- Reading edition
Proves that transcendence bases descend along algebraic extensions of ℚ and establishes an
exchange lemma replacing part of a finite transcendence basis by a maximal algebraically
independent subfamily.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferentialBasisReduction
open ArithmeticCore.V.Vojta

theorem isTranscendenceBasis_rat_of_algebraic {E K : Type} [Field E] [Field K] [CharZero E] [CharZero K] [Algebra E K]
    [Algebra.IsAlgebraic ℚ E] {ι : Type} {x : ι → K} (h : IsTranscendenceBasis E x) : IsTranscendenceBasis ℚ x :=
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ E).2 h

namespace TranscendenceBasisExchange

variable {K : Type} [Field K] [CharZero K] {J : Type} {n : ℕ}

def sumIndexSet (A : Finset J) (T' : Finset (Fin n)) : Set (J ⊕ Fin n) :=
  Sum.inl '' (A : Set J) ∪ Sum.inr '' (T' : Set (Fin n))

theorem image_sumIndexSet (Y : J → K) (ξ : Fin n → K) (A : Finset J) (T' : Finset (Fin n)) :
    Sum.elim Y ξ '' sumIndexSet A T' = Set.range (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  ext z
  simp only [sumIndexSet, Set.image_union, Set.image_image, Sum.elim_inl, Sum.elim_inr, Set.Sum.elim_range,
    Set.mem_union, Set.mem_image, Set.mem_range, Finset.mem_coe, Subtype.exists, exists_prop]

theorem algebraicIndependent_of_indepOn_sumIndexSet (Y : J → K) (ξ : Fin n → K) (A : Finset J) (T' : Finset (Fin n))
    (h : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sumIndexSet A T')) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  let g : A ⊕ T' → sumIndexSet A T' := Sum.elim (fun j => ⟨Sum.inl j, Or.inl ⟨j, j.2, rfl⟩⟩)
    (fun t => ⟨Sum.inr t, Or.inr ⟨t, t.2, rfl⟩⟩)
  have hg : Function.Injective g := by
    rintro (a | a) (b | b) hab <;> have h := congrArg Subtype.val hab <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  convert h.comp g hg using 1
  funext z
  rcases z with z | z <;> rfl

end TranscendenceBasisExchange

open TranscendenceBasisExchange in
theorem exists_transcendenceBasis_exchange {K : Type} [Field K] [CharZero K] {J : Type} [Fintype J] (Y : J → K) {n : ℕ}
    (ξ : Fin n → K) (T : Finset (Fin n)) (hT : IsTranscendenceBasis ℚ fun t : T => ξ t) :
    ∃ (A : Finset J) (T' : Finset (Fin n)), T' ⊆ T ∧ A.card + T'.card = T.card ∧
      IsTranscendenceBasis ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) ∧
      ∀ j, IsAlgebraic (gen fun j : A => Y j) (Y j) := by
  classical
  obtain ⟨A, hA, hInsertSpec⟩ := Finset.exists_max_image
    (Finset.univ.filter fun A : Finset J => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sumIndexSet A ∅)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simp only [sumIndexSet, Finset.coe_empty, Set.image_empty, Set.union_empty]
      exact algebraicIndependent_empty_type⟩⟩
  have hCoeffAux4 : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sumIndexSet A ∅) := (Finset.mem_filter.1 hA).2
  have hAlg9 : ∀ j, IsAlgebraic (gen fun j : A => Y j) (Y j) := by
    intro j
    rw [gen, IntermediateField.isAlgebraic_adjoin_iff]
    have hr : Set.range (fun j : A => Y j) = Sum.elim Y ξ '' sumIndexSet A ∅ := by
      rw [image_sumIndexSet]; ext z; simp
    by_cases hj : j ∈ A
    · exact isAlgebraic_algebraMap (⟨Y j, Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range fun j : A => Y j))
    · by_contra hStepError
      have hInsert : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sumIndexSet (insert j A) ∅) := by
        have : sumIndexSet (insert j A) (∅ : Finset (Fin n)) = insert (Sum.inl j) (sumIndexSet A ∅) := by
          simp [sumIndexSet, Set.image_insert_eq]
        rw [this]
        exact hCoeffAux4.insert (by rw [← hr]; exact hStepError)
      have := hInsertSpec (insert j A) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hInsert⟩)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
  obtain ⟨T', hTMem10, hTMax⟩ := Finset.exists_max_image
    (T.powerset.filter fun T' => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sumIndexSet A T')) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, hCoeffAux4⟩⟩
  obtain ⟨hMatMul, hTProp⟩ := Finset.mem_filter.1 hTMem10
  rw [Finset.mem_powerset] at hMatMul
  have hB := algebraicIndependent_of_indepOn_sumIndexSet Y ξ A T' hTProp
  set B := Sum.elim (fun j : A => Y j) fun t : T' => ξ t
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range B)) K := by
    rw [hT.isAlgebraic_iff]
    rintro ⟨t, ht⟩
    by_cases hTLeSmallT : t ∈ T'
    · exact isAlgebraic_algebraMap
        (⟨ξ t, Algebra.subset_adjoin ⟨Sum.inr ⟨t, hTLeSmallT⟩, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range B))
    · by_contra hStepError
      have hInsert : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sumIndexSet A (insert t T')) := by
        have : sumIndexSet A (insert t T') = insert (Sum.inr t) (sumIndexSet A T') := by
          simp [sumIndexSet, Set.image_insert_eq, Set.union_insert]
        rw [this]
        exact hTProp.insert (by rw [image_sumIndexSet]; exact hStepError)
      have := hTMax (insert t T') (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset ht hMatMul), hInsert⟩)
      rw [Finset.card_insert_of_notMem hTLeSmallT] at this
      omega
  have hbasis : IsTranscendenceBasis ℚ B := hB.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have hcard := hbasis.cardinalMk_eq hT
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_inj, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_coe, Fintype.card_coe] at hcard
  exact ⟨A, T', hMatMul, hcard, hbasis, hAlg9⟩

end ArithmeticResults.LogCotangent2.DifferentialBasisReduction
