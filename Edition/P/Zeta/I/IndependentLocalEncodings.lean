/- Reading edition
Builds disjoint finite coordinate sets with prescribed configuration counts and encodes
points by their restrictions, characterizing equality of pairs and tuples of such maps to
produce adapted families with block locality.
-/

module

public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies

@[expose] public section

noncomputable section

namespace ZetaTheory.GridApproximation.IndependentEncodings

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality

theorem exists_disjoint_index_sets_card_eq (q : ℕ) (hq : 0 < q) : ∀ (n : ℕ) (I : Finset CoordSlot),
    ∃ J : Fin n → Finset CoordSlot, (∀ i, Disjoint I (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
      ∀ i, Fintype.card (localConfig (J i)) = q
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, I => by
    obtain ⟨J₀, hJ₀, hc₀⟩ := exists_disjoint_coordinates_card I hq
    obtain ⟨J, hDisj, hd, hc⟩ := exists_disjoint_index_sets_card_eq q hq n (I ∪ J₀)
    refine ⟨Fin.cons (α := fun _ => Finset CoordSlot) J₀ J, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hJ₀
      · simpa using (Finset.disjoint_union_left.1 (hDisj i)).1
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using (Finset.disjoint_union_left.1 (hDisj j)).2
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa using ((Finset.disjoint_union_left.1 (hDisj i)).2).symm
        | succ j => simpa using hd i j (fun h => hij (by rw [h]))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hc₀
      · simpa using hc i

theorem card_localConfig_eq_prod_size (J : Finset CoordSlot) : Fintype.card (localConfig J) = ∏ n ∈ J, SizedIndex.size n := by
  rw [Fintype.card_pi, ← Finset.prod_coe_sort J]
  simp

def localEncoding {Γ : Type} [Fintype Γ] (J : Finset CoordSlot) (h : Fintype.card (localConfig J) = Fintype.card Γ) :
    SampleDomain → Γ :=
  fun ω => Fintype.equivOfCardEq h (restrictTo J ω)

theorem localEncoding_eq_iff {Γ : Type} [Fintype Γ] (J : Finset CoordSlot)
    (h : Fintype.card (localConfig J) = Fintype.card Γ) (ω ω' : SampleDomain) :
    localEncoding J h ω = localEncoding J h ω' ↔ ∀ n ∈ J, ω n = ω' n := by
  unfold localEncoding
  rw [(Fintype.equivOfCardEq h).injective.eq_iff]
  constructor
  · intro e n hn
    exact congrFun e ⟨n, hn⟩
  · intro e
    funext n
    exact e n n.2

theorem pair_eq_iff_of_determined {Γ Δ : Type} {E : SampleDomain → Γ} {F : SampleDomain → Δ} {J K : Finset CoordSlot}
    (hE : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) (hF : ∀ ω ω', F ω = F ω' ↔ ∀ n ∈ K, ω n = ω' n)
    (ω ω' : SampleDomain) : pair2 E F ω = pair2 E F ω' ↔ ∀ n ∈ J ∪ K, ω n = ω' n := by
  simp only [pair2, Prod.mk.injEq, hE, hF, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2⟩ n (hn | hn)
    exacts [h1 n hn, h2 n hn]
  · intro H
    exact ⟨fun n hn => H n (Or.inl hn), fun n hn => H n (Or.inr hn)⟩

theorem tuple_eq_iff_of_determined {κ Γ : Type} [Fintype κ] {E : κ → SampleDomain → Γ} {J : κ → Finset CoordSlot}
    (h : ∀ k ω ω', E k ω = E k ω' ↔ ∀ n ∈ J k, ω n = ω' n) (ω ω' : SampleDomain) :
    (fun k => E k ω) = (fun k => E k ω') ↔ ∀ n ∈ Finset.univ.biUnion J, ω n = ω' n := by
  rw [funext_iff]
  simp only [h, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro H n ⟨k, hk⟩
    exact H k n hk
  · intro H k n hk
    exact H n ⟨k, hk⟩

theorem copySupport_is_of_determined {Γ : Type} {E : SampleDomain → Γ} {J : Finset CoordSlot}
    (h : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) : (SignedDigitExpansion.copySupport J).Is E := by
  rw [copySupport_is_iff_ker_eq_agreeOn]
  refine Setoid.ext fun ω ω' => ?_
  rw [Setoid.ker_def, h]
  show _ ↔ Setoid.ker (fun (ω : SampleDomain) (n : J) => ω n) ω ω'
  rw [Setoid.ker_def, funext_iff, Subtype.forall]

theorem dependsOn_of_determined2 {Γ : Type} {E : SampleDomain → Γ} {J : Finset CoordSlot}
    (h : ∀ ω ω', E ω = E ω' ↔ ∀ n ∈ J, ω n = ω' n) : DependsOn E (J : Set CoordSlot) :=
  fun ω ω' h' => (h ω ω').2 fun n hn => h' n (Finset.mem_coe.2 hn)

end ZetaTheory.GridApproximation.IndependentEncodings

namespace ZetaTheory.GridApproximation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality ZetaTheory.GridApproximation.IndependentEncodings

theorem exists_independent_adapted_family {r : ℕ} {ν Θ Γ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ] [Nonempty Θ]
    [Fintype Γ] [Nonempty Γ] (I : Finset CoordSlot) :
    ∃ (X : Fin (r + 1) × ν → SampleDomain → Γ) (T : SampleDomain → Θ) (B : Fin (r + 1) → SignedDigitExpansion) (J : Finset CoordSlot),
      Disjoint I J ∧ DependsOn (pair2 (fun o x => X x o) T) (J : Set CoordSlot) ∧
      Uniform2 (pair2 (fun o x => X x o) T) ∧ (∀ l, (B l).I ⊆ J) ∧
      (∀ l, (B l).Is (pair2 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o)) ∧
      ∀ l, (B l).isLocalOffBlock fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o := by
  classical
  obtain ⟨coordSet, hDisjI, hCardEq⟩ := exists_disjoint_coordinates_card I (Fintype.card_pos (α := Θ))
  obtain ⟨coordFam, hDisjUnion, hPairDisj, hcF⟩ := exists_disjoint_index_sets_card_eq (Fintype.card Γ) Fintype.card_pos
    (Fintype.card (Fin (r + 1) × ν)) (I ∪ coordSet)
  obtain ⟨e⟩ : Nonempty (Fin (r + 1) × ν ≃ Fin (Fintype.card (Fin (r + 1) × ν))) :=
    ⟨Fintype.equivFin _⟩
  set jFam : Fin (r + 1) × ν → Finset CoordSlot := fun x => coordFam (e x) with hJx
  have hcx : ∀ x, Fintype.card (localConfig (jFam x)) = Fintype.card Γ := fun x => hcF (e x)
  have hDisjCoords : ∀ x, Disjoint coordSet (jFam x) := fun x => (Finset.disjoint_union_left.1 (hDisjUnion (e x))).2
  have hxI : ∀ x, Disjoint I (jFam x) := fun x => (Finset.disjoint_union_left.1 (hDisjUnion (e x))).1
  have hxx : ∀ x y, x ≠ y → Disjoint (jFam x) (jFam y) := fun x y h => hPairDisj _ _ (e.injective.ne h)
  let T : SampleDomain → Θ := localEncoding coordSet hCardEq
  let X : Fin (r + 1) × ν → SampleDomain → Γ := fun x => localEncoding (jFam x) (hcx x)
  have hT : ∀ ω ω', T ω = T ω' ↔ ∀ n ∈ coordSet, ω n = ω' n := localEncoding_eq_iff coordSet hCardEq
  have hX : ∀ x ω ω', X x ω = X x ω' ↔ ∀ n ∈ jFam x, ω n = ω' n := fun x => localEncoding_eq_iff _ _
  have hP := pair_eq_iff_of_determined (tuple_eq_iff_of_determined hX) hT
  have hPairwiseDisj : ((Finset.univ : Finset (Fin (r + 1) × ν)) : Set (Fin (r + 1) × ν)).PairwiseDisjoint jFam :=
    fun x _ y _ h => hxx x y h
  have hdU : Disjoint (Finset.univ.biUnion jFam) coordSet :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun x _ => (hDisjCoords x).symm
  refine ⟨X, T, fun l => SignedDigitExpansion.copySupport (coordSet ∪ (Finset.univ : Finset {x : Fin (r + 1) × ν // x.1 < l}).biUnion
    fun x => jFam x.1), Finset.univ.biUnion jFam ∪ coordSet, ?_, dependsOn_of_determined2 hP, ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_union_right.2 ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun x _ => hxI x, hDisjI⟩
  · refine nondegenerate_of_copySupport_card (copySupport_is_of_determined hP) ?_
    calc Fintype.card (localConfig (Finset.univ.biUnion jFam ∪ coordSet))
        = (∏ x, ∏ n ∈ jFam x, SizedIndex.size n) * ∏ n ∈ coordSet, SizedIndex.size n := by
          rw [card_localConfig_eq_prod_size, Finset.prod_union hdU, Finset.prod_biUnion hPairwiseDisj]
      _ = (∏ _x : Fin (r + 1) × ν, Fintype.card Γ) * Fintype.card Θ := by
          simp only [← card_localConfig_eq_prod_size, hcx, hCardEq]
      _ = Fintype.card ((Fin (r + 1) × ν → Γ) × Θ) := by
          rw [Fintype.card_prod, Fintype.card_fun, Finset.prod_const, Finset.card_univ]
  · intro l
    refine Finset.union_subset Finset.subset_union_right ?_
    refine Finset.biUnion_subset.2 fun x _ => ?_
    exact (Finset.subset_biUnion_of_mem jFam (Finset.mem_univ x.1)).trans Finset.subset_union_left
  · intro l
    exact copySupport_is_of_determined (pair_eq_iff_of_determined hT (tuple_eq_iff_of_determined fun x => hX x.1))
  · intro l
    refine depends_off_of_disjoint (J := (Finset.univ : Finset {x : Fin (r + 1) × ν // l ≤ x.1}).biUnion
      fun x => jFam x.1) ?_ (dependsOn_of_determined2 (tuple_eq_iff_of_determined fun x => hX x.1))
    refine Finset.disjoint_union_left.2 ⟨(Finset.disjoint_biUnion_right _ _ _).2 fun y _ => hDisjCoords y.1, ?_⟩
    refine (Finset.disjoint_biUnion_left _ _ _).2 fun x _ => (Finset.disjoint_biUnion_right _ _ _).2 fun y _ => ?_
    refine hxx _ _ fun h => ?_
    have hx := x.2
    rw [h] at hx
    exact absurd y.2 (not_le.2 hx)

end ZetaTheory.GridApproximation
