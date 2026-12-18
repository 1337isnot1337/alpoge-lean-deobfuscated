/- Reading edition
Expresses a determinant of concatenated rows as a wedge pairing, identifies its
coefficients with signed complementary minors, and proves independence of wedges selected
from a basis. It also proves signed-reindex invariance of absolute log projective height
and assembles a wedge orthogonal complement basis. The archive name
`affine_height_signed_reindex` concerns projective height, not affine height, and
`hNonzero` twice binds an inequality of indices or subsets, not a nonvanishing fact.
-/

import P.ExplicitBounds.S.SubspaceTheoremReductionStatements
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2.Subspace2
open _root_.NumberField Matrix Function

namespace ComplementaryWedges

variable {K : Type} [Field K] {n k m : ℕ}

def finBlockEquiv (h : k + m = n) : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h)

def appendBlocks {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) : Fin n → X :=
  fun i => Sum.elim f g ((finBlockEquiv h).symm i)

theorem append_blocks_inl {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin k) :
    appendBlocks h f g (finBlockEquiv h (Sum.inl a)) = f a := by
  simp [appendBlocks]

theorem append_blocks_inr {X : Type} (h : k + m = n) (f : Fin k → X) (g : Fin m → X) (a : Fin m) :
    appendBlocks h f g (finBlockEquiv h (Sum.inr a)) = g a := by
  simp [appendBlocks]

theorem append_blocks_update_right {X : Type} [DecidableEq (Fin m)] (h : k + m = n) (f : Fin k → X)
    (g : Fin m → X) (j : Fin m) (x : X) :
    appendBlocks h f (update g j x) = update (appendBlocks h f g) (finBlockEquiv h (Sum.inr j)) x := by
  funext i
  obtain ⟨t, rfl⟩ := (finBlockEquiv h).surjective i
  rcases t with a | a
  · rw [append_blocks_inl, update_of_ne (by simp), append_blocks_inl]
  · rw [append_blocks_inr]
    by_cases ha : a = j
    · subst ha
      simp
    · rw [update_of_ne ha, update_of_ne (by simpa using ha), append_blocks_inr]

theorem append_blocks_injective {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (hf : Injective f) (hg : Injective g) (hfg : ∀ a b, f a ≠ g b) : Injective (appendBlocks h f g) := by
  intro i j hij
  obtain ⟨x, rfl⟩ := (finBlockEquiv h).surjective i
  obtain ⟨y, rfl⟩ := (finBlockEquiv h).surjective j
  congr 1
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [append_blocks_inl, append_blocks_inr] at hij
  · rw [hf hij]
  · exact absurd hij (hfg a b)
  · exact absurd hij.symm (hfg b a)
  · rw [hg hij]

theorem append_blocks_not_injective_of_eq {X : Type} (h : k + m = n) {f : Fin k → X} {g : Fin m → X}
    (a : Fin k) (b : Fin m) (hab : f a = g b) : ¬ Injective (appendBlocks h f g) := fun hinj =>
  Sum.inl_ne_inr ((finBlockEquiv h).injective (hinj (by rw [append_blocks_inl, append_blocks_inr, hab])))

theorem det_reindex_zero_of_not_injective (u : Fin n → Fin n → K) {γ : Fin n → Fin n} (hγ : ¬ Injective γ) :
    (Matrix.of (u ∘ γ)).det = 0 := by
  obtain ⟨i, j, hij, hNonzero⟩ : ∃ i j, γ i = γ j ∧ i ≠ j := by
    by_contra hc
    push Not at hc
    exact hγ hc
  exact det_zero_of_row_eq hNonzero (by funext l; simp [hij])

theorem det_reindex_ne_zero_of_independent {u : Fin n → Fin n → K} (hu : LinearIndependent K u) {γ : Fin n → Fin n}
    (hγ : Injective γ) : (Matrix.of (u ∘ γ)).det ≠ 0 := by
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective γ (Finite.injective_iff_bijective.mp hγ)
  have hM : Matrix.of (u ∘ γ) = (Matrix.of u).submatrix σ id := rfl
  have hunit : IsUnit (Matrix.of u) := Matrix.linearIndependent_rows_iff_isUnit.mp hu
  rw [hM, det_permute]
  refine mul_ne_zero ?_ ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def stackedDet (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) : K :=
  (Matrix.of (appendBlocks h w v)).det

theorem stacked_det_update_right [DecidableEq (Fin m)] (h : k + m = n) (w : Fin k → Fin n → K)
    (v : Fin m → Fin n → K) (j : Fin m) (x : Fin n → K) :
    stackedDet h w (update v j x) =
      (updateRow (Matrix.of (appendBlocks h w v)) (finBlockEquiv h (Sum.inr j)) x).det := by
  rw [stackedDet, append_blocks_update_right]
  rfl

def stackedDetAlternating (h : k + m = n) (w : Fin k → Fin n → K) : (Fin n → K) [⋀^Fin m]→ₗ[K] K where
  toFun v := stackedDet h w v
  map_update_add' v j x y := by
    rw [stacked_det_update_right, stacked_det_update_right, stacked_det_update_right, det_updateRow_add]
  map_update_smul' v j c x := by
    rw [stacked_det_update_right, stacked_det_update_right, det_updateRow_smul, smul_eq_mul]
  map_eq_zero_of_eq' v i j hWitness hij := by
    refine det_zero_of_row_eq (i := finBlockEquiv h (Sum.inr i)) (j := finBlockEquiv h (Sum.inr j))
      (by simpa using hij) ?_
    show appendBlocks h w v _ = appendBlocks h w v _
    rw [append_blocks_inr, append_blocks_inr, hWitness]

theorem stacked_det_eq_det_reindex (h : k + m = n) (u : Fin n → Fin n → K) (α : Fin k → Fin n)
    (β : Fin m → Fin n) :
    stackedDet h (fun a => u (α a)) (fun b => u (β b)) = (Matrix.of (u ∘ appendBlocks h α β)).det := by
  unfold stackedDet
  congr 1
  ext i j
  obtain ⟨t, rfl⟩ := (finBlockEquiv h).surjective i
  rcases t with a | a <;> simp [Matrix.of_apply, append_blocks_inl, append_blocks_inr]

theorem stacked_det_zero_of_overlap (h : k + m = n) (u : Fin n → Fin n → K) {α : Fin k → Fin n}
    {β : Fin m → Fin n} (a : Fin k) (b : Fin m) (hab : α a = β b) :
    stackedDet h (fun a => u (α a)) (fun b => u (β b)) = 0 := by
  rw [stacked_det_eq_det_reindex]
  exact det_reindex_zero_of_not_injective u (append_blocks_not_injective_of_eq h a b hab)

theorem stacked_det_ne_zero_of_disjoint (h : k + m = n) {u : Fin n → Fin n → K} (hu : LinearIndependent K u)
    {α : Fin k → Fin n} {β : Fin m → Fin n} (hα : Injective α) (hβ : Injective β)
    (hαβ : ∀ a b, α a ≠ β b) : stackedDet h (fun a => u (α a)) (fun b => u (β b)) ≠ 0 := by
  rw [stacked_det_eq_det_reindex]
  exact det_reindex_ne_zero_of_independent hu (append_blocks_injective h hα hβ hαβ)

theorem subset_enumeration_injective {s : ℕ} (I : Fin (n.choose s)) : Injective (minorIndices n s I) := by
  unfold minorIndices
  exact (Finset.orderEmbOfFin _ _).injective

theorem range_minor_indices {s : ℕ} (I : Fin (n.choose s)) :
    Set.range (minorIndices n s I) = ↑((fixedCardSubsetEquivFin n s).symm I).1 := by
  unfold minorIndices
  exact Finset.range_orderEmbOfFin _ _

theorem subset_index_eq_of_range_subset {s : ℕ} {I J : Fin (n.choose s)}
    (hIJ : ∀ c, minorIndices n s I c ∈ Set.range (minorIndices n s J)) : I = J := by
  have hsub : ((fixedCardSubsetEquivFin n s).symm I).1 ⊆ ((fixedCardSubsetEquivFin n s).symm J).1 := by
    intro x hx
    have hx' : x ∈ Set.range (minorIndices n s I) := by
      rw [range_minor_indices]
      exact Finset.mem_coe.mpr hx
    obtain ⟨c, rfl⟩ := hx'
    have hc := hIJ c
    rw [range_minor_indices] at hc
    exact Finset.mem_coe.mp hc
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [((fixedCardSubsetEquivFin n s).symm I).2, ((fixedCardSubsetEquivFin n s).symm J).2])
  exact (fixedCardSubsetEquivFin n s).symm.injective (Subtype.ext heq)

theorem exists_subset_perm_of_injective2 {b : Fin m → Fin n} (hb : Injective b) :
    ∃ (I : Fin (n.choose m)) (σ : Equiv.Perm (Fin m)), ∀ c, b c = minorIndices n m I (σ c) := by
  classical
  let S : FixedCardSubset n m := ⟨Finset.univ.image b, by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]⟩
  have hr : Set.range (minorIndices n m (fixedCardSubsetEquivFin n m S)) = Set.range b := by
    rw [range_minor_indices, Equiv.symm_apply_apply]
    simp [S]
  have hmem : ∀ c, ∃ d, minorIndices n m (fixedCardSubsetEquivFin n m S) d = b c := fun c => by
    have hc : b c ∈ Set.range (minorIndices n m (fixedCardSubsetEquivFin n m S)) := hr ▸ Set.mem_range_self c
    exact hc
  choose σ₀ hSection5 using hmem
  have hinj : Injective σ₀ := fun c c' hcc => hb (by rw [← hSection5 c, ← hSection5 c', hcc])
  exact ⟨fixedCardSubsetEquivFin n m S, Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj),
    fun c => (hSection5 c).symm⟩

theorem wedge_basis_vectors_eq_single (I : Fin (n.choose m)) :
    wedge2 (fun c => (Pi.single (minorIndices n m I c) 1 : Fin n → K)) = Pi.single I 1 := by
  classical
  funext J
  by_cases hIndexJ : J = I
  · subst hIndexJ
    have h1 : (Matrix.of fun a b => (Pi.single (minorIndices n m J b) (1 : K) : Fin n → K)
        (minorIndices n m J a)) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simp
      · simp [Pi.single_apply, (subset_enumeration_injective J).eq_iff, hab, Ne.symm hab]
    simp only [wedge2, h1, det_one, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hIndexJ]
    obtain ⟨c, hc⟩ : ∃ c, minorIndices n m I c ∉ Set.range (minorIndices n m J) := by
      by_contra hcon
      push Not at hcon
      exact hIndexJ (subset_index_eq_of_range_subset hcon).symm
    exact det_eq_zero_of_column_eq_zero c fun a =>
      Pi.single_eq_of_ne (fun hac => hc ⟨a, hac⟩) _

def complementaryWedge (h : k + m = n) (w : Fin k → Fin n → K) : Fin (n.choose m) → K :=
  fun J => stackedDet h w fun a => Pi.single (minorIndices n m J a) 1

def wedgeCoordAlternating (I : Fin (n.choose m)) : (Fin n → K) [⋀^Fin m]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin m → K) [⋀^Fin m]→ₗ[K] K).compLinearMap
    (LinearMap.funLeft K K (minorIndices n m I))

theorem wedge_coord_alternating_apply (I : Fin (n.choose m)) (v : Fin m → Fin n → K) :
    wedgeCoordAlternating I v = wedge2 v I := by
  rw [wedge2, ← det_transpose]
  rfl

theorem alternating_map_sum_apply {ι : Type} (s : Finset ι) (f : ι → (Fin n → K) [⋀^Fin m]→ₗ[K] K)
    (v : Fin m → Fin n → K) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]

theorem complementary_wedge_dot_eq_det (h : k + m = n) (w : Fin k → Fin n → K) (v : Fin m → Fin n → K) :
    complementaryWedge h w ⬝ᵥ wedge2 v = stackedDet h w v := by
  classical
  have key : (∑ I, complementaryWedge h w I • wedgeCoordAlternating I) = stackedDetAlternating h w := by
    refine (Pi.basisFun K (Fin n)).ext_alternating fun b hb => ?_
    simp only [Pi.basisFun_apply]
    obtain ⟨I, σ, hσ⟩ := exists_subset_perm_of_injective2 hb
    have hWitness : (fun c => (Pi.single (b c) (1 : K) : Fin n → K)) =
        (fun c => (Pi.single (minorIndices n m I c) (1 : K) : Fin n → K)) ∘ σ := by
      funext c
      simp [hσ]
    rw [hWitness, AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    rw [alternating_map_sum_apply]
    simp only [AlternatingMap.smul_apply, wedge_coord_alternating_apply, wedge_basis_vectors_eq_single, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  have hWitness := congrArg (fun f : (Fin n → K) [⋀^Fin m]→ₗ[K] K => f v) key
  simp only [alternating_map_sum_apply, AlternatingMap.smul_apply, wedge_coord_alternating_apply, smul_eq_mul] at hWitness
  exact hWitness

def subsetComplementEquiv (h : k + m = n) : FixedCardSubset n m ≃ FixedCardSubset n k where
  toFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  invFun S := ⟨S.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, S.2]; omega⟩
  left_inv S := Subtype.ext (compl_compl _)
  right_inv S := Subtype.ext (compl_compl _)

def complementIndexEquiv (h : k + m = n) : Fin (n.choose m) ≃ Fin (n.choose k) :=
  (fixedCardSubsetEquivFin n m).symm.trans ((subsetComplementEquiv h).trans (fixedCardSubsetEquivFin n k))

theorem range_complement_index (h : k + m = n) (J : Fin (n.choose m)) :
    Set.range (minorIndices n k (complementIndexEquiv h J)) = (Set.range (minorIndices n m J))ᶜ := by
  rw [range_minor_indices, range_minor_indices]
  simp [complementIndexEquiv, subsetComplementEquiv]

theorem complementary_wedge_eq_signed_minor (h : k + m = n) (w : Fin k → Fin n → K) (J : Fin (n.choose m)) :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ complementaryWedge h w J = ε * wedge2 w (complementIndexEquiv h J) := by
  classical
  have hdisj : ∀ a b, minorIndices n k (complementIndexEquiv h J) a ≠ minorIndices n m J b := by
    intro a b hab
    have h1 : minorIndices n k (complementIndexEquiv h J) a ∈ (Set.range (minorIndices n m J))ᶜ := by
      rw [← range_complement_index h]
      exact ⟨a, rfl⟩
    exact h1 ⟨b, hab.symm⟩
  have hinj : Injective (appendBlocks h (minorIndices n k (complementIndexEquiv h J)) (minorIndices n m J)) :=
    append_blocks_injective h (subset_enumeration_injective _) (subset_enumeration_injective _) hdisj
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  let M : Matrix (Fin n) (Fin n) K :=
    Matrix.of (appendBlocks h w fun a => Pi.single (minorIndices n m J a) 1)
  have hSubmatrixEq : (M.submatrix id τ).submatrix (finBlockEquiv h) (finBlockEquiv h) =
      Matrix.fromBlocks (Matrix.of fun a b => w a (minorIndices n k (complementIndexEquiv h J) b))
        (Matrix.of fun a b => w a (minorIndices n m J b)) 0 1 := by
    ext (a | a) (b | b)
    · simp [M, τ, append_blocks_inl]
    · simp [M, τ, append_blocks_inl, append_blocks_inr]
    · simp [M, τ, append_blocks_inl, append_blocks_inr, Pi.single_apply, hdisj b a]
    · by_cases hab : a = b
      · subst hab
        simp [M, τ, append_blocks_inr]
      · simp [M, τ, append_blocks_inr, Pi.single_apply, (subset_enumeration_injective J).eq_iff, hab,
          Ne.symm hab, Matrix.one_apply]
  have hSignMulDet : ((Equiv.Perm.sign τ : ℤ) : K) * M.det = wedge2 w (complementIndexEquiv h J) := by
    rw [← det_permute', ← det_submatrix_equiv_self (finBlockEquiv h), hSubmatrixEq, det_fromBlocks_zero₂₁,
      det_one, mul_one, wedge2, ← det_transpose]
    rfl
  have hsq : ((Equiv.Perm.sign τ : ℤ) : K) * ((Equiv.Perm.sign τ : ℤ) : K) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine ⟨((Equiv.Perm.sign τ : ℤ) : K), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
  · rw [← hSignMulDet, ← mul_assoc, hsq, one_mul]
    rfl

section Height
variable [NumberField K]

theorem affine_height_signed_reindex {a b : ℕ} (c : Fin a ≃ Fin b) (ε : Fin a → K)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Fin b → K) :
    absoluteLogProjectiveHeight (fun i => ε i * x (c i)) = absoluteLogProjectiveHeight x := by
  have habs : ∀ (f : AbsoluteValue K ℝ) i, f (ε i * x (c i)) = f (x (c i)) := by
    intro f i
    rcases hε i with he | he <;> simp [he, AbsoluteValue.map_neg]
  have h1 : ∀ w : InfinitePlace K, infiniteNorm2 w (fun i => ε i * x (c i)) = infiniteNorm2 w x := by
    intro w
    unfold infiniteNorm2
    simp only [InfinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => w.1 (x j))
  have h2 : ∀ v : FinitePlace K, finiteNorm2 v (fun i => ε i * x (c i)) = finiteNorm2 v x := by
    intro v
    unfold finiteNorm2
    simp only [FinitePlace.coe_apply, habs]
    exact c.iSup_comp (g := fun j => v.val (x j))
  simp only [absoluteLogProjectiveHeight, relativeMultiplicativeHeight, h1, h2]

end Height

theorem card_fin_filter_ge (n k : ℕ) :
    (Finset.univ.filter fun i : Fin n => k ≤ i.val).card = n - k := by
  have hFilterMapEq : (Finset.univ.filter fun i : Fin n => k ≤ i.val).map Fin.valEmbedding =
      Finset.Ico k n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, hFilterMapEq, Nat.card_Ico]

theorem linear_independent_basis_wedges (h : k + m = n) {u : Fin n → Fin n → K}
    (hu : LinearIndependent K u) :
    LinearIndependent K (fun J : FixedCardSubset n m => wedge2 fun a => u (J.1.orderEmbOfFin J.2 a)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg S
  have hφ := congrArg (fun z => complementaryWedge h (fun a => u ((subsetComplementEquiv h S).1.orderEmbOfFin
    (subsetComplementEquiv h S).2 a)) ⬝ᵥ z) hg
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, complementary_wedge_dot_eq_det,
    smul_eq_mul] at hφ
  have hMemComplIff : ∀ x, x ∈ (subsetComplementEquiv h S).1 ↔ x ∉ S.1 := fun x => Finset.mem_compl
  rw [Finset.sum_eq_single S] at hφ
  · refine (mul_eq_zero.mp hφ).resolve_right (stacked_det_ne_zero_of_disjoint h hu
      (Finset.orderEmbOfFin _ _).injective (Finset.orderEmbOfFin _ _).injective fun a b hab => ?_)
    have ha := (hMemComplIff _).mp
      (Finset.orderEmbOfFin_mem (subsetComplementEquiv h S).1 (subsetComplementEquiv h S).2 a)
    exact ha (by rw [hab]; exact Finset.orderEmbOfFin_mem S.1 S.2 b)
  · intro T _ hTS
    obtain ⟨t, htT, htS⟩ : ∃ t ∈ T.1, t ∉ S.1 := by
      by_contra hcon
      push Not at hcon
      exact hTS (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [S.2, T.2])))
    have hTMemComplRange : t ∈ Set.range ((subsetComplementEquiv h S).1.orderEmbOfFin (subsetComplementEquiv h S).2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ((hMemComplIff t).mpr htS)
    have hTMemRange : t ∈ Set.range (T.1.orderEmbOfFin T.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr htT
    obtain ⟨a, ha⟩ := hTMemComplRange
    obtain ⟨b, hb⟩ := hTMemRange
    rw [stacked_det_zero_of_overlap h u a b (ha.trans hb.symm), mul_zero]
  · intro hS
    exact absurd (Finset.mem_univ S) hS

end ComplementaryWedges

open ComplementaryWedges in
theorem exists_complementary_wedge_system : WedgeOrthogonalComplementBasis := by
  intro K _ _ n k hk u hu
  classical
  have h : k + (n - k) = n := by omega
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : FixedCardSubset n (n - k),
      J₀.1 = Finset.univ.filter fun i : Fin n => k ≤ i.val :=
    ⟨⟨_, card_fin_filter_ge n k⟩, rfl⟩
  let P : Finset (FixedCardSubset n (n - k)) := Finset.univ.filter fun J => ∃ i ∈ J.1, i.val < k
  have hP : P = Finset.univ.erase J₀ := by
    ext J
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨i, hi, hik⟩ hIndexJ
      rw [hIndexJ, hJ₀, Finset.mem_filter] at hi
      omega
    · intro hNonzero
      by_contra hcon
      push Not at hcon
      refine hNonzero (Subtype.ext (Finset.eq_of_subset_of_card_le (fun i hi => ?_)
        (by rw [J.2, J₀.2])))
      rw [hJ₀, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hcon i hi⟩
  have hcard : P.card = n.choose (n - k) - 1 := by
    rw [hP, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset_len, Fintype.card_fin]
  let e : Fin (n.choose (n - k) - 1) ≃ P := (Finset.equivFinOfCardEq hcard).symm
  have hExistsIndexLtK : ∀ c, ∃ i ∈ (e c).1.1, i.val < k := fun c => (Finset.mem_filter.mp (e c).2).2
  refine ⟨complementaryWedge h (initialFamily u k hk.le),
    fun c => wedge2 fun a => u ((e c).1.1.orderEmbOfFin (e c).1.2 a), ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro h0
    have hNonzero := stacked_det_ne_zero_of_disjoint h hu (α := Fin.castLE hk.le)
      (β := J₀.1.orderEmbOfFin J₀.2) (Fin.castLE_injective _) (Finset.orderEmbOfFin _ _).injective
      fun a b hab => by
        have hmem : ∀ x ∈ J₀.1, k ≤ x.val := fun x hx => by
          rw [hJ₀, Finset.mem_filter] at hx
          exact hx.2
        have hb := hmem _ (Finset.orderEmbOfFin_mem J₀.1 J₀.2 b)
        rw [← hab] at hb
        simp only [Fin.coe_castLE] at hb
        omega
    apply hNonzero
    have hd := complementary_wedge_dot_eq_det h (initialFamily u k hk.le)
      (fun a => u (J₀.1.orderEmbOfFin J₀.2 a))
    rw [h0, zero_dotProduct] at hd
    exact hd.symm
  ·
    choose ε hε hξ using complementary_wedge_eq_signed_minor h (initialFamily u k hk.le)
    rw [show complementaryWedge h (initialFamily u k hk.le) =
      fun J => ε J * wedge2 (initialFamily u k hk.le) (complementIndexEquiv h J) from funext hξ]
    exact affine_height_signed_reindex (complementIndexEquiv h) ε hε _
  ·
    exact (linear_independent_basis_wedges h hu).comp (fun c => (e c).1)
      fun c c' hcc => e.injective (Subtype.ext hcc)
  ·
    intro c
    refine (complementary_wedge_dot_eq_det h _ _).trans ?_
    obtain ⟨i, hIMem, hik⟩ := hExistsIndexLtK c
    have hi : i ∈ Set.range ((e c).1.1.orderEmbOfFin (e c).1.2) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr hIMem
    obtain ⟨b, hb⟩ := hi
    exact stacked_det_zero_of_overlap h u (α := Fin.castLE hk.le) ⟨i.val, hik⟩ b
      (by rw [hb]; exact Fin.ext rfl)
  · intro c
    exact ⟨(e c).1.1, (e c).1.2, hExistsIndexLtK c, rfl⟩

end ArithBounds.SubspaceTheorem2
