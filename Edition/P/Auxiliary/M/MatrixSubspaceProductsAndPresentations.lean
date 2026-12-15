/- Reading edition
Characterizes matrix-generated subspaces by membership, expresses product constraints
through Kronecker products, and gives sum or preimage presentations for basically
generated subspaces.
-/

module

public import P.Auxiliary.T.TaggedMatrixRanksAndRealizations
public import P.Auxiliary.B.BasicGeneratedSubmoduleSystems
public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ProductRank
open SubmoduleModel.Sub

section Comparison3
variable {M : SubmoduleModel.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem column_le_span (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : mapVector (fun m => q m i) (U i) ≤ sigmaMatrices q U :=
  Finset.le_sup (f := fun i => mapVector (fun m => q m i) (U i)) (mem_univ i)

theorem column_sum_le {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, mapVector (fun m => q m i) (U i) ≤ B) : sigmaMatrices q U ≤ B := Finset.sup_le fun i _ => h i

theorem mem_vectorImage {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (mapVector v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun m => Fintype.sum_unique fun i => v m • y i⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, funext fun m => Fintype.sum_unique fun _ : Unit => v m • y⟩

theorem mem_column_sum_iff {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (sigmaMatrices q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = act2 M.W q y := by
  classical
  constructor
  · have h : sigmaMatrices q U ≤ (univ.inf fun i => (U i).comap2 (coordinateMatrix ℚ fun _ : Unit => i)).map q := by
      refine column_sum_le fun i x hx => ?_
      obtain ⟨y, hy, rfl⟩ := mem_vectorImage.1 hx
      refine ⟨Pi.single i y, mem_finset_inf.2 fun j _ => ?_, ?_⟩
      · rw [mem_comap2, coordinateMatrix_action]
        by_cases hj : j = i
        · subst hj; simpa using hy
        · rw [Pi.single_eq_of_ne hj]; exact (U j).1.zero_mem
      · funext m
        simp [arithmeticAction_apply, Pi.single_apply]
    intro hx
    obtain ⟨y, hy, rfl⟩ := h hx
    refine ⟨y, fun i => ?_, rfl⟩
    have := mem_finset_inf.1 hy i (mem_univ i)
    rwa [mem_comap2, coordinateMatrix_action] at this
  · rintro ⟨y, hy, rfl⟩
    have : act2 M.W q y = ∑ i, fun m => q m i • y i := by funext m; simp [arithmeticAction_apply]
    rw [this]
    exact (sigmaMatrices q U).1.sum_mem fun i _ => column_le_span q U i (mem_vectorImage.2 ⟨_, hy i, rfl⟩)

theorem mem_replicate_iff {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (importedIteratedJumpAckermannBound p K).1 ↔ ∀ k, (fun _ => act2 M.W p x k) ∈ (K k).1 := by
  simp only [importedIteratedJumpAckermannBound, mem_finset_inf, mem_univ, forall_true_left]
  rfl

theorem cutOut_one [DecidableEq μ] (K : M.Sub Unit) : importedIteratedJumpAckermannBound (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  ext2 fun x => by simp only [mem_replicate_iff, arithmeticAction_one_apply, mem_step_iff_fixed]

theorem span_one [DecidableEq μ] (U : μ → M.Sub Unit) : sigmaMatrices (1 : Matrix μ μ ℚ) U = importedIteratedJumpAckermannBound 1 U :=
  ext2 fun x => by
    simp only [mem_replicate_iff, mem_column_sum_iff, arithmeticAction_one_apply]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem pow_top : pow μ (⊤ : M.Sub Unit) = ⊤ := ext2 fun x => by simp only [mem_step_iff_fixed, mem_top2, implies_true]

theorem pow_mono {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  fun _ hx => mem_step_iff_fixed.2 fun i => h (mem_step_iff_fixed.1 hx i)

theorem mapVector_le_pow (v : μ → ℚ) (U : M.Sub Unit) : mapVector v U ≤ pow μ U := by
  have h := map_pow_le (fun i (_ : Unit) => v i) U
  rwa [pow_unit] at h

theorem mapVector_sup (v : μ → ℚ) (U V : M.Sub Unit) : mapVector v (U ⊔ V) = mapVector v U ⊔ mapVector v V := SubmoduleModel.Sub.map_sup2 _ U V

theorem sigmaMatrices_le_pow (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    sigmaMatrices q U ≤ pow μ A := column_sum_le fun i => (mapVector_le_pow _ _).trans (pow_mono (h i))

theorem span_fromCols (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    sigmaMatrices (Matrix.fromCols q q') (Sum.elim U U') = sigmaMatrices q U ⊔ sigmaMatrices q' U' := by
  refine le_antisymm (column_sum_le ?_) (sup_le (column_sum_le fun i => ?_) (column_sum_le fun i => ?_))
  · rintro (i | i)
    exacts [(column_le_span q U i).trans le_sup_left, (column_le_span q' U' i).trans le_sup_right]
  · exact column_le_span (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact column_le_span (Matrix.fromCols q q') (Sum.elim U U') (.inr i)

theorem cutOut_fromRows (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    importedIteratedJumpAckermannBound (Matrix.fromRows p p') (Sum.elim K K') = importedIteratedJumpAckermannBound p K ⊓ importedIteratedJumpAckermannBound p' K' :=
  ext2 fun x => by simp only [mem_replicate_iff, mem_inf2, arithmeticAction_fromRows, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem cutOut_of_isEmpty [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : importedIteratedJumpAckermannBound p K = ⊤ :=
  ext2 fun x => by simp only [mem_replicate_iff, mem_top2, IsEmpty.forall_iff]

theorem column_sum_le_sup_pow_of_expansion (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit} {U' : ι' → M.Sub Unit}
    {K : M.Sub Unit} (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧ ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    sigmaMatrices q U ≤ sigmaMatrices q' U' ⊔ pow μ K := by
  classical
  refine column_sum_le fun i x hx => ?_
  obtain ⟨c, hc, hU⟩ := h i
  obtain ⟨y, hy, rfl⟩ := mem_vectorImage.1 hx
  have : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m; simp [hc, Finset.sum_smul, smul_smul, mul_comm]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : c j = 0
  · rw [hj, zero_smul]; exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  have h₁ : mapVector (fun m => q' m j) (U i) ≤ sigmaMatrices q' U' ⊔ pow μ K :=
    (map_mono2 _ (hU j hj)).trans ((SubmoduleModel.Sub.map_sup2 _ _ _).le.trans (sup_le_sup (column_le_span q' U' j) (mapVector_le_pow _ K)))
  exact h₁ (mem_vectorImage.2 ⟨y, hy, rfl⟩)

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.comap2 (coordinateMatrix ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.comap2 (coordinateMatrix ℚ fun k => (i, k))

theorem mem_left_iff {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp only [left, mem_finset_inf, mem_univ, forall_true_left, mem_comap2, coordinateMatrix_action]
theorem mem_right_iff {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp only [right, mem_finset_inf, mem_univ, forall_true_left, mem_comap2, coordinateMatrix_action]

theorem product_eq_left_inf_right (S : M.Sub ι) (T : M.Sub κ) : S.vectorTimesRow T = left κ S ⊓ right ι T := by
  refine ext2 fun x => ?_
  rw [mem_inf2, mem_left_iff, mem_right_iff]
  refine and_congr mem_pi2 (mem_comap2.trans (mem_pi2.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (arithmeticAction_of_selection_entries Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)

omit [Fintype μ] in
theorem arithmetic_action_kronecker_one [DecidableEq κ] (t : Matrix μ ι ℚ) (x : ι × κ → M.W) (p : μ × κ) :
    act2 M.W (t ⊗ₖ (1 : Matrix κ κ ℚ)) x p = act2 M.W t (fun i => x (i, p.2)) p.1 := by
  simp [arithmeticAction_apply, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype μ] in
theorem arithmetic_action_one_kronecker [DecidableEq ι] (t : Matrix μ κ ℚ) (x : ι × κ → M.W) (p : ι × μ) :
    act2 M.W ((1 : Matrix ι ι ℚ) ⊗ₖ t) x p = act2 M.W t (fun k => x (p.1, k)) p.2 := by
  simp [arithmeticAction_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem left_row_preimage [DecidableEq μ'] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    left μ' (importedIteratedJumpAckermannBound p K) = importedIteratedJumpAckermannBound (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun k => K k.1 :=
  ext2 fun x => by simp only [mem_left_iff, mem_replicate_iff, arithmetic_action_kronecker_one, Prod.forall]; exact forall_comm

theorem right_row_preimage [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (importedIteratedJumpAckermannBound p K) = importedIteratedJumpAckermannBound ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  ext2 fun x => by simp only [mem_right_iff, mem_replicate_iff, arithmetic_action_one_kronecker, Prod.forall]

theorem left_column_sum [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (sigmaMatrices q U) = sigmaMatrices (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine ext2 fun x => ?_
  simp only [mem_left_iff, mem_column_sum_iff]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.2 i.1, fun i => hy i.2 i.1, funext fun p => by rw [arithmetic_action_kronecker_one, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun i => arithmetic_action_kronecker_one q y (i, k)⟩

theorem right_column_sum [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (sigmaMatrices q U) = sigmaMatrices ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine ext2 fun x => ?_
  simp only [mem_right_iff, mem_column_sum_iff]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.1 i.2, fun i => hy i.1 i.2, funext fun p => by rw [arithmetic_action_one_kronecker, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (k, i), fun i => hy (k, i), funext fun i => arithmetic_action_one_kronecker q y (k, i)⟩
end Comparison3

theorem basic_generated_sum_or_preimage {M : FiniteRankModel.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : BasicGenerated B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit), (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧
      ((∃ q, S = sigmaMatrices q U) ∨ ∃ p, S = importedIteratedJumpAckermannBound p U) := by
  induction h with
  | @sum κ _ _ v U hU =>
    exact ⟨κ, inferInstance, U, fun k => (hU k).imp_right .inl, .inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | @ker κ _ _ _ v U hU =>
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, ?_, .inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      exacts [(hU i).imp_right .inl, .inr (.inr rfl)]
    · rw [cutOut_fromRows, ← span_one]
      congr 1
      · rw [← Finset.sup_univ_eq_iSup, sigmaMatrices]
        congr 1
        funext i
        congr 1
        funext m
        simp [Matrix.one_apply, Pi.single_apply]
      · exact ext2 fun x => by simp only [mem_replicate_iff, mem_comap2, mem_bot2, funext_iff, Pi.zero_apply, forall_const]

end AuxiliaryTheory.PlanarValuation.ProductRank
