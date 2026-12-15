/- Reading edition
Uses column induction on integer matrices augmented by the identity to transfer estimates
while tracking row support counts and logarithmic losses.
-/

module

public import P.Auxiliary.M.MatrixActionsOnSubmoduleSystems

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace SubmoduleMatrixLemmas
open ArithmeticModel
variable {A : ArithmeticModel} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem nonempty_option_fin_equiv_of_card {n : ℕ} (h : Fintype.card ι = n + 1) : Nonempty (Option (Fin n) ≃ ι) :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_fin, h])⟩

theorem self2 (α : ℝ) (n : ℕ) : ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ S : A.M.Sub ι,
    ∃ X, A.Elimination2 ι S (fun _ => α) 0 X (α * FiniteRankModel.size2 S) := by
  induction n with
  | zero =>
    intro ι _ hι S
    have := Fintype.card_eq_zero_iff.1 hι
    refine ⟨0, ?_⟩
    rw [eq_bot_of_isEmpty S, FiniteRankModel.dim_bot, mul_zero]
    exact Elimination2.nil ι _ _ _
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := nonempty_option_fin_equiv_of_card hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (commutant_bound_of_pow_sub (eliminationMatrix e 0) S)
    have hStepDistLe := Elimination2.step e 0 S (fun _ => α) 0 X _ (fun j hj => absurd rfl hj) hX
    refine ⟨A.globalMapDefect (eliminationMatrix e 0) S + X, ?_⟩
    convert hStepDistLe using 1
    simp
    ring

def rowSupportCount (g : Matrix κ ι ℤ) (k : κ) : ℕ := ∑ i, if g k i = 0 then 0 else 1

open Classical in
def augmentIdentity {ι κ : Type} (g : Matrix κ ι ℤ) : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g (1 : Matrix κ κ ℤ)

def optionSumEquiv {ι ι' : Type} (e : Option ι' ≃ ι) (κ : Type) : Option (ι' ⊕ κ) ≃ ι ⊕ κ where
  toFun o := o.elim (.inl (e none)) (Sum.map (fun i => e (some i)) id)
  invFun := Sum.elim (fun i => (e.symm i).map .inl) fun k => some (.inr k)
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · obtain ⟨o, rfl⟩ := e.surjective i
      cases o <;> simp
    · simp

omit [Fintype ι] in
theorem augmentIdentity_factor_column (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) :
    augmentIdentity (g.submatrix id fun i => e (some i)) *
      eliminationMatrix (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none)) = augmentIdentity g := by
  classical
  ext k j
  rcases j with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [Matrix.mul_apply, augmentIdentity, eliminationMatrix, optionSumEquiv, Matrix.one_apply]
  · simp [Matrix.mul_apply, augmentIdentity, eliminationMatrix, optionSumEquiv, Matrix.one_apply]

omit [Fintype κ] in
theorem rowSupportCount_split_column (e : Option ι' ≃ ι) (g : Matrix κ ι ℤ) (k : κ) :
    rowSupportCount g k = (if g k (e none) = 0 then 0 else 1) + rowSupportCount (g.submatrix id fun i => e (some i)) k := by
  rw [rowSupportCount, ← e.sum_comp, Fintype.sum_option]
  rfl

theorem augmentIdentity_estimate_induction {b : κ → ℝ} {X : ℝ≥0∞} {y : ℝ} (n : ℕ) :
    ∀ (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ (g : Matrix κ ι ℤ) (S : A.M.Sub (ι ⊕ κ)) (a : ι → ℝ)
      (c : κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) →
      FiniteRankModel.size2 (commutant_bound_of_pow_sub (augmentIdentity g) S) = FiniteRankModel.size2 S →
      A.Elimination2 κ (commutant_bound_of_pow_sub (augmentIdentity g) S) b (fun k => c k + rowSupportCount g k) X y →
      ∃ X', X + A.globalMapDefect (augmentIdentity g) S ≤ X' ∧ A.Elimination2 (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have := Fintype.card_eq_zero_iff.1 hι
    have ht : augmentIdentity g = equivMatrix ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · by_cases hk : k = k' <;> simp [augmentIdentity, equivMatrix, hk, eq_comm]
    obtain ⟨h0, hInductionResult⟩ := defect_zero_of_reindex (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert hInductionResult using 1 <;> funext j <;> rcases j with i | k
    exacts [isEmptyElim i, rfl, isEmptyElim i, by simp [rowSupportCount]]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := nonempty_option_fin_equiv_of_card hι
    set p := eliminationMatrix (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none)) with hp
    set g' := g.submatrix id fun i => e (some i) with hg'
    have hmul : augmentIdentity g' * p = augmentIdentity g := augmentIdentity_factor_column e g
    have hCommutantComp : commutant_bound_of_pow_sub (augmentIdentity g') (commutant_bound_of_pow_sub p S) = commutant_bound_of_pow_sub (augmentIdentity g) S := by rw [intMap_intMap, hmul]
    have hCommutantDim : FiniteRankModel.size2 (commutant_bound_of_pow_sub p S) = FiniteRankModel.size2 S := by
      refine le_antisymm (dim_map_le _ S) ?_
      rw [← hlg, ← hCommutantComp]
      exact dim_map_le _ _
    obtain ⟨X₁, hX, hInductionResult⟩ := ih (Fin n) (Fintype.card_fin n) g' (commutant_bound_of_pow_sub p S) (fun i => a (e (some i)))
      (fun k => c k + if g k (e none) = 0 then 0 else 1) (fun k i => hab k _) (by rw [hCommutantComp, hlg, hCommutantDim])
      (by
        rw [hCommutantComp]
        convert h using 2 with k
        rw [rowSupportCount_split_column e g k, add_assoc])
    have hStepDistLe := Elimination2.step (optionSumEquiv e κ) (Sum.elim 0 fun k => -g k (e none)) S (Sum.elim a b)
      (Sum.elim 0 c) X₁ y
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · simpa [optionSumEquiv] using hab k (e none) (by simpa using hj))
      (by convert hInductionResult using 1 <;> funext j <;> cases j <;> simp [optionSumEquiv])
    refine ⟨A.globalMapDefect p S + X₁, ?_, ?_⟩
    · calc X + A.globalMapDefect (augmentIdentity g) S
          ≤ X + (A.globalMapDefect (augmentIdentity g') (commutant_bound_of_pow_sub p S) + A.globalMapDefect p S) := by
            rw [← hmul]
            exact add_le_add_right (defect_mul_le _ _ S) _
        _ = A.globalMapDefect p S + (X + A.globalMapDefect (augmentIdentity g') (commutant_bound_of_pow_sub p S)) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [← hp, hCommutantDim] at hStepDistLe
      simpa [optionSumEquiv] using hStepDistLe

open Classical in
def insertZeroBlock (ι κ μ : Type) : Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (inclRight κ μ)

omit [Fintype κ] in
theorem arithmeticAction_insertZeroBlock (x : ι ⊕ μ → A.M.W) : act2 A.M.W (intMatrixCast ℚ (insertZeroBlock ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;> simp [arithmeticAction_apply, insertZeroBlock, inclRight, Matrix.one_apply]

theorem transpose_mul_insertZeroBlock [DecidableEq ι] [DecidableEq μ] : (insertZeroBlock ι κ μ).transpose * insertZeroBlock ι κ μ = 1 := by
  classical
  ext j j'
  rcases j with i | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, insertZeroBlock, inclRight, Matrix.one_apply, eq_comm]

theorem augmentIdentity_mul_insertZeroBlock [DecidableEq μ] (g : Matrix κ ι ℤ) :
    augmentIdentity (Matrix.fromRows g (0 : Matrix μ ι ℤ)) * insertZeroBlock ι κ μ = Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ) := by
  classical
  ext j j'
  rcases j with k | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, augmentIdentity, insertZeroBlock, inclRight, Matrix.one_apply, eq_comm]

theorem map_insertZeroBlock_directSum (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    commutant_bound_of_pow_sub (insertZeroBlock ι κ μ) (blockSum2 S S') = blockSum2 S (blockSum2 (⊥ : A.M.Sub κ) S') := by
  refine sub_ext fun z => ?_
  simp only [mem_map2, mem_prod2, mem_bot2, arithmeticAction_insertZeroBlock]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨hx, rfl, hx'⟩
  · rintro ⟨hz, h0, hz'⟩
    refine ⟨Sum.elim (fun i => z (.inl i)) fun m => z (.inr (.inr m)), ⟨hz, hz'⟩, funext fun j => ?_⟩
    rcases j with i | k | m
    exacts [rfl, (congrFun h0 k).symm, rfl]

theorem map_blockDiagonal_directSum [DecidableEq μ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub μ) :
    commutant_bound_of_pow_sub (Matrix.fromBlocks g 0 0 1) (blockSum2 S S') = blockSum2 (commutant_bound_of_pow_sub g S) S' := by
  have hact : ∀ x : ι ⊕ μ → A.M.W, act2 A.M.W (intMatrixCast ℚ (Matrix.fromBlocks g 0 0 (1 : Matrix μ μ ℤ))) x =
      Sum.elim (act2 A.M.W (intMatrixCast ℚ g) fun i => x (.inl i)) fun m => x (.inr m) := by
    intro x
    funext j
    cases j <;> simp [arithmeticAction_apply, Matrix.one_apply]
  refine sub_ext fun z => ?_
  simp only [mem_map2, mem_prod2, hact]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨_, hx, rfl⟩, hx'⟩
  · rintro ⟨⟨x, hx, e⟩, hz'⟩
    refine ⟨Sum.elim x fun m => z (.inr m), ⟨hx, hz'⟩, funext fun j => ?_⟩
    rcases j with k | m
    exacts [congrFun e k, rfl]

theorem perm_matrix_sumAssoc_directSum (S : A.M.Sub ι) (T : A.M.Sub κ) (S' : A.M.Sub μ) :
    perm_matrix (Equiv.sumAssoc ι κ μ).symm (blockSum2 S (blockSum2 T S')) = blockSum2 (blockSum2 S T) S' := by
  have hact : ∀ x : ι ⊕ (κ ⊕ μ) → A.M.W, act2 A.M.W (equivMatrix ℚ (Equiv.sumAssoc ι κ μ).symm) x =
      fun j => x (Equiv.sumAssoc ι κ μ j) := by
    classical
    intro x
    funext j
    simp only [arithmeticAction_apply, equivMatrix, Equiv.symm_apply_eq, ite_smul, one_smul, zero_smul]
    simp
  refine sub_ext fun z => ?_
  simp only [mem_map2, mem_prod2, hact]
  constructor
  · rintro ⟨x, ⟨h₁, h₂, h₃⟩, rfl⟩
    exact ⟨⟨h₁, h₂⟩, h₃⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨fun j => z ((Equiv.sumAssoc ι κ μ).symm j), ⟨h₁, h₂, h₃⟩, funext fun j => by simp⟩

theorem sum_log_rowSupportCount_fromRows_zero (g : Matrix κ ι ℤ) :
    ∑ j : κ ⊕ μ, Real.log (1 + rowSupportCount (Matrix.fromRows g (0 : Matrix μ ι ℤ)) j) = logRowSupport g := by
  simp [logRowSupport, rowSupportCount, Fintype.sum_sum_type, Finset.card_filter, ite_not]
  congr!

theorem binomialRowFactor {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.Elimination2 (κ ⊕ μ) (blockSum2 (commutant_bound_of_pow_sub g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.globalMapDefect g S ≤ X' ∧ y - logRowSupport g ≤ y' ∧
      A.Elimination2 ((ι ⊕ κ) ⊕ μ) (blockSum2 (blockSum2 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  set t : Matrix (κ ⊕ μ) (ι ⊕ (κ ⊕ μ)) ℤ := augmentIdentity (Matrix.fromRows g 0) with ht
  have hnew : commutant_bound_of_pow_sub t (blockSum2 S (blockSum2 ⊥ S')) = blockSum2 (commutant_bound_of_pow_sub g S) S' := by
    rw [← map_insertZeroBlock_directSum, intMap_intMap, augmentIdentity_mul_insertZeroBlock, map_blockDiagonal_directSum]
  have hlg : FiniteRankModel.size2 (commutant_bound_of_pow_sub t (blockSum2 S (blockSum2 ⊥ S'))) = FiniteRankModel.size2 (blockSum2 S (blockSum2 (⊥ : A.M.Sub κ) S')) := by
    rw [hnew, FiniteRankModel.dim_sum, FiniteRankModel.dim_sum, FiniteRankModel.dim_sum, FiniteRankModel.dim_bot, zero_add, dim_intMap_of_injective hg]
  have hDefectLe : A.globalMapDefect g S ≤ A.globalMapDefect t (blockSum2 S (blockSum2 ⊥ S')) := by
    calc A.globalMapDefect g S = A.globalMapDefect (t * insertZeroBlock ι κ μ) (blockSum2 S S') := by
          simp [ht, augmentIdentity_mul_insertZeroBlock, globalMapDefect, extendedLocalDefect_blockDiagonal, extendedLocalDefect_of_left_inverse _ (Matrix.one_mul 1)]
      _ ≤ _ := defect_mul_le _ _ _
      _ = _ := by rw [defect_eq_zero_of_left_inv transpose_mul_insertZeroBlock, add_zero, map_insertZeroBlock_directSum]
  obtain ⟨y', hy, hImageSpec⟩ := h.count2 (rowSupportCount (Matrix.fromRows g 0))
  rw [sum_log_rowSupportCount_fromRows_zero] at hy
  rw [← hnew] at hImageSpec
  obtain ⟨X', hX, hInductionResult⟩ := augmentIdentity_estimate_induction _ ι rfl (Matrix.fromRows g 0) _ a 0
    (by rintro (k | m) i hi
        exacts [hab k i hi, absurd rfl hi]) hlg hImageSpec
  refine ⟨X', y', (add_le_add_right hDefectLe _).trans hX, hy, ?_⟩
  have := hInductionResult.perm_matrix (Equiv.sumAssoc ι κ μ).symm
  rw [perm_matrix_sumAssoc_directSum] at this
  convert this using 1 <;> funext j <;> rcases j with (i | k) | m <;> rfl

end SubmoduleMatrixLemmas
end AuxiliaryTheory
