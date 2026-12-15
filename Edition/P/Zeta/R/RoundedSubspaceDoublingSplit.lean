/- Reading edition
Shows the doubled rounded subspace equals, up to reindexing, a block sum of top, the
original rounded subspace, and bottom for integer step profiles.
-/

module

public import P.Zeta.D.DoublingColumnDecomposition

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter.DoublingDecomposition

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone ZetaTheory.GridApproximation.Scatter

open ColumnSplit

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem roundedGamma_double_eq_blockSum {k : ℕ} (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ)
    (hu : ∀ v, LocalModels.IsIntegerStep (u v) b) :
    ∃ σ : Fin (k * b) ⊕ (Fin (expansionSize k b) ⊕ Fin (k * b)) ≃ Fin (expansionSize k (2 * b)),
      expansionComap h E u (2 * b) =
        ((⊤ : h.W.M.Sub (Fin (k * b))).blockSum ((expansionComap h E u b).blockSum (⊥ : h.W.M.Sub (Fin (k * b))))).map
          (equivMatrix L σ) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨sig 0 b, ?_⟩
    apply SubmoduleModel.Sub.ext
    intro x
    have hx : x = 0 := funext fun i => absurd i.2 (by simp [expansionSize])
    subst hx
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  refine ⟨sig k b, ?_⟩
  have hbot : ∀ v (a : ℝ), (b : ℝ) + 1 ≤ a → (u v).step a = ⊥ := fun v a ha =>
    le_bot_iff.mp ((hu v).2.2 ▸ (u v).anti ha)
  have htop : ∀ v (a : ℝ), a ≤ -(b : ℝ) → (u v).step a = ⊤ := fun v a ha =>
    top_le_iff.mp ((hu v).2.1 ▸ (u v).anti ha)
  have hBNonneg : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hu2 : ∀ v, LocalModels.IsIntegerStep (u v) (2 * b) := fun v =>
    ⟨(hu v).1, htop v _ (by push_cast; linarith), hbot v _ (by push_cast; linarith)⟩
  have hG : ∀ c, (∀ v, LocalModels.IsIntegerStep (u v) c) →
      expansionComap h E u c = SubmoduleModel.Sub.comap2 (toF (productPowerCoeffMatrix E c)) (⨅ v, localBranchSub E u v (c : ℤ) (expansionSize k c)) := fun c hc => by
    unfold expansionComap
    rw [torusConjugate_eq_iInf_branch h E u c hc]
  let Z : ℕ → h.W.M.Sub Unit := fun j => if j < b then ⊥ else ⊤
  have hZMonotone : Monotone Z := by
    intro i j hij
    by_cases hj : j < b
    · have hi : i < b := lt_of_le_of_lt hij hj
      simp only [Z, hi, hj, if_true, le_refl]
    · simp only [Z, hj, if_false]
      exact le_top
  have hLeBranchSpace : ∀ v, localBranchSub E u v ((2 * b : ℕ) : ℤ) (expansionSize k (2 * b)) ≤ LocalModels.Determinant2.branchSpace (E.g v) Z (expansionSize k (2 * b)) :=
    fun v => branchSpace_mono (E.g v) (U := fun j : ℕ => (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - (j : ℝ))) (U' := Z)
      (fun j => by
        by_cases hj : j < b
        · simp only [Z, hj, if_true]
          refine le_of_eq (hbot v _ ?_)
          have : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
          push_cast
          linarith
        · simp only [Z, hj, if_false]
          exact le_top) _
  have hA1 : ∀ v (y : Fin (k * b) → h.W.M.W),
      act2 h.W.M.W (blockMatrix3 E b) y ∈ (localBranchSub E u v ((2 * b : ℕ) : ℤ) (expansionSize k (2 * b))).1 := fun v y => by
    rw [leftColumns_factor E hk, arithmeticAction_mul_apply]
    have hle := map_top_left_le_branch E hk b v (fun j : ℕ => (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - (j : ℝ)))
      (fun j => htop v _ (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
    exact SubmoduleModel.Sub.le_iff_pointwise.mp hle (SubmoduleModel.Sub.mem_map2.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hActionMemBranchSpace : ∀ v (y : Fin (k * b) → h.W.M.W),
      act2 h.W.M.W (blockMatrix3 E b) y ∈ (LocalModels.Determinant2.branchSpace (E.g v) Z (expansionSize k (2 * b))).1 := fun v y => by
    rw [leftColumns_factor E hk, arithmeticAction_mul_apply]
    have hle := map_top_left_le_branch E hk b v Z (fun j => by simp only [Z]; rw [if_neg (by omega)])
    exact SubmoduleModel.Sub.le_iff_pointwise.mp hle (SubmoduleModel.Sub.mem_map2.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hZ2 : ∀ v (y : Fin (expansionSize k b) → h.W.M.W),
      act2 h.W.M.W (columnMatrix2 E b) y ∈ (LocalModels.Determinant2.branchSpace (E.g v) Z (expansionSize k (2 * b))).1 := fun v y => by
    rw [middleColumns_factor E hk, arithmeticAction_mul_apply]
    have hle := map_top_middle_le_branch E hk b v Z (fun j => by simp only [Z]; rw [if_neg (by omega)])
    exact SubmoduleModel.Sub.le_iff_pointwise.mp hle (SubmoduleModel.Sub.mem_map2.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hA2 : ∀ v (y : Fin (expansionSize k b) → h.W.M.W),
      act2 h.W.M.W (columnMatrix2 E b) y ∈ (localBranchSub E u v ((2 * b : ℕ) : ℤ) (expansionSize k (2 * b))).1 ↔
        act2 h.W.M.W (toF (productPowerCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin (expansionSize k b)) L) y ∈ (localBranchSub E u v (b : ℤ) (expansionSize k b)).1 :=
    fun v y => by
      rw [middleColumns_factor E hk, arithmeticAction_mul_apply, ← comap_middle_localBranch E hk h₀ u b v, SubmoduleModel.Sub.mem_comap2]
  have hActionMemImpliesZero : ∀ y : Fin (k * b) → h.W.M.W,
      (∀ v, act2 h.W.M.W (rightColumns E b) y ∈ (LocalModels.Determinant2.branchSpace (E.g v) Z (expansionSize k (2 * b))).1) → y = 0 := by
    intro y H
    let polyMatrix : Matrix (Fin (k * b)) (Fin (k * b)) L :=
      LocalModels.Truncation.sigmaMatrices (fun m : Fin (k * b) => productForm E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)) (k * b)
    have hCompositeActionZero : ∀ v, act2 h.W.M.W (LocalModels.truncInvSymPow (E.g v) b (k * b)) (act2 h.W.M.W polyMatrix y) = 0 := fun v => by
      have h1 := H v
      rw [rightColumns_factor E hk, arithmeticAction_mul_apply, ← SubmoduleModel.Sub.mem_comap2, comap_right_branch E h₀ b v hZMonotone,
        LocalModels.Determinant2.eq_comap_truncInvSymPow (E.det v) hZMonotone (q := b) (by simp [Z]) (k * b),
        transformedFamily_eq_bot (U := Z) (q := b) (fun j hj => by simp [Z, hj]), SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.val_bot2,
        Submodule.mem_bot] at h1
      exact h1
    have hB0 := eq_zero_of_pairwise_kernels E.g E.det E.pairwise_first_rows_independent b (k * b) (by simp [mul_comm]) _ hCompositeActionZero
    refine eq_zero_of_triangular_action polyMatrix (fun i j hij => ?_) (fun i => ?_) y hB0
    · simp only [polyMatrix, LocalModels.Truncation.sigmaMatrices]
      rw [coeff_mul_X_pow', if_neg (by have := Fin.lt_def.mp hij; omega)]
    · simp only [polyMatrix, LocalModels.Truncation.sigmaMatrices]
      rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact pow_ne_zero _ (productForm_coeff_zero_ne_zero E h₀)
  have key : ∀ y : Fin (k * b) ⊕ (Fin (expansionSize k b) ⊕ Fin (k * b)) → h.W.M.W,
      (∀ v, act2 h.W.M.W (toF (productPowerCoeffMatrix E (2 * b)) : Matrix (Fin (expansionSize k (2 * b))) (Fin (expansionSize k (2 * b))) L)
        (y ∘ (sig k b).symm) ∈ (localBranchSub E u v ((2 * b : ℕ) : ℤ) (expansionSize k (2 * b))).1) ↔
      y ∈ ((⊤ : h.W.M.Sub (Fin (k * b))).blockSum ((SubmoduleModel.Sub.comap2 (toF (productPowerCoeffMatrix E b))
        (⨅ v, localBranchSub E u v (b : ℤ) (expansionSize k b))).blockSum (⊥ : h.W.M.Sub (Fin (k * b))))).1 := by
    intro y
    rw [action_split_columns, SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.val_top, SubmoduleModel.Sub.val_bot2, SubmoduleModel.Sub.mem_comap2,
      LocalModels.Truncation.mem_iInf_iff, Submodule.mem_bot]
    simp only [Submodule.mem_top, true_and]
    constructor
    · intro H
      have h3 : (fun m => y (Sum.inr (Sum.inr m))) = 0 := hActionMemImpliesZero _ fun v => by
        have hs := SubmoduleModel.Sub.le_iff_pointwise.mp (hLeBranchSpace v) (H v)
        have := Submodule.sub_mem _ (Submodule.sub_mem _ hs (hActionMemBranchSpace v (fun m => y (Sum.inl m))))
          (hZ2 v (fun m => y (Sum.inr (Sum.inl m))))
        convert this using 1
        abel
      refine ⟨fun v => (hA2 v _).mp ?_, h3⟩
      have := Submodule.sub_mem _ (H v) (hA1 v (fun m => y (Sum.inl m)))
      rw [h3, map_zero, add_zero, add_sub_cancel_left] at this
      exact this
    · rintro ⟨h2, h3⟩ v
      rw [h3, map_zero, add_zero]
      exact Submodule.add_mem _ (hA1 v _) ((hA2 v _).mpr (h2 v))
  rw [ZeroEstimates.Field.BlockSum2.equivMatrix_eq_selectionMatrix_symm, hG (2 * b) hu2, hG b hu]
  apply SubmoduleModel.Sub.ext
  intro x
  rw [SubmoduleModel.Sub.mem_map_reindex, SubmoduleModel.Sub.mem_comap2, LocalModels.Truncation.mem_iInf_iff]
  constructor
  · intro hx
    refine ⟨x ∘ sig k b, (key _).mp ?_, ?_⟩
    · have e : (x ∘ sig k b) ∘ (sig k b).symm = x := by funext i; simp
      rw [e]
      exact hx
    · funext i
      simp
  · rintro ⟨y, hy, rfl⟩
    exact (key y).mpr hy

end ZetaTheory.GridApproximation.Scatter.DoublingDecomposition
