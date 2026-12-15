/- Reading edition
Splits the doubled presentation matrix into three column blocks, factoring each through
multiplication matrices, and shows how each block interacts with branch subspaces under
pullback or image.
-/

module

public import P.Zeta.P.PresentationMatricesForLocalExpansion
public import P.Zeta.T.TorusConjugateMatrixBounds
public import P.Zeta.B.BranchSpaceMonotonicity

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter.DoublingDecomposition

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone ZetaTheory.GridApproximation.Scatter

namespace ColumnSplit

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

def productForm (E : h.ExpansionData k) : L[X] := ∏ v, LocalModels.linearForm (E.g v) 0

def productFormErase (E : h.ExpansionData k) (v : Fin k) : L[X] := ∏ w ∈ Finset.univ.erase v, LocalModels.linearForm (E.g w) 0

theorem productForm_eq_mul_erase (E : h.ExpansionData k) (v : Fin k) : productForm E = LocalModels.linearForm (E.g v) 0 * productFormErase E v :=
  (Finset.mul_prod_erase Finset.univ (fun w => LocalModels.linearForm (E.g w) 0) (Finset.mem_univ v)).symm

theorem natDegree_productForm_le (E : h.ExpansionData k) : (productForm E).natDegree ≤ k := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ v, (LocalModels.linearForm (E.g v) 0).natDegree ≤ ∑ _v : Fin k, 1 :=
        Finset.sum_le_sum fun v _ => LocalModels.PolynomialAction2.natDegree_linear_form_le_one _ 0
    _ = k := by simp

theorem natDegree_erase_pow_le (E : h.ExpansionData k) (v : Fin k) (c : ℕ) : (productFormErase E v ^ c).natDegree ≤ c * (k - 1) := by
  refine natDegree_pow_le.trans (Nat.mul_le_mul_left c ?_)
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ w ∈ Finset.univ.erase v, (LocalModels.linearForm (E.g w) 0).natDegree ≤ ∑ _w ∈ Finset.univ.erase v, 1 :=
        Finset.sum_le_sum fun w _ => LocalModels.PolynomialAction2.natDegree_linear_form_le_one _ 0
    _ = k - 1 := by simp [Finset.card_erase_of_mem]

theorem nat_degree_pow_mul_x_pow_le (E : h.ExpansionData k) (j m : ℕ) : (productForm E ^ j * X ^ m).natDegree ≤ k * j + m :=
  natDegree_mul_le.trans (add_le_add ((natDegree_pow_le.trans (Nat.mul_le_mul_left j (natDegree_productForm_le E))).trans
    (le_of_eq (mul_comm j k))) (natDegree_X_pow_le m))

theorem productForm_coeff_zero_ne_zero (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) : (productForm E).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, productForm, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have := h₀.2 v
  simpa [LocalModels.linearForm, LocalModels.Data2.ratio_scalar_descends] using this

theorem map_shiftOverlap_eq_linearForm (E : h.ExpansionData k) (v : Fin k) : (shiftOverlap E v).map (algebraMap (𝓞 L) L) = LocalModels.linearForm (E.g v) 0 := by
  rw [shiftOverlap, LocalModels.PolynomialAction2.map_linearForm, E.cast v]

theorem presentation_cast_eq_sigmaMatrices (E : h.ExpansionData k) (b : ℕ) : (toF (productPowerCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin (expansionSize k b)) L) =
    LocalModels.Truncation.sigmaMatrices (fun m : Fin (expansionSize k b) => productForm E ^ ((expansionSize k b - 1 - m) / k) * X ^ (m : ℕ)) (expansionSize k b) := by
  ext r m
  simp only [toF, Matrix.map_apply, productPowerCoeffMatrix, LocalModels.Truncation.sigmaMatrices]
  rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
    linearFactorProduct2, Polynomial.map_prod]
  simp only [map_shiftOverlap_eq_linearForm]
  rfl

def sig (k b : ℕ) : Fin (k * b) ⊕ (Fin (expansionSize k b) ⊕ Fin (k * b)) ≃ Fin (expansionSize k (2 * b)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by unfold expansionSize; ring)))

theorem sig_inl_val {b : ℕ} (m : Fin (k * b)) : (sig k b (Sum.inl m) : ℕ) = m := by simp [sig]

theorem sig_inr_inl_val {b : ℕ} (m : Fin (expansionSize k b)) : (sig k b (Sum.inr (Sum.inl m)) : ℕ) = k * b + m := by simp [sig]

theorem sig_inr_inr_val {b : ℕ} (m : Fin (k * b)) : (sig k b (Sum.inr (Sum.inr m)) : ℕ) = k * b + (expansionSize k b + m) := by
  simp [sig]

def blockMatrix3 (E : h.ExpansionData k) (b : ℕ) : Matrix (Fin (expansionSize k (2 * b))) (Fin (k * b)) L :=
  (toF (productPowerCoeffMatrix E (2 * b))).submatrix id fun m => sig k b (Sum.inl m)

def columnMatrix2 (E : h.ExpansionData k) (b : ℕ) : Matrix (Fin (expansionSize k (2 * b))) (Fin (expansionSize k b)) L :=
  (toF (productPowerCoeffMatrix E (2 * b))).submatrix id fun m => sig k b (Sum.inr (Sum.inl m))

def rightColumns (E : h.ExpansionData k) (b : ℕ) : Matrix (Fin (expansionSize k (2 * b))) (Fin (k * b)) L :=
  (toF (productPowerCoeffMatrix E (2 * b))).submatrix id fun m => sig k b (Sum.inr (Sum.inr m))

theorem action_split_columns (E : h.ExpansionData k) (b : ℕ) (y : Fin (k * b) ⊕ (Fin (expansionSize k b) ⊕ Fin (k * b)) → h.W.M.W) :
    act2 h.W.M.W (toF (productPowerCoeffMatrix E (2 * b)) : Matrix (Fin (expansionSize k (2 * b))) (Fin (expansionSize k (2 * b))) L) (y ∘ (sig k b).symm) =
      act2 h.W.M.W (blockMatrix3 E b) (fun m => y (Sum.inl m)) + (act2 h.W.M.W (columnMatrix2 E b) (fun m => y (Sum.inr (Sum.inl m))) +
        act2 h.W.M.W (rightColumns E b) (fun m => y (Sum.inr (Sum.inr m)))) := by
  funext r
  simp only [Pi.add_apply, arithmeticAction_apply, blockMatrix3, columnMatrix2, rightColumns, Matrix.submatrix_apply, id]
  rw [← Equiv.sum_comp (sig k b), Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem dim_eq_two_mul (k b : ℕ) : expansionSize k b = 2 * (k * b) := by unfold expansionSize; ring

theorem dim_double_eq_four_mul (k b : ℕ) : expansionSize k (2 * b) = 4 * (k * b) := by unfold expansionSize; ring

theorem leftColumns_factor (E : h.ExpansionData k) (hk : 0 < k) (b : ℕ) :
    blockMatrix3 E b = LocalModels.multMatrix (productForm E ^ (3 * b)) (k * b) (expansionSize k (2 * b)) *
      LocalModels.Truncation.sigmaMatrices (fun m : Fin (k * b) => productForm E ^ ((expansionSize k (2 * b) - 1 - m) / k - 3 * b) * X ^ (m : ℕ))
        (k * b) := by
  have hIndexWeightEq : ∀ m : Fin (k * b),
      (productForm E ^ ((expansionSize k (2 * b) - 1 - m) / k - 3 * b) * X ^ (m : ℕ)).natDegree < k * b := by
    intro m
    refine (nat_degree_pow_mul_x_pow_le E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (expansionSize k (2 * b) - 1 - m) k
    have hm : (m : ℕ) < k * b := m.2
    rw [mul_tsub]
    rw [dim_double_eq_four_mul] at h1 ⊢
    generalize (m : ℕ) = mv at h1 hm ⊢
    have hExpEqPow2 : k * (3 * b) = 3 * (k * b) := by ring
    rw [hExpEqPow2]
    generalize k * ((4 * (k * b) - 1 - mv) / k) = A at h1 ⊢
    generalize k * b = K at h1 hm ⊢
    omega
  rw [LocalModels.Truncation.mulMatrix_mul_coeffMatrix _ hIndexWeightEq]
  ext r m
  simp only [blockMatrix3, Matrix.submatrix_apply, id, presentation_cast_eq_sigmaMatrices, LocalModels.Truncation.sigmaMatrices, sig_inl_val]
  congr 1
  have h3 : 3 * b ≤ (expansionSize k (2 * b) - 1 - m) / k := by
    rw [Nat.le_div_iff_mul_le hk, dim_double_eq_four_mul]
    have hm : (m : ℕ) < k * b := m.2
    have hExpEqPow2 : 3 * b * k = 3 * (k * b) := by ring
    rw [hExpEqPow2]
    generalize (m : ℕ) = mv at hm ⊢
    generalize k * b = K at hm ⊢
    omega
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h3]

theorem middleColumns_factor (E : h.ExpansionData k) (hk : 0 < k) (b : ℕ) :
    columnMatrix2 E b = LocalModels.multMatrix (productForm E ^ b * X ^ (k * b)) (expansionSize k b) (expansionSize k (2 * b)) *
      (toF (productPowerCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin (expansionSize k b)) L) := by
  have hIndexWeightEq : ∀ m : Fin (expansionSize k b), (productForm E ^ ((expansionSize k b - 1 - m) / k) * X ^ (m : ℕ)).natDegree < expansionSize k b := by
    intro m
    refine (nat_degree_pow_mul_x_pow_le E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (expansionSize k b - 1 - m) k
    have hm := m.2
    generalize k * ((expansionSize k b - 1 - (m : ℕ)) / k) = A at h1 ⊢
    omega
  rw [presentation_cast_eq_sigmaMatrices E b, LocalModels.Truncation.mulMatrix_mul_coeffMatrix _ hIndexWeightEq]
  ext r m
  simp only [columnMatrix2, Matrix.submatrix_apply, id, presentation_cast_eq_sigmaMatrices, LocalModels.Truncation.sigmaMatrices, sig_inr_inl_val]
  congr 1
  have hj : (expansionSize k (2 * b) - 1 - (k * b + (m : ℕ))) / k = b + (expansionSize k b - 1 - m) / k := by
    have e1 : expansionSize k (2 * b) - 1 - (k * b + (m : ℕ)) = (expansionSize k b - 1 - m) + k * b := by
      have hm : (m : ℕ) < expansionSize k b := m.2
      generalize (m : ℕ) = mv at hm ⊢
      rw [dim_eq_two_mul] at hm
      rw [dim_double_eq_four_mul, dim_eq_two_mul]
      generalize k * b = K at hm ⊢
      omega
    rw [e1, Nat.add_mul_div_left _ _ hk, add_comm]
  rw [hj, pow_add, pow_add]
  ring

theorem rightColumns_factor (E : h.ExpansionData k) (hk : 0 < k) (b : ℕ) :
    rightColumns E b = LocalModels.multMatrix ((X : L[X]) ^ (3 * (k * b))) (k * b) (expansionSize k (2 * b)) *
      LocalModels.Truncation.sigmaMatrices (fun m : Fin (k * b) => productForm E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)) (k * b) := by
  have hIndexWeightEq : ∀ m : Fin (k * b), (productForm E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)).natDegree < k * b := by
    intro m
    refine (nat_degree_pow_mul_x_pow_le E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (k * b - 1 - m) k
    have hm : (m : ℕ) < k * b := m.2
    generalize (m : ℕ) = mv at h1 hm ⊢
    generalize k * ((k * b - 1 - mv) / k) = A at h1 ⊢
    generalize k * b = K at h1 hm ⊢
    omega
  rw [LocalModels.Truncation.mulMatrix_mul_coeffMatrix _ hIndexWeightEq]
  ext r m
  simp only [rightColumns, Matrix.submatrix_apply, id, presentation_cast_eq_sigmaMatrices, LocalModels.Truncation.sigmaMatrices, sig_inr_inr_val]
  congr 1
  have hj : (expansionSize k (2 * b) - 1 - (k * b + (expansionSize k b + (m : ℕ)))) / k = (k * b - 1 - m) / k := by
    congr 1
    have hm : (m : ℕ) < k * b := m.2
    generalize (m : ℕ) = mv at hm ⊢
    rw [dim_double_eq_four_mul, dim_eq_two_mul]
    generalize k * b = K at hm ⊢
    omega
  have hx : k * b + (expansionSize k b + (m : ℕ)) = 3 * (k * b) + m := by rw [dim_eq_two_mul]; ring
  rw [hj, hx, pow_add]
  ring

theorem localBranch_eq_branchSpace (E : h.ExpansionData k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) :
    localBranchSub E z v a e = LocalModels.Determinant2.branchSpace (E.g v) (fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ))) e :=
  rfl

theorem monotone_step_sub_nat_cast (z : Fin k → h.W.M.F) (v : Fin k) (c : ℝ) :
    Monotone fun j : ℕ => (z v).step (c - (j : ℝ)) := fun i j hij =>
  (z v).anti (by have : (i : ℝ) ≤ j := (by exact_mod_cast hij); linarith)

theorem X_eq_linearForm_one : (X : L[X]) = LocalModels.linearForm (1 : Matrix (Fin 2) (Fin 2) L) 0 := by
  simp [LocalModels.linearForm]

theorem det_cross_identity_ne_zero (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) (v : Fin k) :
    E.g v 0 0 * (1 : Matrix (Fin 2) (Fin 2) L) 0 1 - E.g v 0 1 * (1 : Matrix (Fin 2) (Fin 2) L) 0 0 ≠ 0 := by
  have := h₀.2 v
  simp only [LocalModels.Data2.ratio_scalar_descends, mul_zero, mul_one, zero_add] at this
  simpa using this

theorem natDegree_middle_add_le (E : h.ExpansionData k) (hk : 0 < k) (v : Fin k) (b : ℕ) :
    (productFormErase E v ^ b * X ^ (k * b)).natDegree + expansionSize k b ≤ expansionSize k (2 * b) - b := by
  have h1 := natDegree_erase_pow_le E v b
  have h2 := natDegree_mul_le (p := productFormErase E v ^ b) (q := (X : L[X]) ^ (k * b))
  have h3 := natDegree_X_pow_le (R := L) (k * b)
  have e1 : b * (k - 1) = k * b - b := by rw [mul_tsub, mul_one, mul_comm]
  have hBLeKB : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  rw [e1] at h1
  rw [dim_double_eq_four_mul, dim_eq_two_mul]
  generalize (productFormErase E v ^ b * X ^ (k * b)).natDegree = D at h2 ⊢
  generalize (productFormErase E v ^ b).natDegree = D1 at h1 h2
  generalize ((X : L[X]) ^ (k * b)).natDegree = D2 at h2 h3
  generalize k * b = K at h1 h3 hBLeKB ⊢
  omega

theorem comap_middle_localBranch (E : h.ExpansionData k) (hk : 0 < k) (h₀ : E.IsAdapted (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ) (v : Fin k) :
    SubmoduleModel.Sub.comap2 (LocalModels.multMatrix (productForm E ^ b * X ^ (k * b)) (expansionSize k b) (expansionSize k (2 * b)))
      (localBranchSub E u v ((2 * b : ℕ) : ℤ) (expansionSize k (2 * b))) = localBranchSub E u v (b : ℤ) (expansionSize k b) := by
  have hS : ∀ w ∈ Finset.univ.erase v, E.g v 0 0 * E.g w 0 1 - E.g v 0 1 * E.g w 0 0 ≠ 0 :=
    fun w hw => sub_ne_zero.mpr (E.pairwise_first_rows_independent (Finset.ne_of_mem_erase hw).symm)
  have hsum : ∑ _w ∈ Finset.univ.erase v, b = k * b - b := by
    simp [Finset.card_erase_of_mem, Nat.sub_mul]
  have hBLeKB : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have hWithinBoundsFirst : expansionSize k (2 * b) = (expansionSize k (2 * b) - b) + b := by
    rw [dim_double_eq_four_mul]; generalize k * b = K at hBLeKB ⊢; omega
  have hDoubleSubEq : expansionSize k (2 * b) - b = (expansionSize k b + k * b) + ∑ _w ∈ Finset.univ.erase v, b := by
    rw [hsum, dim_double_eq_four_mul, dim_eq_two_mul]; generalize k * b = K at hBLeKB ⊢; omega
  have hNatDegreeAddLe : ((X : L[X]) ^ (k * b)).natDegree + expansionSize k b ≤ expansionSize k b + k * b := by
    rw [natDegree_X_pow, add_comm]
  have hF : productForm E ^ b * X ^ (k * b) = LocalModels.linearForm (E.g v) 0 ^ b * (productFormErase E v ^ b * X ^ (k * b)) := by
    rw [productForm_eq_mul_erase E v, mul_pow, mul_assoc]
  have hU : ∀ j : ℕ, (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - ((j + b : ℕ) : ℝ)) =
      (u v).step ((((b : ℕ) : ℤ) : ℝ) - (j : ℝ)) := fun j => by
    congr 1; push_cast; ring
  rw [localBranch_eq_branchSpace, localBranch_eq_branchSpace, hF, ← LocalModels.Truncation.mulMatrix_mul_mulMatrix _ (natDegree_middle_add_le E hk v b), ← SubmoduleModel.Sub.comap_comap2,
    ZeroEstimates.comap_mult_pow_self_branch_space (E.det v) b _ _ _ hWithinBoundsFirst]
  simp only [hU]
  rw [← LocalModels.Truncation.mulMatrix_mul_mulMatrix (productFormErase E v ^ b) hNatDegreeAddLe (expansionSize k (2 * b) - b), ← SubmoduleModel.Sub.comap_comap2]
  rw [show productFormErase E v ^ b = ∏ w ∈ Finset.univ.erase v, LocalModels.linearForm (E.g w) 0 ^ b by rw [productFormErase, Finset.prod_pow]]
  rw [ZeroEstimates.comap_mult_prod_other_branch_space (E.det v) (monotone_step_sub_nat_cast u v _) E.g (fun _ => b) (Finset.univ.erase v) hS _ _ hDoubleSubEq]
  rw [X_eq_linearForm_one, ZeroEstimates.comap_mult_pow_other_branch_space (E.det v) (monotone_step_sub_nat_cast u v _) (det_cross_identity_ne_zero E h₀ v) (k * b) (expansionSize k b) _ rfl]

theorem map_top_middle_le_branch (E : h.ExpansionData k) (hk : 0 < k) (b : ℕ) (v : Fin k) (U : ℕ → h.W.M.Sub Unit)
    (hU : ∀ j, U (j + b) = ⊤) :
    (⊤ : h.W.M.Sub (Fin (expansionSize k b))).map (LocalModels.multMatrix (productForm E ^ b * X ^ (k * b)) (expansionSize k b) (expansionSize k (2 * b))) ≤
      LocalModels.Determinant2.branchSpace (E.g v) U (expansionSize k (2 * b)) := by
  have hBLeKB : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have hWithinBoundsFirst : expansionSize k (2 * b) = (expansionSize k (2 * b) - b) + b := by
    rw [dim_double_eq_four_mul]; generalize k * b = K at hBLeKB ⊢; omega
  rw [show productForm E ^ b * X ^ (k * b) = LocalModels.linearForm (E.g v) 0 ^ b * (productFormErase E v ^ b * X ^ (k * b)) by
    rw [productForm_eq_mul_erase E v, mul_pow, mul_assoc]]
  exact map_top_multMatrix_le_branch (E.det v) hU _ (natDegree_middle_add_le E hk v b) hWithinBoundsFirst

theorem map_top_left_le_branch (E : h.ExpansionData k) (hk : 0 < k) (b : ℕ) (v : Fin k) (U : ℕ → h.W.M.Sub Unit)
    (hU : ∀ j, U (j + 3 * b) = ⊤) :
    (⊤ : h.W.M.Sub (Fin (k * b))).map (LocalModels.multMatrix (productForm E ^ (3 * b)) (k * b) (expansionSize k (2 * b))) ≤
      LocalModels.Determinant2.branchSpace (E.g v) U (expansionSize k (2 * b)) := by
  have hBLeKB : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have hQ : (productFormErase E v ^ (3 * b)).natDegree + k * b ≤ expansionSize k (2 * b) - 3 * b := by
    have h1 := natDegree_erase_pow_le E v (3 * b)
    have e1 : 3 * b * (k - 1) = 3 * (k * b) - 3 * b := by rw [mul_tsub, mul_one]; ring_nf
    rw [e1] at h1
    rw [dim_double_eq_four_mul]
    generalize (productFormErase E v ^ (3 * b)).natDegree = D at h1 ⊢
    generalize k * b = K at h1 hBLeKB ⊢
    omega
  have hE : expansionSize k (2 * b) = (expansionSize k (2 * b) - 3 * b) + 3 * b := by
    rw [dim_double_eq_four_mul]; generalize k * b = K at hBLeKB ⊢; omega
  rw [show productForm E ^ (3 * b) = LocalModels.linearForm (E.g v) 0 ^ (3 * b) * productFormErase E v ^ (3 * b) by rw [productForm_eq_mul_erase E v, mul_pow]]
  exact map_top_multMatrix_le_branch (E.det v) hU _ hQ hE

theorem comap_right_branch (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) (b : ℕ) (v : Fin k) {U : ℕ → h.W.M.Sub Unit}
    (hU : Monotone U) :
    SubmoduleModel.Sub.comap2 (LocalModels.multMatrix ((X : L[X]) ^ (3 * (k * b))) (k * b) (expansionSize k (2 * b))) (LocalModels.Determinant2.branchSpace (E.g v) U (expansionSize k (2 * b))) =
      LocalModels.Determinant2.branchSpace (E.g v) U (k * b) := by
  rw [X_eq_linearForm_one]
  exact ZeroEstimates.comap_mult_pow_other_branch_space (E.det v) hU (det_cross_identity_ne_zero E h₀ v) _ _ _ (by rw [dim_double_eq_four_mul]; ring)

end ColumnSplit

end ZetaTheory.GridApproximation.Scatter.DoublingDecomposition
