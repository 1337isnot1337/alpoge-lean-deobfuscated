/- Reading edition
Shows the vertex and flagged product is block diagonal with invertible blocks preserving
signed digit subspaces, and that an invertible map sending a subspace into itself fixes
it.
-/

module
public import P.Zeta.C.ConjugateBlockProducts
public import P.Auxiliary.P.PolynomialCoefficientMatrices
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Auxiliary.B.BlockProductsAndDimension

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter.VertexFlaggedInvariance

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone

theorem sum_coeff_mul_X_pow_eq_coeff_mul {K : Type} [CommRing K] (Q F : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * X ^ (j : ℕ)).coeff r * F.coeff j = (Q * F).coeff r := by
  rw [mul_comm Q F, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => F.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * X ^ j).coeff r * F.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem mult_matrix_mul2 {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    LocalModels.multMatrix Q n n * LocalModels.multMatrix R n n = LocalModels.multMatrix (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, LocalModels.multMatrix]
  rw [sum_coeff_mul_X_pow_eq_coeff_mul Q (R * X ^ (i : ℕ)) r.2, mul_assoc]

theorem exists_mult_matrix_right_inverse {K : Type} [Field K] (Q : K[X]) (hQ : Q.coeff 0 ≠ 0) (n : ℕ) :
    ∃ R : K[X], LocalModels.multMatrix Q n n * LocalModels.multMatrix R n n = 1 := by
  have hX : IsCoprime (X ^ n : K[X]) Q := by
    apply IsCoprime.pow_left
    rw [Irreducible.coprime_iff_not_dvd irreducible_X, X_dvd_iff]
    exact hQ
  obtain ⟨a, c, hac⟩ := hX
  refine ⟨c, ?_⟩
  rw [mult_matrix_mul2]
  have hQMulC : Q * c = 1 - a * X ^ n := by rw [← hac]; ring
  ext r i
  simp only [LocalModels.multMatrix, Matrix.one_apply]
  rw [hQMulC, sub_mul, one_mul, coeff_sub, mul_assoc, ← pow_add, coeff_mul_X_pow', coeff_X_pow]
  have hr : ¬ (n + (i : ℕ) ≤ r) := by omega
  rw [if_neg hr, sub_zero]; simp only [Fin.ext_iff]

section Blocks

variable {L : Type} [Field L] {k m : ℕ}

def matrixBlock (f : Fin k → Matrix (Fin m) (Fin m) L) : Matrix (Fin k × Fin m) (Fin k × Fin m) L :=
  Matrix.of fun p p' => if p.1 = p'.1 then f p.1 p.2 p'.2 else 0

theorem block_mul2 (f g : Fin k → Matrix (Fin m) (Fin m) L) : matrixBlock f * matrixBlock g = matrixBlock fun v => f v * g v := by
  ext p p'
  simp only [matrixBlock, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p.1]
  · by_cases hp : p.1 = p'.1
    · simp [hp, Matrix.mul_apply]
    · simp [hp]
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem matrix_block_one2 : matrixBlock (fun _ : Fin k => (1 : Matrix (Fin m) (Fin m) L)) = 1 := by
  ext p p'
  simp only [matrixBlock, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]

end Blocks

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

theorem map_eq_block_mult_matrix (E : h.ExpansionData k) (b : ℕ) :
    (ConjugateBlockProducts.blockDiagonalProduct E b).map (algebraMap (𝓞 L) L) =
      matrixBlock fun v => LocalModels.multMatrix ((ConjugateBlockProducts.otherLinearFormsProduct E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  ext p p'
  simp only [ConjugateBlockProducts.blockDiagonalProduct, matrixBlock, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · simp only [LocalModels.multMatrix, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  · simp

theorem vertex_product_mul_expansion_coeff_matrix (E : h.ExpansionData k) (b : ℕ) :
    (toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) *
      (toF (expansionCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) =
      matrixBlock fun v => LocalModels.multMatrix ((ConjugateBlockProducts.otherLinearFormsProduct E b v).map (algebraMap (𝓞 L) L)) (2 * b) (2 * b) := by
  rw [← Matrix.map_mul, ConjugateBlockProducts.vertex_mul_flagged_eq_block, map_eq_block_mult_matrix]

theorem map_block_mult_matrix_step_tensor_le (z : Fin k → h.W.M.F) (b : ℕ) (q : Fin k → L[X]) :
    SubmoduleModel.Sub.map (matrixBlock fun v => LocalModels.multMatrix (q v) (2 * b) (2 * b)) (stepTensor2 h z b) ≤ stepTensor2 h z b := by
  rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  rw [SubmoduleModel.Sub.mem_comap2]
  unfold stepTensor2 at hx ⊢
  rw [LocalModels.mem_sigmaTensor_iff] at hx ⊢
  intro p
  rw [arithmeticAction_apply]
  have e : (fun _ : Unit => ∑ p', (matrixBlock fun v => LocalModels.multMatrix (q v) (2 * b) (2 * b)) p p' • x p') =
      ∑ p', (matrixBlock fun v => LocalModels.multMatrix (q v) (2 * b) (2 * b)) p p' • (fun _ : Unit => x p') := by
    funext u; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun p' _ => ?_
  by_cases hp : p.1 = p'.1 ∧ (p'.2 : ℕ) ≤ p.2
  · refine Submodule.smul_mem _ _ ?_
    have hle : (z p'.1).step ((b : ℝ) - (p'.2 : ℝ)) ≤ (z p.1).step ((b : ℝ) - (p.2 : ℝ)) := by
      rw [hp.1]
      apply (z p'.1).anti
      have : ((p'.2 : ℕ) : ℝ) ≤ (p.2 : ℕ) := by exact_mod_cast hp.2
      linarith
    exact SubmoduleModel.Sub.le_iff_pointwise.mp hle (hx p')
  · have h0 : (matrixBlock fun v => LocalModels.multMatrix (q v) (2 * b) (2 * b)) p p' = 0 := by
      simp only [matrixBlock, Matrix.of_apply, LocalModels.multMatrix]
      split_ifs with h1
      · rw [coeff_mul_X_pow', if_neg fun hle => hp ⟨h1, hle⟩]
      · rfl
    rw [h0, zero_smul]; exact Submodule.zero_mem _

theorem map_vertex_flagged_le (E : h.ExpansionData k) (z : Fin k → h.W.M.F) (b : ℕ) :
    SubmoduleModel.Sub.map ((toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) *
      (toF (expansionCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L)) (stepTensor2 h z b) ≤ stepTensor2 h z b := by
  rw [vertex_product_mul_expansion_coeff_matrix]
  exact map_block_mult_matrix_step_tensor_le z b _

theorem vertex_flagged_det_ne_zero (E : h.ExpansionData k) (b : ℕ) :
    ((toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) *
      (toF (expansionCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L)).det ≠ 0 := by
  choose R hR using fun v => exists_mult_matrix_right_inverse ((ConjugateBlockProducts.otherLinearFormsProduct E b v).map (algebraMap (𝓞 L) L))
    (by rw [Polynomial.coeff_map]; exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (ConjugateBlockProducts.erasedProduct_coeff_zero_ne_zero E b v))
    (2 * b)
  have h1 : (toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) *
      (toF (expansionCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) *
        matrixBlock (fun v => LocalModels.multMatrix (R v) (2 * b) (2 * b)) = 1 := by
    rw [vertex_product_mul_expansion_coeff_matrix, block_mul2]
    simp only [hR]
    exact matrix_block_one2
  intro h0
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
  exact zero_ne_one h2

theorem map_eq_of_det_ne_zero_of_le {ι : Type} [Fintype ι] [DecidableEq ι] {t : Matrix ι ι L} (ht : t.det ≠ 0)
    {X : h.W.M.Sub ι} (hX : SubmoduleModel.Sub.map t X ≤ X) : SubmoduleModel.Sub.map t X = X := by
  refine LocalModels.Truncation.eq_of_le_of_dim_le2 hX ?_
  rw [LocalModels.Truncation.dim_map_of_comap_bot (LocalModels.Truncation.comap_bot_of_det_ne_zero ht)]

theorem coeff_zero_shiftedHeight_ne_zero (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) :
    algebraMap (𝓞 L) L ((linearFactorProduct2 E).coeff 0) ≠ 0 := by
  have hc : (linearFactorProduct2 E).coeff 0 = ∏ v, E.mappedLift v 0 1 := by
    simp [linearFactorProduct2, shiftOverlap, LocalModels.linearForm, coeff_zero_prod]
  rw [hc, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have hAtV := h₀.2 v
  simp only [LocalModels.Data2.ratio_scalar_descends, mul_zero, mul_one, zero_add] at hAtV
  rw [E.cast v] at hAtV
  simpa only [toF, Matrix.map_apply] using hAtV

end ZetaTheory.GridApproximation.Scatter.VertexFlaggedInvariance
