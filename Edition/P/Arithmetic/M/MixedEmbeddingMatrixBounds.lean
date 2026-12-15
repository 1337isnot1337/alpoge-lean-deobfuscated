/- Reading edition
Constructs a real matrix representing the local actions at infinite places, computes its
absolute determinant, and bounds local coordinates through its real components.
-/

import P.Arithmetic.L.LatticeMinimaAndCovolumeReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open ArithmeticCore.Roth2.Subspace2 (mixedEmbeddingCoords mixed_coordinates_apply)
open scoped Classical

namespace MixedEmbeddingMatrixBound

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

abbrev MixedEmbeddingSpace : Type :=
  ({w : InfinitePlace F // IsReal w} → Fin n → ℝ) × ({w : InfinitePlace F // IsComplex w} → Fin n → ℂ)

def coordinates5 (x : MixedEmbeddingSpace F n) : index F × Fin n → ℝ
  | (Sum.inl w, k) => x.1 w k
  | (Sum.inr (w, i), k) => if i = 0 then (x.2 w k).re else (x.2 w k).im

def mixedCoordsEquiv : (index F × Fin n → ℝ) ≃ₗ[ℝ] MixedEmbeddingSpace F n where
  toFun y := (fun w k => y (Sum.inl w, k), fun w k => ⟨y (Sum.inr (w, 0), k), y (Sum.inr (w, 1), k)⟩)
  map_add' y y' := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  map_smul' c y := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp
  invFun := coordinates5 F n
  left_inv y := by
    funext p
    rcases p with ⟨w | ⟨w, i⟩, k⟩
    · rfl
    · fin_cases i <;> simp [coordinates5]
  right_inv x := by
    refine Prod.ext ?_ ?_ <;> funext w k
    · rfl
    · apply Complex.ext <;> simp [coordinates5]

variable {F n}

def blockMap2 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    MixedEmbeddingSpace F n →ₗ[ℝ] MixedEmbeddingSpace F n :=
  LinearMap.prodMap
    (LinearMap.pi fun w =>
      (Matrix.toLin' ((G w.1).map (embedding_of_isReal w.2))).comp (LinearMap.proj w))
    (LinearMap.pi fun w =>
      ((Matrix.toLin' ((G w.1).map w.1.embedding)).restrictScalars ℝ).comp (LinearMap.proj w))

theorem det_mixed_embedding_linear_map (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    LinearMap.det (blockMap2 G) =
      (∏ w : {w : InfinitePlace F // IsReal w}, embedding_of_isReal w.2 (G w.1).det) *
        ∏ w : {w : InfinitePlace F // IsComplex w}, Complex.normSq (w.1.embedding (G w.1).det) := by
  rw [blockMap2, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_toLin', RingHom.map_det, RingHom.mapMatrix_apply]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply,
      RingHom.map_det, RingHom.mapMatrix_apply]

def mixedEmbeddingMatrix (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    Matrix (index F × Fin n) (index F × Fin n) ℝ :=
  LinearMap.toMatrix' ((mixedCoordsEquiv F n).symm.toLinearMap ∘ₗ blockMap2 G ∘ₗ
    (mixedCoordsEquiv F n).toLinearMap)

theorem abs_det_mixed_embedding_matrix (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) :
    |(mixedEmbeddingMatrix G).det| = ∏ w : InfinitePlace F, w (G w).det ^ w.mult := by
  have h := LinearMap.det_conj (blockMap2 G) (mixedCoordsEquiv F n).symm
  rw [LinearEquiv.symm_symm] at h
  rw [mixedEmbeddingMatrix, LinearMap.det_toMatrix', h, det_mixed_embedding_linear_map, prod_eq_prod_mul_prod, abs_mul,
    Finset.abs_prod, Finset.abs_prod]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isReal, pow_one, ← norm_embedding_of_isReal w.2, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [mult_isComplex, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
      norm_embedding_eq]

theorem mixed_coords_equiv_embedding (z : Fin n → F) :
    mixedCoordsEquiv F n (mixedEmbeddingCoords F n z) =
      (fun w k => embedding_of_isReal w.2 (z k), fun w k => w.1.embedding (z k)) := by
  refine Prod.ext ?_ ?_ <;> funext w k
  · simp [mixedCoordsEquiv, mixed_coordinates_apply, stdBasis_apply_isReal, mixedEmbedding_apply_isReal]
  · apply Complex.ext <;>
      simp [mixedCoordsEquiv, mixed_coordinates_apply, mixedEmbedding_apply_isComplex]

theorem mixed_embedding_matrix_mulVec (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (z : Fin n → F) :
    mixedEmbeddingMatrix G *ᵥ mixedEmbeddingCoords F n z = coordinates5 F n
      (fun w r => embedding_of_isReal w.2 ((G w.1 *ᵥ z) r),
        fun w r => w.1.embedding ((G w.1 *ᵥ z) r)) := by
  rw [mixedEmbeddingMatrix, LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, mixed_coords_equiv_embedding]
  change coordinates5 F n _ = _
  congr 1
  refine Prod.ext ?_ ?_ <;> funext w r
  · simp [blockMap2, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl
  · simp [blockMap2, Matrix.toLin'_apply, RingHom.map_mulVec]
    rfl

end MixedEmbeddingMatrixBound

open MixedEmbeddingMatrixBound in
theorem mixed_embedding_matrix_bound : MixedEmbeddingMatrixBound := by
  intro F _ _ n G
  refine ⟨mixedEmbeddingMatrix G, (abs_det_mixed_embedding_matrix G).le, fun z w r ρ hρ => ?_⟩
  set s := w.embedding ((G w *ᵥ z) r) with hs
  rw [← norm_embedding_eq w, ← hs]
  by_cases hw : w.IsReal
  · have h := hρ (Sum.inl ⟨w, hw⟩, r).1 rfl
    rw [mixed_embedding_matrix_mulVec] at h
    simp only [coordinates5] at h
    have hn : ‖s‖ = |embedding_of_isReal hw ((G w *ᵥ z) r)| := by
      rw [hs, ← embedding_of_isReal_apply hw, Complex.norm_real, Real.norm_eq_abs]
    have h0 := abs_nonneg (embedding_of_isReal hw ((G w *ᵥ z) r))
    linarith
  · have hcx := not_isReal_iff_isComplex.1 hw
    have h0 := hρ (Sum.inr (⟨w, hcx⟩, 0)) rfl
    have h1 := hρ (Sum.inr (⟨w, hcx⟩, 1)) rfl
    rw [mixed_embedding_matrix_mulVec] at h0 h1
    simp only [coordinates5, ite_true, one_ne_zero, ite_false] at h0 h1
    have hn := Complex.norm_le_abs_re_add_abs_im s
    linarith

end ArithmeticCore.FixedDegree2
