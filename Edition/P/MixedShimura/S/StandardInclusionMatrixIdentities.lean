/- Reading edition
Records identities for the standard inclusion matrix, complexified rational Lie spans and
their evaluations, showing that evaluated spans consist of symmetric matrices under
suitable hypotheses.
-/

import P.MixedShimura.L.LocalChartsForSubdomains
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.MemSubvarietyIffCoordInSlice
open Matrix Complex Siegel2
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r G : ℕ}

def firstColumnsEmbedding (g r : ℕ) : Matrix (Fin (g + r)) (Fin g) ℂ := (1 : CoordinateFamily (g + r)).submatrix (Equiv.refl _) (Fin.castAdd r)
theorem mul_inclusion_eq_submatrix {κ : Type} (A : Matrix κ (Fin (g + r)) ℂ) : A * firstColumnsEmbedding g r = A.submatrix id (Fin.castAdd r) :=
  mul_submatrix_one _ _ _
theorem inclusion_sandwich_eq_topLeft (T : CoordinateFamily (g + r)) : (firstColumnsEmbedding g r)ᵀ * T * firstColumnsEmbedding g r = T.submatrix (Fin.castAdd r) (Fin.castAdd r) := by
  rw [mul_inclusion_eq_submatrix, ← transpose_transpose T, ← transpose_mul, mul_inclusion_eq_submatrix]; rfl
theorem inclusion_transpose_mul_self : (firstColumnsEmbedding g r)ᵀ * firstColumnsEmbedding g r = 1 := by
  rw [← Matrix.mul_one (firstColumnsEmbedding g r)ᵀ, inclusion_sandwich_eq_topLeft, submatrix_one _ (Fin.castAdd_injective _ _)]
theorem inclusion_conj_eq : (firstColumnsEmbedding g r).map (starRingEnd ℂ) = firstColumnsEmbedding g r := congrArg (submatrix · _ _) (map_one (matrixConj (n := Fin (g + r))))
theorem from_cols_eq_chart_frame (T : CoordinateFamily (g + r)) (Q : Matrix (SymplecticIndex (g + r)) (Fin (g + r)) ℂ)
    (h1 : ∀ a i, Q a (Fin.castAdd r i) = star (periodGraphInclusion T a (Fin.castAdd r i)))
    (h2 : ∀ a j, Q a (Fin.natAdd g j) = (Pi.single (.inl (Fin.natAdd g j)) 1 : SymplecticIndex (g + r) → ℂ) a) :
    fromCols (periodGraphInclusion T) Q = chartFrame (firstColumnsEmbedding g r * (firstColumnsEmbedding g r)ᵀ) T := by
  have a : ∀ (A : CoordinateFamily (g + r)) i j, (A * (firstColumnsEmbedding g r * (firstColumnsEmbedding g r)ᵀ)) i (Fin.castAdd r j) = A i (Fin.castAdd r j) := fun A i j =>
    congrFun₂ ((mul_inclusion_eq_submatrix (A * (firstColumnsEmbedding g r * (firstColumnsEmbedding g r)ᵀ))).symm.trans (Eq.trans (by rw [Matrix.mul_assoc, Matrix.mul_assoc, inclusion_transpose_mul_self, Matrix.mul_one]) (mul_inclusion_eq_submatrix A))) i j
  have b : ∀ (A : CoordinateFamily (g + r)) i j, (A * (firstColumnsEmbedding g r * (firstColumnsEmbedding g r)ᵀ)) i (Fin.natAdd g j) = 0 := fun A i j => by
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (one_apply_ne (i := Fin.natAdd g j) (j := Fin.castAdd r k)
      (Fin.ne_of_val_ne (by simp; omega)))
  have a1 := a 1
  have hB1 := b 1
  rw [one_mul] at a1 hB1
  ext (i | i) (j | j)
  · rfl
  · induction j using Fin.addCases <;> simp [chartFrame, h1, h2, a, b, a1, hB1, periodGraphInclusion, Matrix.one_apply, Pi.single_apply]
  · rfl
  · induction j using Fin.addCases <;> simp [chartFrame, h1, h2, a1, hB1, periodGraphInclusion, Matrix.one_apply]
theorem product_relation_of_torsion {F : MatrixFamily G ℂ} (h : F.det ≠ 0) : (-I • (F * fromBlocks (I • 1) 0 0 (-I • 1) * F⁻¹)) * F = F * GlobalSections2 := by
  rw [smul_mul_assoc, nonsing_inv_mul_cancel_right _ _ h.isUnit, ← mul_smul_comm, fromBlocks_smul]
  simp [smul_smul]

abbrev ratMatrixToComplex2 : MatrixFamily G ℚ →+* MatrixFamily G ℂ := (Rat.castHom ℂ).mapMatrix
abbrev toFamily2 (𝔨 : Lie G) : Submodule ℂ (MatrixFamily G ℂ) := Submodule.span ℂ (ratMatrixToComplex2 '' (𝔨 : Set (MatrixFamily G ℚ)))
theorem commutator_mem_complex_span {𝔨 : Lie G} {A : MatrixFamily G ℂ} (h : ∀ B ∈ 𝔨, A * ratMatrixToComplex2 B - ratMatrixToComplex2 B * A ∈ toFamily2 𝔨) : ∀ B ∈ toFamily2 𝔨, A * B - B * A ∈ toFamily2 𝔨 :=
  (Submodule.span_le (p := (toFamily2 𝔨).comap (LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A))).2 (Set.image_subset_iff.2 h)
theorem hRelation3 {𝔨 : Lie G} {A : MatrixFamily G ℂ} (h : ∀ B ∈ 𝔨, A * ratMatrixToComplex2 B - ratMatrixToComplex2 B * A ∈ toFamily2 𝔨) : IsConjugationAndAdStableLieSubspace (-I • A) (toFamily2 𝔨) := by
  refine ⟨fun A a => commutator_mem_complex_span fun B b => neg_sub (ratMatrixToComplex2 B * A) _ ▸ neg_mem (commutator_mem_complex_span (fun C c => Submodule.subset_span
    ⟨_, 𝔨.lie_mem b c, by rw [Ring.lie_def, map_sub, map_mul, map_mul]⟩) A a), fun A a => ?_, fun B b => ?_⟩
  · induction a using Submodule.span_induction with
    | mem x h => obtain ⟨B, b, rfl⟩ := h; exact Submodule.subset_span ⟨B, b, by ext; simp⟩
    | zero => simp
    | add x y _ _ a b => exact (map_add matrixConj x y).symm ▸ add_mem a b
    | smul c x _ a => exact (show matrixConj (c • x) = starRingEnd ℂ c • matrixConj x by ext; simp) ▸ Submodule.smul_mem _ _ a
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (commutator_mem_complex_span h B b)
theorem span_action_eq_map_eval (𝔨 : Lie G) (T : CoordinateFamily G) :
    Submodule.span ℂ ((fun A => periodGraphQuotient T * ratMatrixToComplex2 A * periodGraphInclusion T) '' (𝔨 : Set (MatrixFamily G ℚ))) = (toFamily2 𝔨).map (ev T) := by
  rw [Submodule.map_span, Set.image_image]; rfl
theorem ev_span_isSymm {𝔨 : Lie G} (h : ∀ A ∈ 𝔨, IsInfinitesimallySymplectic A) {T : CoordinateFamily G} (s : T.IsSymm) : ∀ Z ∈ (toFamily2 𝔨).map (ev T), Z.IsSymm := by
  rw [← span_action_eq_map_eval]
  refine (Submodule.span_le (p := LinearMap.eqLocus (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap .id)).2
    (Set.image_subset_iff.2 fun A a => ?_)
  have e : periodGraphQuotient T = (periodGraphInclusion T)ᵀ * J (Fin G) ℂ := by simp [periodGraphQuotient, periodGraphInclusion, J, transpose_fromRows, fromCols_mul_fromBlocks, s.eq]
  have := congrArg ratMatrixToComplex2 (h A a)
  rw [map_add, map_mul, map_mul, map_zero, show ratMatrixToComplex2 (J _ ℚ) = J _ ℂ by simp [J, fromBlocks_map, Matrix.map_neg],
    add_eq_zero_iff_neg_eq] at this
  change (periodGraphQuotient T * ratMatrixToComplex2 A * periodGraphInclusion T)ᵀ = periodGraphQuotient T * ratMatrixToComplex2 A * periodGraphInclusion T
  rw [e, Matrix.mul_assoc _ (J _ ℂ), transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, mul_neg,
    Matrix.mul_assoc]
  exact congrArg (_ * ·) (congrArg (· * periodGraphInclusion T) this)

end MixedShimura2.MemSubvarietyIffCoordInSlice
