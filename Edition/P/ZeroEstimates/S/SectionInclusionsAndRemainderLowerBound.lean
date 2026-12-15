/- Reading edition
Proves compatibility of section spaces with coefficient inclusions and derives a lower
bound for the relative size of their remainder images using rank and degree.
-/

module
public import P.ZeroEstimates.C.CutoutRelativeSizeAndHeight
public import P.ZeroEstimates.C.CutoutCompatibilityWithIntegerMatrices
public import P.ZeroEstimates.R.RelativeSizeImageKernelDecomposition
public import P.ZeroEstimates.P.ProgressionPolynomialDivisionMatrices
import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.LocalModels

variable {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]


theorem coeffInclusionMatrix_self (J : ℕ) : coeffInclusionMatrix J J = 1 := by
  ext r i
  simp [coeffInclusionMatrix, Matrix.one_apply, Fin.ext_iff]

theorem coeffInclusionMatrix_succ {J N : ℕ} (h : J ≤ N) : coeffInclusionMatrix J (N + 1) = coeffInclusionMatrix N (N + 1) * coeffInclusionMatrix J N := by
  ext r i
  simp only [coeffInclusionMatrix, Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin N)]
  · simp
  · intro j _ hj
    have hji : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
    simp [hji]
  · simp

theorem coeffInclusion_eq_shift_sub_shift (N : ℕ) : coeffInclusionMatrix N (N + 1) = shiftMatrix (1 : ℤ) 1 N - shiftMatrix (1 : ℤ) 0 N := by
  ext r i
  simp [coeffInclusionMatrix, shiftMatrix]

theorem int_matrix_cast_mul5 {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    intMatrixCast 𝔽 (s * t) = intMatrixCast 𝔽 s * intMatrixCast 𝔽 t :=
  Matrix.map_mul (f := Int.castRingHom 𝔽)

theorem map_coeffInclusion_succ_le (G : GradedSectionData M) (N : ℕ) :
    (G.S N).map (intMatrixCast 𝔽 (coeffInclusionMatrix N (N + 1))) ≤ G.S (N + 1) := by
  have h0 : (G.S N).map (intMatrixCast 𝔽 (shiftMatrix (1 : ℤ) 0 N)) ≤ G.S (N + 1) := by
    have e := G.inf_step_eq N 0
    simp only [neg_zero] at e
    rw [← e]
    exact inf_le_left
  have h1 : (G.S N).map (intMatrixCast 𝔽 (shiftMatrix (1 : ℤ) 1 N)) ≤ G.S (N + 1) := by
    have e := G.inf_step_eq N (-1)
    simp only [neg_neg] at e
    rw [← e]
    exact inf_le_left
  have hc : intMatrixCast 𝔽 (coeffInclusionMatrix N (N + 1)) = intMatrixCast 𝔽 (shiftMatrix (1 : ℤ) 1 N) - intMatrixCast 𝔽 (shiftMatrix (1 : ℤ) 0 N) := by
    rw [coeffInclusion_eq_shift_sub_shift]
    ext r i
    simp [intMatrixCast]
  rw [hc]
  rw [SubmoduleModel.Sub.le_iff_pointwise] at h0 h1 ⊢
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  rw [arithmeticAction_sub_apply]
  exact (G.S (N + 1)).1.sub_mem (h1 (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, rfl⟩)) (h0 (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, rfl⟩))

theorem map_coeffInclusion_le (G : GradedSectionData M) (J : ℕ) :
    ∀ N, J ≤ N → (G.S J).map (intMatrixCast 𝔽 (coeffInclusionMatrix J N)) ≤ G.S N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : intMatrixCast 𝔽 (coeffInclusionMatrix J J) = 1 := by
      rw [coeffInclusionMatrix_self]
      ext r i
      simp [intMatrixCast, Matrix.one_apply]
    rw [h1, SubmoduleModel.Sub.map_one2]
  | succ N hJDef ih =>
    rw [coeffInclusionMatrix_succ hJDef, int_matrix_cast_mul5, ← SubmoduleModel.Sub.map_map2]
    exact (SubmoduleModel.Sub.map_mono2 _ ih).trans (map_coeffInclusion_succ_le G N)

theorem cutout_mono {S S' : M.Sub ι} (h : S ≤ S') : cut2 b n E S ≤ cut2 b n E S' :=
  inf_le_inf_left _ ((Closed2.shift_le_shift_iff (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.placeImage.monotone h))

theorem remainder_rel_lower_bound (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLeTensorPow : n ≤ T.scale2 (-E) T.o) (G : GradedSectionData M) (v : ℤ) {P : ℕ} (hP : 0 < P) (J k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s * (J * G.rk - G.dg) ≤
      (T.rel ((cut2 b n E (G.S (k + J))).map (remainderMatrix (progressionRootPolynomial v P J) J (k + J)))
        (T.scale2 s (n.pow (Fin J)))).toReal := by
  obtain ⟨-, hRI, -, -⟩ := division_matrix_identities v P J k
  have hle : cut2 b n E (G.S J) ≤ (cut2 b n E (G.S (k + J))).map (remainderMatrix (progressionRootPolynomial v P J) J (k + J)) := by
    calc cut2 b n E (G.S J)
        = ((cut2 b n E (G.S J)).map (coeffInclusionMatrix J (k + J))).map (remainderMatrix (progressionRootPolynomial v P J) J (k + J)) := by
          rw [SubmoduleModel.Sub.map_map2, hRI, SubmoduleModel.Sub.map_one2]
      _ ≤ (cut2 b n E ((G.S J).map (intMatrixCast 𝔽 (coeffInclusionMatrix J (k + J))))).map
            (remainderMatrix (progressionRootPolynomial v P J) J (k + J)) :=
          SubmoduleModel.Sub.map_mono2 _ (map_cutout_le b hE hn _ _)
      _ ≤ (cut2 b n E (G.S (k + J))).map (remainderMatrix (progressionRootPolynomial v P J) J (k + J)) :=
          SubmoduleModel.Sub.map_mono2 _ (cutout_mono b (map_coeffInclusion_le G J (k + J) (by omega)))
  have hMeasureLe : ENNReal.ofReal (s * FiniteRankModel.size2 (G.S J)) ≤
      T.rel ((cut2 b n E (G.S (k + J))).map (remainderMatrix (progressionRootPolynomial v P J) J (k + J))) (T.scale2 s (n.pow (Fin J))) := by
    rw [← rel_cutout_tensorPow_pow b hE hn hon hNLeTensorPow (G.S J) hs]
    exact AuxiliaryTheory.MeasuredSystem2.rel_mono_left _ hle _
  have hRel : T.rel ((cut2 b n E (G.S (k + J))).map (remainderMatrix (progressionRootPolynomial v P J) J (k + J)))
      (T.scale2 s (n.pow (Fin J))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := T.rel (cut2 b n E ((G.S (k + J)).map
      (intMatrixCast 𝔽 (remainderMatrix (progressionRootPolynomial v P J) J (k + J))))) (T.scale2 s (n.pow (Fin J)))) ?_ ?_
    · rw [rel_cutout_tensorPow_pow b hE hn hon hNLeTensorPow _ hs]
      exact ENNReal.ofReal_ne_top
    · exact AuxiliaryTheory.MeasuredSystem2.rel_mono_left _ (map_cutout_le b hE hn _ _) _
  calc s * (J * G.rk - G.dg) ≤ s * FiniteRankModel.size2 (G.S J) := mul_le_mul_of_nonneg_left (G.dim_lower_bound J) hs
    _ ≤ (ENNReal.ofReal (s * FiniteRankModel.size2 (G.S J))).toReal := by
        rw [ENNReal.toReal_ofReal']
        exact le_max_left _ _
    _ ≤ _ := ENNReal.toReal_mono hRel hMeasureLe

end ZeroEstimates.Field.SlopeEstimates
