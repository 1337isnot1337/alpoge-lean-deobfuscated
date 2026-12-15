/- Reading edition
Builds an invertible matrix mapping the standard projective triple to three distinct
preperiodic points and uses its inverse to normalize the map.
-/

module
public import P.Arithmetic.C.ConjugationInvariance

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open Matrix

namespace ThreePointNormalizationReduction

variable {F : Type} [Field F]

def normalizationMatrix2 (a b c : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F :=
  !![wedge3 a b * c 0, wedge3 b c * a 0; wedge3 a b * c 1, wedge3 b c * a 1]

theorem det_normalizationMatrix (a b c : Fin 2 → F) :
    (normalizationMatrix2 a b c).det = -(wedge3 a b * wedge3 b c * wedge3 a c) := by
  simp only [normalizationMatrix2, Matrix.det_fin_two_of, wedge3]
  ring

theorem selectedColumnMatrix_mulVec_infty (a b c : Fin 2 → F) :
    normalizationMatrix2 a b c *ᵥ ![1, 0] = wedge3 a b • c := by
  ext i
  fin_cases i <;> simp [normalizationMatrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem selectedColumnMatrix_mulVec_zero (a b c : Fin 2 → F) :
    normalizationMatrix2 a b c *ᵥ ![0, 1] = wedge3 b c • a := by
  ext i
  fin_cases i <;> simp [normalizationMatrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem selectedColumnMatrix_mulVec_one (a b c : Fin 2 → F) :
    normalizationMatrix2 a b c *ᵥ ![1, 1] = wedge3 a c • b := by
  ext i
  fin_cases i <;> simp [normalizationMatrix2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, wedge3] <;> ring

theorem inv_mulVec_mulVec (P : GL (Fin 2) F) (v : Fin 2 → F) :
    ((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ ((P : Matrix (Fin 2) (Fin 2) F) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

end ThreePointNormalizationReduction

open ThreePointNormalizationReduction in
theorem three_point_normalization_reduction : ThreePointNormalizationReduction := by
  intro hGaloisCompat hProdWeight2 hMulClosure F _ δ f a b c ha hb hc hab hac hbc
  have hDetAux4 : (normalizationMatrix2 a b c).det ≠ 0 := by
    rw [det_normalizationMatrix]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hab hbc) hac)
  set P : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero (normalizationMatrix2 a b c) hDetAux4
  have hMatEq : (P : Matrix (Fin 2) (Fin 2) F) = normalizationMatrix2 a b c := rfl
  obtain ⟨g, hg⟩ := hGaloisCompat F δ f P⁻¹
  have key : ∀ (v x : Fin 2 → F) (s : F), s ≠ 0 → normalizationMatrix2 a b c *ᵥ v = s • x → f.isPreperiodic x →
      g.isPreperiodic v := by
    intro v x s hs hWitness hx
    have h := (hProdWeight2 F δ f g P⁻¹ hg (s • x)).2 ((hMulClosure F δ f s x hs).2 hx)
    rwa [← hWitness, ← hMatEq, inv_mulVec_mulVec] at h
  exact ⟨g, P⁻¹, hg, key _ a _ hbc (selectedColumnMatrix_mulVec_zero a b c) ha,
    key _ b _ hac (selectedColumnMatrix_mulVec_one a b c) hb, key _ c _ hab (selectedColumnMatrix_mulVec_infty a b c) hc⟩

end ArithmeticCore.UniformDegreeBound2
