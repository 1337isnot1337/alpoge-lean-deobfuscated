/- Reading edition
Proves integer vectors have bounded models preserving all additive relations among
coordinates, and semisimple grading elements can be replaced by ones with bounded integer
eigenvalues and the same kernel.
-/

import P.PureShimura.I.IntegralSemisimpleAdjointEigenvalues
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.S.SmallIntegerModelsOfAdditiveRelations
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Polynomial PureShimura2.L
section
variable {n : ℕ} {Lt : LieLattice2 n} {F : Type} [Field F] [CharZero F] {h : Vec2 n F}
theorem exists_small_additive_model (n : ℕ) : PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition n) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c : ℕ) => ∀ w : Fin n → ℤ, ∃ w' : Fin n → ℤ, (∀ a, |w' a| ≤ c) ∧ ∀ a b d, w a + w b = w d ↔ w' a + w' b = w' d :=
  ⟨8 ^ 4 ^ n, PureShimuraBounds2.Params.exists_bounded_additive_model n⟩
theorem exists_small_eigenvalue_grading (n : ℕ) : PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition n) (PureShimuraBounds2.Y.affineLineGrading 2) PureShimuraBounds2.Y.Condition fun (c : ℕ) => ∀ (Lt : LieLattice2 n) (F : Type) [Field F] [CharZero F] h, (killingMatrix2 Lt ℚ).det ≠ 0 → HasIntegralSplitAdjoint Lt h → ∃ h', HasIntegralSplitAdjoint Lt h' ∧
    (∀ (i : ℤ) x, x ≠ 0 → ad Lt F h' *ᵥ x = (i : F) • x → |i| ≤ c) ∧ ∀ x, ad Lt F h *ᵥ x = 0 ↔ ad Lt F h' *ᵥ x = 0 := by
  obtain ⟨c, hc⟩ := exists_small_additive_model n
  refine ⟨c, fun Lt F _ _ h u z => ?_⟩
  obtain ⟨P, w, hMem, e⟩ := z.x_transcendence_basis_of_generators
  obtain ⟨w', b, k⟩ := hc w
  obtain ⟨δ, e1⟩ : ∃ δ, δ * P = P * diagonal fun a => (w' a : F) := ⟨_ * P⁻¹, by rw [Matrix.mul_assoc, (mul_inv_and_inv_mul hMem).2, Matrix.mul_one]⟩
  have e2 : ∀ a, δ *ᵥ P.col a = (w' a : F) • P.col a := fun a => funext fun i =>
    (congrFun (congrFun e1 i) a).trans (by rw [mul_diagonal, mul_comm]; rfl)
  have hAdSmulCol : ∀ a, ad Lt F (δ *ᵥ P.col a) = δ * ad Lt F (P.col a) - ad Lt F (P.col a) * δ := fun a => eq_of_mulVec_cols_eq hMem fun a' => by
    have := (mulVec_eq_smul_iff_weights hMem e1 (w' a + w' a') _).2 fun d m => ((k a a' d).1 ((mulVec_eq_smul_iff_weights hMem (mul_eq_mul_diagonal_of_eigencols e) (w a + w a')
      (ad Lt F (P.col a) *ᵥ P.col a')).1 (by
        rw [L.base_scale_input, e, e, ad_smul, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]) d m).symm).symm
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, this, e2, e2, ad_smul, smul_mulVec, mulVec_smul, Int.cast_add, add_smul,
      add_sub_cancel_right]
  obtain ⟨h', rfl⟩ := FiniteGrowthAlgebra.evalSup.tripleUltrafilter (L := Lt) (det_killingMatrix_ne_zero_of_rat u) (δ := δ) fun x => by
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 hMem x
    rw [show P *ᵥ x = ∑ a, x a • P.col a from funext fun i => by simp [mulVec, dotProduct, mul_comm]]
    simp only [mulVec_sum, mulVec_smul, ad_sum, ad_smul, hAdSmulCol, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      Finset.sum_sub_distrib]
  refine ⟨h', ⟨Finset.univ.image w', eq_of_mulVec_cols_eq hMem fun a => ?_⟩, fun i x x0 a => ?_, fun x => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_image_of_mem w' (Finset.mem_univ a)), map_mul, ← mulVec_mulVec, aeval_X_sub_C_mulVec, e2, sub_self,
      mulVec_zero, zero_mulVec]
  · obtain ⟨d, m⟩ := Function.ne_iff.1 (show P⁻¹ *ᵥ x ≠ 0 from fun f => x0 (by
      rw [← one_mulVec x, ← (mul_inv_and_inv_mul hMem).1, ← mulVec_mulVec, f, mulVec_zero]))
    exact (mulVec_eq_smul_iff_weights hMem e1 i x).1 a d m ▸ b d
  · have t1 := mulVec_eq_smul_iff_weights hMem (mul_eq_mul_diagonal_of_eigencols e) 0 x
    have t2 := mulVec_eq_smul_iff_weights hMem e1 0 x
    rw [Int.cast_zero, zero_smul] at t1 t2
    rw [t1, t2]
    exact forall₂_congr fun a _ => by have := k a a a; omega
end
section
variable {n l : ℕ} [hl : Fact l.Prime] {Lt : LieLattice2 n} {h : Vec2 n ℚ_[l]}
variable {e : Fin n → ℤ} {v : Vec2 n ℚ_[l]} {κ κ' : SquareMatrix n ℚ_[l]}
end
end PureShimura2.LatticeModel
