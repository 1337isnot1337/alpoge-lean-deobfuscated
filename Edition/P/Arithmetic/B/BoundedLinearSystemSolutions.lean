/- Reading edition
Shows solutions of linear systems with bounded-size entries have bounded size when columns
are independent, and that any solvable such system admits a bounded-size solution.
-/

module
public import P.Arithmetic.S.ScaledHeightSizesAndPolynomialLifts
public import P.Arithmetic.B.BoundedCoordinatesInSelectedBases
import all P.Arithmetic.H.HeightControlledMatrixSolutions

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField Matrix

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : Good G) {i b : ℕ}
  {m n : Type*} [Finite m] [Fintype n]
include hG

theorem solution_size_le_of_independent {A : Matrix m n F} {v : m → F} {c : n → F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (scaledHeightSize F J).size (A k l) ≤ G^[i] b) (hWitness : ∀ k, (scaledHeightSize F J).size (v k) ≤ G^[i] b)
    (hli : LinearIndependent F A.col) (h : A *ᵥ c = v) (l : n) : (scaledHeightSize F J).size (c l) ≤ G^[i + 5] b := by
  classical
  obtain ⟨I, hI⟩ := exists_submatrix_det_ne_zero_of_col_indep A hli
  have hM : ∀ k l, (scaledHeightSize F J).size ((A.submatrix I id) k l) ≤ G^[i] b := fun k l => hA (I k) l
  have hMulVec : A.submatrix I id *ᵥ c = v ∘ I := by
    funext k
    simpa [Matrix.mulVec, dotProduct] using congr_fun h (I k)
  have hCramer : (A.submatrix I id).cramer (v ∘ I) = (A.submatrix I id).det • c := by
    rw [← hMulVec, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hCoeffFormula : c l = (A.submatrix I id).cramer (v ∘ I) l / (A.submatrix I id).det := by
    rw [hCramer, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hI]
  have h₁ := (scaledHeightSize F J).size_cramer_entry_le_iterate hG hn hM (fun k => hWitness (I k)) l
  have h₂ := (scaledHeightSize F J).size_det_le_iterate hG hn hM
  rw [hCoeffFormula]
  exact hG.up ((scaled_height_size_div_le _ _).trans (hG.val_add_le h₁ h₂)) (by omega)

theorem exists_bounded_solution {A : Matrix m n F} {v : m → F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (scaledHeightSize F J).size (A k l) ≤ G^[i] b) (hWitness : ∀ k, (scaledHeightSize F J).size (v k) ≤ G^[i] b)
    (h : ∃ c, A *ᵥ c = v) : ∃ c : n → F, (∀ l, (scaledHeightSize F J).size (c l) ≤ G^[i + 5] b) ∧ A *ᵥ c = v := by
  classical
  obtain ⟨c₀, hc₀⟩ := h
  obtain ⟨t, hli, hcols⟩ := exists_independent_spanning_columns A
  obtain ⟨y, hy⟩ := exists_solution_of_columns_in_range hcols hc₀
  have ht : Nat.card t ≤ G^[i] b := by
    refine le_trans ?_ hn
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_univ t
  have hy' := solution_size_le_of_independent hG ht (fun k l => hA k l) hWitness hli hy
  refine ⟨extendByZero9 t y, fun l => ?_, by rw [mul_vec_extend_zero, hy]⟩
  by_cases hl : l ∈ t
  · simpa [extendByZero9, hl] using hy' ⟨l, hl⟩
  · simp only [extendByZero9, hl, dite_false]
    exact (scaledHeightSize F J).size_zero_le_iterate hG (i := i + 5) (b := b)

end ArithmeticCore.FrobeniusProjectiveFiltration
