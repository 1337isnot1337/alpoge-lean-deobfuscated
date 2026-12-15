/- Reading edition
Proves a linearly independent matrix with bounded-height entries has a square submatrix
with a bounded-height inverse, and that boundedly many bounded elements share a positive
integer denominator with logarithmically controlled size.
-/

module
public import P.Arithmetic.S.ScaledHeightSizesAndPolynomialLifts
public import P.Arithmetic.B.BoundedMinorInversesAndDenominators

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain StatementData
open ArithmeticCore.V.Vojta

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {G : ℕ → ℕ} {i b : ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ}

theorem exists_bounded_left_inverse (hG : Good G) {ι : Type} [Finite ι] {m : ℕ} {A : Matrix ι (Fin m) F}
    (hm : m ≤ G^[i] b) (hA : LinearIndependent F A.col) (hsize : ∀ e a, (scaledHeightSize F J).size (A e a) ≤ G^[i] b) :
    ∃ (I : Fin m → ι) (M : Matrix (Fin m) (Fin m) F), M * A.submatrix I id = 1 ∧
      ∀ a c, (scaledHeightSize F J).size (M a c) ≤ G^[i + 5] b := by
  classical
  obtain ⟨I, hI⟩ := exists_submatrix_det_ne_zero_of_col_indep A hA
  set B := A.submatrix I id
  have hDetUnit : IsUnit B.det := isUnit_iff_ne_zero.2 hI
  have hcard : Nat.card (Fin m) ≤ G^[i] b := hG.natCard_fin_le_iterate hm
  have hB : ∀ k l, (scaledHeightSize F J).size (B k l) ≤ G^[i] b := fun k l => hsize _ _
  refine ⟨I, B⁻¹, B.nonsing_inv_mul hDetUnit, fun a c => ?_⟩
  have hM : B⁻¹ a c = B.adjugate a c / B.det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hM]
  refine (scaled_height_size_div_le _ _).trans (hG.up (hG.val_add_le ?_ ?_) (show i + 3 + 1 ≤ i + 5 by omega))
  · exact (scaledHeightSize F J).size_adjugate_entry_le_iterate hG hcard hB a c
  · exact (scaledHeightSize F J).size_det_le_iterate hG hcard hB

theorem exists_bounded_common_denominator3 (hG : Good G) {α : Type} [Finite α] (y : α → F) (hd : finrank ℚ F ≤ G^[i] b)
    (hα : Nat.card α ≤ G^[i] b) (hy : ∀ a, (scaledHeightSize F J).size (y a) ≤ G^[i] b) :
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ (G^[i + 5] b : ℕ) * max 1 J ∧
      (∀ (l : HeightOneSpectrum (𝓞 F)) a, l.valuation F (N * y a) ≤ 1) ∧
      ∀ (v : InfinitePlace F) a, v (y a) ≤ N := by
  classical
  let := Fintype.ofFinite α
  have hs : (1 : ℝ) ≤ max 1 J := le_max_left _ _
  have hH : (0 : ℝ) ≤ (G^[i] b : ℕ) * max 1 J := by positivity
  obtain ⟨N, hN, hDenom, hScaled, hinf⟩ :=
    exists_bounded_common_denominator2 y hH fun a => scaled_height_size_le_iff.mp (hy a)
  refine ⟨N, hN, hDenom.trans ?_, hScaled, hinf⟩
  have hc : Fintype.card α + 1 ≤ G^[i + 1] b := hG.add_one_le_iterate_succ (by rwa [← Nat.card_eq_fintype_card])
  have h1 : finrank ℚ F * (Fintype.card α + 1) ≤ G^[i + 2] b := hG.val_prod_le_add (hG.up hd (by omega)) hc
  have h2 : finrank ℚ F * (Fintype.card α + 1) * G^[i] b ≤ G^[i + 3] b :=
    hG.val_prod_le_add h1 (hG.up le_rfl (by omega))
  have hK : ((finrank ℚ F * (Fintype.card α + 1) * G^[i] b + 1 : ℕ) : ℝ) ≤ (G^[i + 5] b : ℕ) := by
    exact_mod_cast hG.up (hG.add_one_le_iterate_succ h2) (by omega)
  push_cast at hK
  calc _ ≤ ((finrank ℚ F : ℝ) * (Fintype.card α + 1) * (G^[i] b : ℕ) + 1) * max 1 J := by nlinarith
    _ ≤ (G^[i + 5] b : ℕ) * max 1 J := mul_le_mul_of_nonneg_right hK (by linarith)

end ArithmeticCore.FrobeniusProjectiveFiltration
