/- Reading edition
Defines the upper half-plane point (τ+i)/h and shows it is compatible with SL2(ℤ) actions
whenever the corresponding upper triangular matrices intertwine two modular matrices.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def heckeTranslate (h i : ℕ) (τ : ℍ) : ℍ := ofComplex (((τ : ℂ) + i) / h)

theorem coe_heckeTranslate {h : ℕ} (hh : 0 < h) (i : ℕ) (τ : ℍ) :
    (heckeTranslate h i τ : ℂ) = ((τ : ℂ) + i) / h := by
  have hMapAux4 : 0 < (((τ : ℂ) + i) / h).im := by
    have hh' : (0 : ℝ) < h := by exact_mod_cast hh
    simp only [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero, coe_im]
    exact div_pos τ.im_pos hh'
  simp [heckeTranslate, ofComplex_apply_of_im_pos hMapAux4]

theorem heckeTranslate_smul {h i j : ℕ} (hh : 0 < h) {γ δ : SL(2, ℤ)}
    (hm : !![1, (i : ℤ); 0, (h : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, (j : ℤ); 0, (h : ℤ)]) (τ : ℍ) :
    heckeTranslate h i (γ • τ) = δ • heckeTranslate h j τ := by
  have hTopLeft := congrFun (congrFun hm 0) 0
  have hEntry01 := congrFun (congrFun hm 0) 1
  have hEntry2 := congrFun (congrFun hm 1) 0
  have hPowEq := congrFun (congrFun hm 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hTopLeft hEntry01 hEntry2 hPowEq
  have hD : ((γ 1 0 : ℂ) * τ + γ 1 1) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
    simpa [UpperHalfPlane.denom] using this
  apply UpperHalfPlane.ext
  rw [coe_heckeTranslate hh, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_heckeTranslate hh]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  have hH3 : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hDeltaBottomRight : δ 1 1 = γ 1 1 - j * γ 1 0 := by
    apply mul_left_cancel₀ hH3
    linear_combination -hPowEq + (j : ℤ) * hEntry2
  have hTopLeftEq3 : ((δ 0 0 : ℤ) : ℂ) = γ 0 0 + i * γ 1 0 := by exact_mod_cast hTopLeft.symm
  have hQPowBound2 : ((δ 1 0 : ℤ) : ℂ) = h * γ 1 0 := by exact_mod_cast hEntry2.symm
  have constant_statement_holds : ((δ 1 1 : ℤ) : ℂ) = γ 1 1 - j * γ 1 0 := by exact_mod_cast hDeltaBottomRight
  have hDiffZeroOne : (h : ℂ) * (δ 0 1 : ℤ) = γ 0 1 + i * γ 1 1 - (γ 0 0 + i * γ 1 0) * j := by
    rw [← hTopLeft] at hEntry01
    exact_mod_cast (by linear_combination -hEntry01 : (h : ℤ) * δ 0 1 = γ 0 1 + i * γ 1 1 - (γ 0 0 + i * γ 1 0) * j)
  have hE : ((δ 1 0 : ℤ) : ℂ) * (((τ : ℂ) + j) / h) + (δ 1 1 : ℤ) = (γ 1 0 : ℂ) * τ + γ 1 1 := by
    rw [hQPowBound2, constant_statement_holds]
    field_simp
    ring
  rw [hE, hTopLeftEq3]
  have hD' : (τ : ℂ) * γ 1 0 + γ 1 1 ≠ 0 := by rwa [mul_comm]
  field_simp
  rw [hDiffZeroOne]
  field_simp
  ring

end ArithmeticResults
