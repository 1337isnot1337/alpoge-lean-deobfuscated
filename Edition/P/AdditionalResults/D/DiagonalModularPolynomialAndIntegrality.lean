/- Reading edition
Constructs an integral polynomial representing the diagonal modular product and uses its
unit leading coefficient at nonsquare levels to establish integrality of fixed point
j-values.
-/

module

public import P.AdditionalResults.M.ModularPolyIntegralCoefficients
public import P.AdditionalResults.M.ModularPolyCoeffsRationalInJ
public import P.AdditionalResults.I.IntegralRationalIsInteger
public import P.AdditionalResults.U.UnboundedJInvariantAndPolynomialIdentity
public import P.AdditionalResults.D.DegreeFromQExpansionLimits
public import P.AdditionalResults.H.HeckeJDifferenceQExpansion
public import P.AdditionalResults.H.HermiteNormalFormForMatrices

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace ModularInvariant

theorem exists_int_poly_for_modular_coeff (m k : ℕ) :
    ∃ P : ℤ[X], ∀ τ,
      (modularPoly m τ).coeff k = (P.map (Int.castRingHom ℂ)).eval (jInvariant τ) := by
  obtain ⟨P₁, hint, h₁⟩ := exists_integral_coeff_poly m k
  obtain ⟨P₂, h₂⟩ := coeff_modularPoly_rational_in_j m k
  have hP : P₁ = P₂.map (algebraMap ℚ ℂ) := eq_of_eval_j_eq fun τ ↦ by rw [← h₁, h₂]
  have hl : P₁ ∈ Polynomial.lifts (Int.castRingHom ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, hz⟩ := exists_int_of_integral_rational (hint n)
      ⟨P₂.coeff n, by rw [hP, Polynomial.coeff_map]; rfl⟩
    exact ⟨z, by simp [hz]⟩
  obtain ⟨P, hMapPEq⟩ := Polynomial.mem_lifts _ |>.mp hl
  exact ⟨P, fun τ ↦ by rw [hMapPEq, h₁]⟩

def modularCoeffPoly (m k : ℕ) : ℤ[X] :=
  (exists_int_poly_for_modular_coeff m k).choose

theorem modular_coeff_eq_eval (m k : ℕ) (τ : ℍ) :
    (modularPoly m τ).coeff k =
      ((modularCoeffPoly m k).map (Int.castRingHom ℂ)).eval (jInvariant τ) :=
  (exists_int_poly_for_modular_coeff m k).choose_spec τ

def diagonalModularPoly (m : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range ((heckeReps m).card + 1), X ^ k * modularCoeffPoly m k

theorem eval_diagonalModularPoly (m : ℕ) (τ : ℍ) :
    ((diagonalModularPoly m).map (Int.castRingHom ℂ)).eval (jInvariant τ) =
      ∏ x ∈ heckeReps m, (jInvariant τ - jInvariant (heckeAct x τ)) := by
  have hDifferenceProduct : ∏ x ∈ heckeReps m, (jInvariant τ - jInvariant (heckeAct x τ)) =
      (modularPoly m τ).eval (jInvariant τ) := by
    simp [modularPoly, Polynomial.eval_prod]
  rw [hDifferenceProduct, Polynomial.eval_eq_sum_range (p := modularPoly m τ), natDegree_modularPoly]
  simp only [diagonalModularPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [modular_coeff_eq_eval, mul_comm]

theorem isUnit_leadingCoeff_of_nonsquare {m : ℕ} (hm : 0 < m) (hsq : ¬IsSquare m) :
    IsUnit (diagonalModularPoly m).leadingCoeff := by
  obtain ⟨a, c, hc, he⟩ := exists_qExpansion_prod_j_diff hm hsq
  obtain ⟨hdeg, hcoeff⟩ := natDegree_le_of_qExpansion
    (P := (diagonalModularPoly m).map (Int.castRingHom ℂ))
    (fun τ ↦ (eval_diagonalModularPoly m τ).symm) he
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hc0 : c 0 ≠ 0 := by
    intro h
    simp [h] at hc
  have hMappedDegree : ((diagonalModularPoly m).map (Int.castRingHom ℂ)).natDegree = a :=
    le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hc0))
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at hMappedDegree
  have hlc : (((diagonalModularPoly m).leadingCoeff : ℤ) : ℂ) = c 0 := by
    rw [Polynomial.leadingCoeff, hMappedDegree, ← hcoeff, Polynomial.coeff_map]
    rfl
  have h1 : |((diagonalModularPoly m).leadingCoeff : ℝ)| = 1 := by
    rw [← hc, ← hlc, Complex.norm_intCast]
  have h2 : |(diagonalModularPoly m).leadingCoeff| = 1 := by exact_mod_cast h1
  rw [Int.isUnit_iff]
  rcases abs_eq zero_le_one |>.mp h2 with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem isIntegral_j_of_nonsquare_fixed (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : ¬IsSquare A.det)
    (τ : ℍ) (hτ : (A 0 0 * τ + A 0 1 : ℂ) = τ * (A 1 0 * τ + A 1 1)) :
    IsIntegral ℤ (jInvariant τ) := by
  classical
  have hDetAFormula : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have hy : 0 < τ.im := τ.im_pos
  have hTauRe := congrArg Complex.re hτ
  have hImEq := congrArg Complex.im hτ
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul,
    sub_zero, add_zero] at hTauRe hImEq
  have hc : A 1 0 ≠ 0 := by
    intro hc0
    have hC10Zero : ((A 1 0 : ℤ) : ℝ) = 0 := by exact_mod_cast hc0
    rw [hC10Zero] at hTauRe hImEq
    have hDiagEq : ((A 0 0 : ℤ) : ℝ) = A 1 1 := by
      have : (((A 0 0 : ℤ) : ℝ) - A 1 1) * τ.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hy.ne'
    have hb : ((A 0 1 : ℤ) : ℝ) = 0 := by linear_combination hTauRe - τ.re * hDiagEq
    apply hA
    refine ⟨A 0 0, ?_⟩
    rw [hDetAFormula, hc0]
    have h1 : A 0 0 = A 1 1 := by exact_mod_cast hDiagEq
    have h2 : A 0 1 = 0 := by exact_mod_cast hb
    rw [h1, h2]
    ring
  have hcR : ((A 1 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc
  have hx : ((A 0 0 : ℤ) : ℝ) - A 1 1 = 2 * A 1 0 * τ.re := by
    have : (((A 0 0 : ℤ) : ℝ) - A 1 1 - 2 * A 1 0 * τ.re) * τ.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hy.ne'
  have h4 : 4 * ((A.det : ℤ) : ℝ) =
      (((A 0 0 : ℤ) : ℝ) + A 1 1) ^ 2 + 4 * ((A 1 0 : ℤ) : ℝ) ^ 2 * τ.im ^ 2 := by
    rw [hDetAFormula]
    push_cast
    have hb : ((A 0 1 : ℤ) : ℝ) = -(A 1 0) * (τ.re ^ 2 + τ.im ^ 2) := by
      linear_combination hTauRe - τ.re * hx
    rw [hb]
    have : ((A 0 0 : ℤ) : ℝ) = A 1 1 + 2 * A 1 0 * τ.re := by linarith
    rw [this]
    ring
  have hDetPos : 0 < A.det := by
    have : (0 : ℝ) < 4 * ((A.det : ℤ) : ℝ) := by
      rw [h4]
      have : 0 < ((A 1 0 : ℤ) : ℝ) ^ 2 * τ.im ^ 2 := by positivity
      nlinarith [sq_nonneg (((A 0 0 : ℤ) : ℝ) + A 1 1)]
    have : (0 : ℝ) < ((A.det : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  set m := A.det.toNat with hm
  have hMDet : (m : ℤ) = A.det := Int.toNat_of_nonneg hDetPos.le
  have hm0 : 0 < m := by omega
  have hsq : ¬IsSquare m := by
    rintro ⟨r, hr⟩
    apply hA
    exact ⟨r, by rw [← hMDet, hr]; push_cast; ring⟩
  obtain ⟨γ, x, hxm, hγ⟩ := exists_sl2_smul_heckeAct A hDetPos
  have hden : ((A 1 0 : ℂ) * τ + A 1 1) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, add_zero, Complex.zero_im] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hcR h
    · exact hy.ne' h
  have hfix : γ • heckeAct x τ = τ := by
    apply UpperHalfPlane.ext
    rw [hγ τ, div_eq_iff hden, hτ]
  have hJEqHecke : jInvariant τ = jInvariant (heckeAct x τ) := by
    calc jInvariant τ = jInvariant (γ • heckeAct x τ) := by rw [hfix]
      _ = jInvariant (heckeAct x τ) := jInvariant_smul γ _
  have hModPolyRoot : ((diagonalModularPoly m).map (Int.castRingHom ℂ)).eval (jInvariant τ) = 0 := by
    rw [eval_diagonalModularPoly]
    exact Finset.prod_eq_zero hxm (by rw [hJEqHecke, sub_self])
  obtain ⟨u, hu⟩ := isUnit_leadingCoeff_of_nonsquare hm0 hsq
  refine ⟨Polynomial.C (↑u⁻¹ : ℤ) * diagonalModularPoly m, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; simp)
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.eval_map, algebraMap_int_eq, hModPolyRoot,
      mul_zero]

end ModularInvariant
