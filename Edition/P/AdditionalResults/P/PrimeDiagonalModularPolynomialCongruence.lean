/- Reading edition
Uses the leading term and cyclotomic divisibility of modular product expansions to
establish degree 2ℓ, leading coefficient −1, and reduction modulo ℓ equal to −(X^ℓ − X)².
-/

module

public import P.AdditionalResults.D.DiagonalModularPolynomialAndIntegrality
public import P.AdditionalResults.L.LeadingTermOfPrimeModularProduct
public import P.AdditionalResults.P.PrimeModularProductCyclotomicExpansion
public import P.AdditionalResults.I.IntegerDivisibilityFromCyclotomicIdeal
public import P.AdditionalResults.I.InvariantPolynomialsInJ
public import P.AdditionalResults.T.TranslationInvariantQExpansionDescent

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace ModularInvariant

variable {l : ℕ}

theorem natDegree_diagonalModularPoly_prime (hl : l.Prime) :
    (diagonalModularPoly l).natDegree = 2 * l := by
  obtain ⟨c, hc, he⟩ := exists_prime_product_qExpansion hl
  obtain ⟨hdeg, hcoeff⟩ := natDegree_le_of_qExpansion
    (P := (diagonalModularPoly l).map (Int.castRingHom ℂ))
    (fun τ ↦ (eval_diagonalModularPoly l τ).symm) he
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [← Polynomial.natDegree_map_eq_of_injective hinj]
  exact le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff, hc]; norm_num))

theorem leadingCoeff_diagonalModularPoly_prime (hl : l.Prime) :
    (diagonalModularPoly l).leadingCoeff = -1 := by
  obtain ⟨c, hc, he⟩ := exists_prime_product_qExpansion hl
  obtain ⟨-, hcoeff⟩ := natDegree_le_of_qExpansion
    (P := (diagonalModularPoly l).map (Int.castRingHom ℂ))
    (fun τ ↦ (eval_diagonalModularPoly l τ).symm) he
  rw [Polynomial.leadingCoeff, natDegree_diagonalModularPoly_prime hl]
  rw [Polynomial.coeff_map, hc] at hcoeff
  exact Int.cast_injective (α := ℂ) (by simpa using hcoeff)

theorem diagonalModularPoly_mod_prime (hl : l.Prime) :
    (diagonalModularPoly l).map (Int.castRingHom (ZMod l)) = -(X ^ l - X) ^ 2 := by
  classical
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ζ, hζ, c, hc, he⟩ := exists_corrected_product_expansion hl
  set E : ℤ[X] := diagonalModularPoly l + (X ^ l - X) ^ 2 with hE
  have hg : ∀ τ : ℍ, (∏ x ∈ heckeReps l, (jInvariant τ - jInvariant (heckeAct x τ))) +
      (jInvariant τ ^ l - jInvariant τ) ^ 2 = (E.map (Int.castRingHom ℂ)).eval (jInvariant τ) := by
    intro τ
    rw [← eval_diagonalModularPoly]
    simp [hE]
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      (fun τ ↦ (∏ x ∈ heckeReps l, (jInvariant τ - jInvariant (heckeAct x τ))) +
        (jInvariant τ ^ l - jInvariant τ) ^ 2) (γ • τ) =
      (fun τ ↦ (∏ x ∈ heckeReps l, (jInvariant τ - jInvariant (heckeAct x τ))) +
        (jInvariant τ ^ l - jInvariant τ) ^ 2) τ := by
    intro γ τ
    dsimp only
    rw [hg, hg, jInvariant_smul]
  have hd := ModularForm.HasQExpansionWithPole.level_one_of_translation_invariant2 hl.pos (fun τ ↦ hinv _ τ) he
  obtain ⟨P, -, hIntegrable2, hP⟩ := exists_polynomial_in_j_of_invariant (Ideal.span {1 - ζ}) one_pos hinv
    (fun n ↦ hc _) hd
  have hDetermined2 : P.map (algebraMap (integralClosure ℤ ℂ) ℂ) = E.map (Int.castRingHom ℂ) :=
    eq_of_eval_j_eq fun τ ↦ by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, ← hP, hg]
  have hdvd : ∀ n, (l : ℤ) ∣ E.coeff n := by
    intro n
    apply prime_dvd_of_mem_span_one_sub_zeta hl hζ
    have h1 := congrArg (fun Q : ℂ[X] ↦ Q.coeff n) hDetermined2
    simp only [Polynomial.coeff_map] at h1
    have h2 : ((E.coeff n : ℤ) : integralClosure ℤ ℂ) = P.coeff n := by
      apply Subtype.ext
      simpa using h1.symm
    rw [h2]
    exact hIntegrable2 n
  have hZeroTerm : E.map (Int.castRingHom (ZMod l)) = 0 := by
    ext n
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdvd n)
  have hsum : (diagonalModularPoly l).map (Int.castRingHom (ZMod l)) + (X ^ l - X) ^ 2 = 0 := by
    simpa [hE, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X]
      using hZeroTerm
  exact eq_neg_of_add_eq_zero_left hsum

end ModularInvariant
