/- Reading edition
Defines substitutions by two shifted linear forms with distinct slopes, verifies their
inverse identities and establishes compatibility with translations, variable exchange and
coefficient maps.
-/

module
public import P.Arithmetic.B.BinaryPolynomialTranslationCoefficients

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
namespace ConjugateFactorReduction
open MvPolynomial

variable {K : Type*} [Field K]

def affineFactorSubstitution (α α' b b' : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 0 - C α * X 1 - C b, X 0 - C α' * X 1 - C b']

def inverseAffineFactorSubstitution (α α' b b' : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![C (α' - α)⁻¹ * (C α' * (X 0 + C b) - C α * (X 1 + C b')),
    C (α' - α)⁻¹ * (X 0 + C b - (X 1 + C b'))]

theorem factor_substitution_apply_inverse {α α' : K} (h : α ≠ α') (b b' : K) (G : MvPolynomial (Fin 2) K) :
    affineFactorSubstitution α α' b b' (inverseAffineFactorSubstitution α α' b b' G) = G := by
  have hinv : C (α' - α)⁻¹ * (C α' - C α : MvPolynomial (Fin 2) K) = 1 := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), C_1]
  have key : (affineFactorSubstitution α α' b b').comp (inverseAffineFactorSubstitution α α' b b') = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [affineFactorSubstitution, inverseAffineFactorSubstitution]
      linear_combination X 0 * hinv
    · simp [affineFactorSubstitution, inverseAffineFactorSubstitution]
      linear_combination X 1 * hinv
  exact congrArg (fun φ => φ G) key

theorem inverse_factor_substitution_apply {α α' : K} (h : α ≠ α') (b b' : K) (G : MvPolynomial (Fin 2) K) :
    inverseAffineFactorSubstitution α α' b b' (affineFactorSubstitution α α' b b' G) = G := by
  have hinv : C (α' - α)⁻¹ * (C α' - C α : MvPolynomial (Fin 2) K) = 1 := by
    rw [← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), C_1]
  have key : (inverseAffineFactorSubstitution α α' b b').comp (affineFactorSubstitution α α' b b') = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [affineFactorSubstitution, inverseAffineFactorSubstitution]
      linear_combination (X 0 + C b) * hinv
    · simp [affineFactorSubstitution, inverseAffineFactorSubstitution]
      linear_combination (X 1 + C b') * hinv
  exact congrArg (fun φ => φ G) key

theorem factor_substitution_shift (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    affineFactorSubstitution α α' b b' (shift b b' G) = affineFactorSubstitution α α' 0 0 G := by
  have key : (affineFactorSubstitution α α' b b').comp (shift b b') = affineFactorSubstitution α α' 0 0 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [affineFactorSubstitution, shift]
  exact congrArg (fun φ => φ G) key

theorem factor_substitution_swap (α α' b b' : K) (G : MvPolynomial (Fin 2) K) :
    affineFactorSubstitution α α' b b' (rename (Equiv.swap 0 1) G) = affineFactorSubstitution α' α b' b G := by
  simp only [affineFactorSubstitution, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

theorem map_factor_substitution {L : Type*} [Field L] (φ : K →+* L) (α α' b b' : K)
    (G : MvPolynomial (Fin 2) K) :
    map φ (affineFactorSubstitution α α' b b' G) = affineFactorSubstitution (φ α) (φ α') (φ b) (φ b') (map φ G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [affineFactorSubstitution]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, map_X]
    congr 1
    fin_cases i <;> simp [affineFactorSubstitution]

end ConjugateFactorReduction
end ArithmeticCore.Deduction2.BinaryValues2
