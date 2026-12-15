/- Reading edition
Establishes nonnegativity of the normalized valuation sum and discriminant term and
represents every number field element as a quotient of algebraic integers.
-/

module
public import P.Arithmetic.N.NumberFieldPolynomialRadicalStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial NumberField IsDedekindDomain

namespace NumberFieldBasicFacts

variable {F : Type} [Field F] [NumberField F]

theorem log_absNorm_nonneg5 (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) := by
  apply Real.log_nonneg
  have h : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem polynomial_log_radical_nonneg (g : (𝓞 F)[X]) (x : F) : 0 ≤ polynomialLogRadical g x :=
  div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => log_absNorm_nonneg5 v) (Nat.cast_nonneg _)

theorem logDiscriminant_nonneg : 0 ≤ ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant F := by
  unfold ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact add_nonneg zero_le_one (Real.log_nonneg h)

theorem exists_eq_div_ringOfIntegers (x : F) : ∃ a b : 𝓞 F, b ≠ 0 ∧ x = (a : F) / b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

end NumberFieldBasicFacts

theorem number_field_basic_facts : NumberFieldBasicFacts := fun _ _ _ =>
  ⟨NumberFieldBasicFacts.polynomial_log_radical_nonneg, NumberFieldBasicFacts.logDiscriminant_nonneg, NumberFieldBasicFacts.exists_eq_div_ringOfIntegers⟩

end ArithmeticCore.PolynomialValues2
