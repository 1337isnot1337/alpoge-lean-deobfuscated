import RationalAbc.LocalEstimate.TranslationWeights
import RationalAbc.Membership.Evaluation

/-!
# Derivatives of translated Witt polynomials

Original mathematics: Alpöge–Anonymous–Claude, project 11, P.M44118
and P.M28137. Translation commutes with the Witt derivative; the
support degree identity then gives the original strict-weight estimate.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedPoint RationalAbcReading.Certificates
open RationalAbcReading.Membership

open RationalAbcReading.LocalEstimate (weightAbove translateWitt translatedWeightAbove
  mem_weightAbove_iff mul_mem_weightAbove mem_translatedWeightAbove_iff_vanish
  translate_zero translate_add support_translate eval_translate)

noncomputable section
namespace RationalAbcReading.Elimination

section Derivatives
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M44118 · lines 272–275
theorem translate_derivative (y : WittFamily p ι K) (I : WittMultiIndex dep)
    (Q : WittCoordinatePolynomial K dep) :
    translateWitt dep K y (wittDerivative p K I Q) =
      wittDerivative p K I (translateWitt dep K y Q) := by
  rw [wittDerivative_eq_coeff I (translateWitt dep K y Q), expandAtSum,
    eval_translate, translateWitt, ← evalWitt_derivative,
    mapFamily_add, mapFamily_comp, add_assoc]
  rfl

-- Project 11 · P.M28137 · lines 55–58
theorem indexWeight_mono {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l)
    (a : WittMultiIndex dep) : indexWeight p ω a ≤ indexWeight p ω' a := by
  rw [indexWeight_sum_support, indexWeight_sum_support]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (coordWeight_pos v).le)
      (Nat.cast_nonneg _)

variable [Fintype ι] [DecidableEq ι] {ω : ι → ℝ}

-- Project 11 · P.M28137 · lines 209–214
theorem derivative_vanishingAt {Q : WittCoordinatePolynomial K dep}
    {y : WittFamily p ι K} {γ : ℝ} (I : WittMultiIndex dep)
    (h : Q ∈ translatedWeightAbove dep K y ω γ) :
    wittDerivative p K I Q ∈ translatedWeightAbove dep K y ω (γ - indexWeight p ω I) := by
  rw [LocalEstimate.mem_translatedWeightAbove_iff, translate_derivative]
  refine mem_weightAbove_iff.2 fun a ha => ?_
  obtain ⟨b, hb, e⟩ := weight_of_derivative_term ha ω
  linarith [mem_weightAbove_iff.1 (LocalEstimate.mem_translatedWeightAbove_iff.1 h) b hb]

end Derivatives

end RationalAbcReading.Elimination
