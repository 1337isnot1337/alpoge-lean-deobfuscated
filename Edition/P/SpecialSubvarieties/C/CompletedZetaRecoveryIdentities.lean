/- Reading edition
Shows the slope function equals (s − 1)ζ_K(s) for Re s > 1 and that, for Re s > 0, zeros
of the recovered function coincide with zeros of the completed zeta function.
-/

import Mathlib
import P.SpecialSubvarieties.D.DedekindZetaAuxiliaryFunctions
import P.SpecialSubvarieties.Z.ZetaFromCompletedSlopeRegularity

namespace Deduction2

namespace PairBounds2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable (hFE : dedekindZetaFunctionalEquation) (K : Type) [Field K] [NumberField K]

private lemma gammaC_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Gamma_ne_zero_of_re_pos hs)
  have h : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [cpow_def_of_ne_zero h]
  exact exp_ne_zero _

private lemma abs_discr_cpow_ne_zero (K : Type) [Field K] [NumberField K] (w : ℂ) :
    ((|(discr K : ℝ)| : ℝ) : ℂ) ^ w ≠ 0 := by
  have hc : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero, abs_ne_zero]
    exact_mod_cast discr_ne_zero K
  rw [cpow_def_of_ne_zero hc]
  exact exp_ne_zero _

theorem zetaFromCompletedSlope_eq_residue_zeta {s : ℂ} (hs : 1 < s.re) :
    zetaFromCompletedSlope hFE K s = (s - 1) * dedekindZeta K s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs
    linarith
  have hpos : 0 < s.re := by linarith
  have g1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hpos
  have g2 : Gammaℂ s ≠ 0 := gammaC_ne_zero_of_re_pos hpos
  have c1 := abs_discr_cpow_ne_zero K (s / 2)
  have hGammaRealPowNe : Gammaℝ s ^ nrRealPlaces K ≠ 0 := pow_ne_zero _ g1
  have hGammaPowNe : Gammaℂ s ^ nrComplexPlaces K ≠ 0 := pow_ne_zero _ g2
  rw [zetaFromCompletedSlope_eq_div hFE K hs0, zetaFromCompleted, ChebyshevBounds.completedZeta_eq_of_one_lt_re hFE K hs, inv_pow, inv_pow,
    neg_div, cpow_neg]
  field_simp

theorem zetaFromCompleted_eq_zero_iff {s : ℂ} (hs : 0 < s.re) :
    zetaFromCompleted hFE K s = 0 ↔ ChebyshevBounds.dedekindZetaWitness hFE K s = 0 := by
  have g1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have g2 : Gammaℂ s ≠ 0 := gammaC_ne_zero_of_re_pos hs
  have c1 := abs_discr_cpow_ne_zero K (-s / 2)
  rw [zetaFromCompleted]
  simp only [mul_eq_zero, pow_eq_zero_iff', inv_eq_zero, g1, g2, c1, false_and, or_false]

end PairBounds2

end Deduction2
