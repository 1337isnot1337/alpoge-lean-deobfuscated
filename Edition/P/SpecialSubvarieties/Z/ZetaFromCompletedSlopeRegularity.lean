/- Reading edition
Shows the function obtained from the completed zeta by removing discriminant and Gamma
factors is entire and vanishes at zero, so its slope at zero is entire and equals the
function divided by s.
-/

import Mathlib
import P.SpecialSubvarieties.D.DedekindZetaAuxiliaryFunctions

namespace Deduction2

namespace PairBounds2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable (hFE : dedekindZetaFunctionalEquation) (K : Type) [Field K] [NumberField K]

theorem zetaFromCompleted_differentiable : Differentiable ℂ (zetaFromCompleted hFE K) := by
  unfold zetaFromCompleted
  have hd : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    have := NumberField.discr_ne_zero K
    exact_mod_cast (abs_pos.mpr (by exact_mod_cast this : (discr K : ℝ) ≠ 0)).ne'
  refine (((ChebyshevBounds.differentiable_completedZeta hFE K).mul ?_).mul
    (differentiable_Gammaℝ_inv.pow _)).mul (differentiable_Gammaℂ_inv.pow _)
  intro s
  exact ((differentiable_id.neg.div_const (2 : ℂ)) s).const_cpow (Or.inl hd)

theorem zetaFromCompleted_zero : zetaFromCompleted hFE K 0 = 0 := by
  unfold zetaFromCompleted
  have h1 : Gammaℝ 0 = 0 := by simp [Gammaℝ_def, Complex.Gamma_zero]
  have h2 : Gammaℂ 0 = 0 := by simp [Gammaℂ_def, Complex.Gamma_zero]
  rw [h1, h2, inv_zero]
  have hr := card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hr1 : nrRealPlaces K = 0
  · have hComplexPlacesNeZero : nrComplexPlaces K ≠ 0 := by omega
    rw [zero_pow hComplexPlacesNeZero, mul_zero]
  · rw [zero_pow hr1, mul_zero, zero_mul]

theorem zetaFromCompletedSlope_differentiable : Differentiable ℂ (zetaFromCompletedSlope hFE K) := by
  unfold zetaFromCompletedSlope
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    (zetaFromCompleted_differentiable hFE K).differentiableOn

theorem zetaFromCompletedSlope_eq_div {s : ℂ} (hs : s ≠ 0) : zetaFromCompletedSlope hFE K s = zetaFromCompleted hFE K s / s := by
  unfold zetaFromCompletedSlope
  rw [dslope_of_ne _ hs, slope_def_field, zetaFromCompleted_zero, sub_zero, sub_zero]

end PairBounds2

end Deduction2
