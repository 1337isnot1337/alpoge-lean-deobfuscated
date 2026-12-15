/- Reading edition
Combines the completed Dedekind zeta functional equation with the assumed field criterion
at one half to establish the internal extended Riemann hypothesis.
-/

import Mathlib
import P.SpecialSubvarieties.D.DedekindZetaAuxiliaryFunctions
import P.SpecialSubvarieties.Z.ZetaFromCompletedSlopeRegularity
import P.SpecialSubvarieties.C.CompletedZetaRecoveryIdentities
import P.SpecialSubvarieties.A.AnalyticContinuationUniqueness
import P.ZeroEstimates.Z.ZeroFreeRegionsForDedekindZeta

namespace Deduction2

namespace PairBounds2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem internal_erh_of_field_criterion (hFE : dedekindZetaFunctionalEquation) (h : ZeroEstimates.dedekindZeroFreeRightOfHalf) : internalERH := by
  intro K _ _
  obtain ⟨W, hWDifferentiableOn, hWAgreement, hWNonzero⟩ := h K
  have hAnalyticOn := zetaFromCompletedSlope_differentiable hFE K
  have hA : ∀ w : ℂ, 1 / 2 < w.re → zetaFromCompletedSlope hFE K w ≠ 0 := by
    intro w hw
    have hEqW : zetaFromCompletedSlope hFE K w = W w :=
      eq_on_halfplane_of_eq_right_halfplane (σ := 1 / 2) hAnalyticOn.differentiableOn hWDifferentiableOn
        (fun s hs => by rw [zetaFromCompletedSlope_eq_residue_zeta hFE K hs, hWAgreement s hs]) hw
    rw [hEqW]
    exact hWNonzero w hw
  have hB : ∀ w : ℂ, 0 < w.re → (zetaFromCompletedSlope hFE K w = 0 ↔ ChebyshevBounds.dedekindZetaWitness hFE K w = 0) := by
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hw
      exact lt_irrefl _ hw
    rw [zetaFromCompletedSlope_eq_div hFE K hw0, div_eq_zero_iff, ← zetaFromCompleted_eq_zero_iff hFE K hw]
    exact ⟨fun h' => h'.resolve_right hw0, fun h' => Or.inl h'⟩
  refine ⟨zetaFromCompletedSlope hFE K, hAnalyticOn, fun s hs => zetaFromCompletedSlope_eq_residue_zeta hFE K hs, ?_⟩
  intro s hs hz
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hxi : ChebyshevBounds.dedekindZetaWitness hFE K s = 0 := (hB s hs).1 hz
    have hReflectedZero : ChebyshevBounds.dedekindZetaWitness hFE K (1 - s) = 0 := by
      rw [ChebyshevBounds.completedZeta_one_sub]
      exact hxi
    have hReOneSub : (1 - s).re = 1 - s.re := by simp [Complex.sub_re, Complex.one_re]
    have h1 : 1 / 2 < (1 - s).re := by rw [hReOneSub]; linarith
    have h2 : 0 < (1 - s).re := by linarith
    exact hA (1 - s) h1 ((hB (1 - s) h2).2 hReflectedZero)
  · exact heq
  · exact absurd hz (hA s hgt)

end PairBounds2

end Deduction2
