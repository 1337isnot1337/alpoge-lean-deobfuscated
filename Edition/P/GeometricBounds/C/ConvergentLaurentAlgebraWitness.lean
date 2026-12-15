/- Reading edition
Exhibits the algebra of Laurent series convergent on the punctured unit disk with
pointwise evaluation homomorphisms as a witness for the required convergent Laurent
algebra properties.
-/

import P.GeometricBounds.G.GenusDiskHeightProofSkeleton
import P.GeometricBounds.A.AbsolutelyConvergentLaurentEvaluation
import P.GeometricBounds.L.LaurentDifferentiationAndLeadingLimits
import P.GeometricBounds.A.AnalyticityOfConvergentEvaluation
import P.GeometricBounds.I.IntegralClosureOfConvergentSeries

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace ArithmeticCore.MilnorWood2.Approximation3

open ArithmeticCore.MilnorWood2.PlaneCurveHeights.ComplexBranchEstimates.ComplexBranchDifferentialBound LaurentEvaluation
open ComplexBranchEstimates.ConvergentLaurentAlgebra.Analyticity ComplexBranchEstimates.ConvergentLaurentAlgebra.IntegralClosure3

private def evalAtOrHalf (s : ℂ) : convergentLaurentAlgebra →ₐ[ℂ] ℂ :=
  if h : s ≠ 0 ∧ ‖s‖ < 1 then chartEvalAlgHom3 s h.1 h.2 else chartEvalAlgHom3 (1 / 2) (by norm_num) (by norm_num)

private lemma diskEval_apply {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1 \ {0}) (y : convergentLaurentAlgebra) :
    evalAtOrHalf s y = evalAt4 y.1 s := by
  have h : s ≠ 0 ∧ ‖s‖ < 1 := ⟨hs.2, mem_ball_zero_iff.mp hs.1⟩
  simp [evalAtOrHalf, h.1, h.2, laurent_eval_hom_apply]

theorem convergent_laurent_algebra : ConvergentLaurentAlgebra := by
  refine ⟨convergentLaurentAlgebra, evalAtOrHalf, fun f hf => abs_convergent_of_coeff_norm_le_one f hf,
    fun f hf ⟨c, hc, hc0, hcf⟩ => mem_convergent_of_integral hf hc hc0 hcf, fun f => ?_⟩
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  refine ⟨fun s hs => ?_, ?_, fun hPos => ?_, fun hneg => ?_⟩
  · rw [diskEval_apply hs]
    exact (f.2 s hs.2 (mem_ball_zero_iff.mp hs.1)).of_norm.hasSum
  · refine ⟨⟨LaurentSeries.derivative ℂ f.1, fun s hs hs1 => LaurentDifferentiation.summable_derivative_term_norm f.2 hs hs1⟩,
      rfl, fun s hs => ?_⟩
    rw [diskEval_apply hs]
    have hd := LaurentDifferentiation.has_deriv_at_laurent_sum f.2 hs.2 (mem_ball_zero_iff.mp hs.1)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hs] with t ht
    exact diskEval_apply ht f
  · have hfNe : f.1 ≠ 0 := fun h => hPos (Subtype.ext h)
    refine (zeros_countable f.2 hfNe).mono ?_
    rintro s ⟨hs, hs0⟩
    refine ⟨hs, ?_⟩
    rw [← diskEval_apply hs f]
    exact hs0
  · refine (differentiableOn_update_zero f.2 hneg).congr fun s hs => ?_
    by_cases h0 : s = 0
    · subst h0
      simp
    · rw [Function.update_of_ne h0, Function.update_of_ne h0]
      exact diskEval_apply ⟨hs, h0⟩ f

end ArithmeticCore.MilnorWood2.Approximation3
