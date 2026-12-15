/- Reading edition
Combines analyticity inputs and a removable singularity hypothesis with density of the
nonvanishing locus of a nonzero multivariate polynomial to prove the bundled Liouville
property.
-/

import P.GeometricBounds.P.PolynomialGrowthForEntireFunctions

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

theorem liouville_from_removable_singularity : LiouvilleOfCountingAndRemovability := by
  intro k _ rem n m Δ f C hΔ hf hC
  have hd := dense_eval_ne_zero hΔ
  have hS : {ξ ∈ (univ : Set (ComplexVec n)) | MvPolynomial.eval ξ Δ ≠ 0} = {ξ | MvPolynomial.eval ξ Δ ≠ 0} := by simp
  have hw : Continuous fun ξ : ComplexVec n => C * (1 + normSq2 ξ) ^ m :=
    continuous_const.mul ((continuous_const.add continuous_sum_norm_sq4).pow m)
  obtain ⟨g, hg, hgf⟩ := rem n univ (fun ξ => MvPolynomial.eval ξ Δ) f isOpen_univ
    (differentiable_mv_polynomial_eval2 Δ).differentiableOn (by rw [hS, hd.closure_eq]) (by rwa [hS]) (by
      intro ξ _
      obtain ⟨b, hb⟩ := (isCompact_closedBall ξ 1).bddAbove_image hw.continuousOn
      refine ⟨1, one_pos, ?_⟩
      rw [hS]
      calc ∫⁻ z in ball ξ 1 ∩ {ξ | MvPolynomial.eval ξ Δ ≠ 0}, ‖f z‖ₑ ^ 2
          ≤ ∫⁻ _ in ball ξ 1 ∩ {ξ | MvPolynomial.eval ξ Δ ≠ 0}, ENNReal.ofReal b := by
            refine setLIntegral_mono' (isOpen_ball.inter (isOpen_polynomial_nonzero Δ)).measurableSet fun z hz => ?_
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal ((hC z hz.2).trans (hb ⟨z, ball_subset_closedBall hz.1, rfl⟩))
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top))
  rw [hS] at hgf
  have hb : ∀ ξ, ‖g ξ‖ ^ 2 ≤ C * (1 + normSq2 ξ) ^ m := fun ξ =>
    closure_minimal (t := {ξ | ‖g ξ‖ ^ 2 ≤ C * (1 + normSq2 ξ) ^ m})
      (fun z hz => (congrArg (‖·‖ ^ 2) (hgf hz)).trans_le (hC z hz))
      (isClosed_le ((differentiableOn_univ.1 hg).continuous.norm.pow 2) hw) (hd ξ)
  obtain ⟨Q, hQ, hQProp⟩ := EntirePolynomialGrowth.exists_polynomial_of_entire_growth2 (k.holomorphicDiscAlgebra n univ isOpen_univ |>.1 g hg).1 hb
  exact ⟨Q, hQ, fun ξ hξ => (hgf hξ).symm.trans (hQProp ξ)⟩

end ArithmeticCore.MilnorWood2.ChartCover2
