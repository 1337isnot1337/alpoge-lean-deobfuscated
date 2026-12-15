/- Reading edition
Uses nonnegativity of the squared radius times its doubled logarithm to establish the
disjoint prime evaluation bound for constants at least 200.
-/

module

public import P.Auxiliary.D.DisjointPrimeEvaluationEstimatesPart2
public import P.Auxiliary.I.IntegralEvaluationVolumeEstimates
public import P.ZeroEstimates.N.NaturalTripleProductLogNonnegativity

@[expose] public section

noncomputable section
namespace ZeroEstimates.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel

variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem radius_sq_mul_log_two_mul_nonneg (R : ℕ) : 0 ≤ (R : ℝ) ^ 2 * Real.log (2 * R) := by
  apply mul_nonneg (by positivity)
  have h : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem disjointPrimeEvaluationBound_of_ge {C : ℝ} (hC : 200 ≤ C) : d.DisjointPrimeEvaluationBound C := by
  intro k E p ν 𝔓 hc hp hd hν
  have hm : 200 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.degree2) ≤ C * E.degree2 ^ 2 * Real.log (2 * E.degree2) := by
    have := radius_sq_mul_log_two_mul_nonneg E.degree2
    nlinarith
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := IntegralEvaluation.val_sum_le_log_card d E ν hc hp hd hν (fun _ => 0)
      (fun j hj => IntegralEvaluation.eval_volume_le d E hc hp hj)
    simp only [Finset.sum_const_zero, add_zero] at h
    unfold primeLogWeight
    linarith
  · have h := IntegralEvaluation.val_sum_le_log_card d E ν hc hp hd hν
      (fun j => d.restrictedVolume (stepTensor (E.z v₀) (E.R v₀)) (laurentEvaluation (p.2 / p.1) (E.R v₀))
          ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) -
        FiniteRankModel.size2 ((E.eval2 (intPairToRat p)).step (E.degree2 - j)) * (E.R v₀ * Real.log |((p.2 / p.1 : ℚ) : ℝ)|))
      (fun j hj => IntegralEvaluation.eval_volume_le_with_laurent d E hp hv₀ hlt hj)
    have hs := IntegralEvaluation.sum_restrictedVolume_sub_eq_correction d (IntegralEvaluation.supportFiltration_eval_boundedBy E hp) (E.z v₀) (E.R v₀) (p.2 / p.1)
    rw [hs] at h
    unfold primeLogWeight
    nlinarith

end ZeroEstimates.BoxEstimates
