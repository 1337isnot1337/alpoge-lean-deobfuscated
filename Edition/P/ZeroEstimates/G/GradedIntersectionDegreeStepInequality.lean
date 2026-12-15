/- Reading edition
Proves a step inequality advancing the degree of an intersection of graded filtration-step
submodules from n to n + 1, accounting for newly added step degrees minus dimension-drop
and combinatorial log penalties.
-/

module

public import P.ZeroEstimates.I.IntegralSupportDegreeComparison
public import P.ZeroEstimates.I.InjectiveMatrixDegreeDifferenceBound
public import P.ZeroEstimates.I.IntegralSupportDegreeIncrementBound

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone PrimeCoordinates

variable {A : ArithmeticModel} {k : ℕ}

theorem frobenius_score_step_lower_bound (d : DegreeTheory A) (hk : 1 ≤ k) (E : ArithmeticModel.IntegralSupportData A k) (h₀ : E.IsAdapted (0, 1)) {s : Fin k → ℕ}
    {W : ℤ → A.M.Sub Unit} (hW : IsCommonStepApproximation E s W) (n : ℤ) :
    d.deg (jointVertexSub E s n (2 * ∑ v, s v + 1)) +
        ∑ v, ∑ i ∈ Finset.range (s v), d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) -
        12 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) * (FiniteRankModel.size2 (W (n - 3)) - FiniteRankModel.size2 (W (n + 2))) -
        36 * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) ≤
      d.deg (jointVertexSub E s (n + 1) (3 * ∑ v, s v + 1)) := by
  have h := FieldEstimates2.support_degree_increment_lower_bound d hk E h₀ hW n
  rw [show 2 * ∑ v, s v + 1 + ∑ v, s v = 3 * ∑ v, s v + 1 by ring] at h
  have hsum : ∑ p : (Σ v, Fin (s v)), d.deg ((E.z p.1).step (((n + 1 : ℤ) : ℝ) * s p.1 - p.2)) =
      ∑ v, ∑ i ∈ Finset.range (s v), d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun i => d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ))) (s v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    norm_num
  rw [hsum] at h
  exact h

end ZeroEstimates
