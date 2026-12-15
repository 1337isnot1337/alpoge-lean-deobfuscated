/- Reading edition
Bounds the residual, weighted height and norm of minimizing filtrations, then controls
evaluation errors and objective values for sums of bounded filtrations.
-/

module

public import P.PrimeCoordinates.F.FiniteRootMeanSquareInequalities
public import P.PrimeCoordinates.E.EnergyMinimizersForLiftedFiltrations
public import P.PrimeCoordinates.R.RationalApproxUnderPrimeReduction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.IteratedContraction
open MetricCone

theorem norm_box_le_add {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y : X) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  simpa [norm2] using dist_box_eq_of_compatible x y 0 0

theorem norm_le_dist_add_norm {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : norm2 x ≤ dist x y + norm2 y := dist_triangle x y 0

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {hM : M.mass2 = 1} {L : EvaluationTransfer M hM}
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R m ε : ℝ} {z : ι → M.F} {ξ ζ : Filtration2 L.S}

abbrev importedHeightGapProof (L : EvaluationTransfer M hM) (ν : ι → K) (z : ι → M.F) (ξ : Filtration2 L.S) : ℝ :=
  rootMeanSquare fun i => dist (z i) (L.evalAt (ν i) ξ)

omit [Nonempty ι] in
theorem objective_eq_sq_div_two_add_penalty (z : ι → M.F) (ξ : Filtration2 L.S) : L.penalizedEnergy ν ϑ z ξ = importedHeightGapProof L ν z ξ ^ 2 / 2 + ϑ * (L.totalDegree2 ξ).toReal := by
  rw [root_mean_square_sq, EvaluationTransfer.penalizedEnergy]

theorem minimizer_residual_and_height_le (h : L.IsStrictMinimizer ν ϑ z ξ) (hComparisonStep : 0 ≤ ϑ) (hz : ∀ i, norm2 (z i) ≤ m) :
    importedHeightGapProof L ν z ξ ≤ m ∧ ϑ * (L.totalDegree2 ξ).toReal ≤ m ^ 2 / 2 := by
  have hm : 0 ≤ m := (normOf_nonneg _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, norm2 (z i) ^ 2) ≤ m ^ 2 :=
    Finset.expect_le Finset.univ_nonempty fun i _ => pow_le_pow_left₀ (normOf_nonneg _) (hz i) 2
  have en := h.energy_le_mean_norm_sq
  rw [objective_eq_sq_div_two_add_penalty] at en
  have dg : 0 ≤ ϑ * (L.totalDegree2 ξ).toReal := by positivity
  exact ⟨(abs_le_of_sq_le_sq' (by linarith) hm).2, by linarith [sq_nonneg (importedHeightGapProof L ν z ξ)]⟩

theorem minimizer_norm_le (h : L.IsStrictMinimizer ν ϑ z ξ) (hComparisonStep : 0 ≤ ϑ) (hz : ∀ i, norm2 (z i) ≤ m) : norm2 ξ ≤ m := by
  have hm : 0 ≤ m := (normOf_nonneg _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, pairing2 (z i) (L.evalAt (ν i) ξ)) ≤ m * norm2 ξ :=
    Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans <| (abs_inner_le_norm_mul_norm _ _).trans <| by
      rw [L.norm_evalAt]
      exact mul_le_mul_of_nonneg_right (hz i) (normOf_nonneg _)
  have self := h.correlation_eq_norm_sq
  have dg : 0 ≤ ϑ * (L.totalDegree2 ξ).toReal := by positivity
  rw [EvaluationTransfer.penalizedCorrelation] at self
  nlinarith [normOf_nonneg ξ]

theorem rms_eval_box_error_le (hν : HasBoundedFibers ν π) (hR : 0 ≤ R) (hξ : IsBoundedBy ξ R) (hζ : IsBoundedBy ζ R) (h₁ : L.totalDegree2 ξ ≠ ∞)
    (h₂ : L.totalDegree2 ζ ≠ ∞) (hε₀ : 0 ≤ ε) (hε : 2 * (π * (2 * R * ((L.totalDegree2 ξ).toReal + (L.totalDegree2 ζ).toReal))) ≤ ε ^ 2) :
    rootMeanSquare (fun i => dist (L.evalAt (ν i) (ξ ⊞₂ ζ)) (L.evalAt (ν i) ξ ⊞₂ L.evalAt (ν i) ζ)) ≤ ε := by
  refine root_mean_square_le_of_mean_sq_le hε₀ ((Finset.expect_le_expect fun i _ => L.dist_evalAt_box_sq_le (ν i) ξ ζ).trans ?_)
  rw [← Finset.mul_expect]
  linarith [L.expect_gram_evalAt_defect_le hν hR hξ hζ h₁ h₂]

theorem height_box_finite_and_subadditive (hξ : IsBoundedBy ξ R) (hζ : IsBoundedBy ζ R) (h₁ : L.totalDegree2 ξ ≠ ∞) (h₂ : L.totalDegree2 ζ ≠ ∞) :
    L.totalDegree2 (ξ ⊞₂ ζ) ≠ ∞ ∧ (L.totalDegree2 (ξ ⊞₂ ζ)).toReal ≤ (L.totalDegree2 ξ).toReal + (L.totalDegree2 ζ).toReal := by
  have fin := ENNReal.add_ne_top.2 ⟨h₁, h₂⟩
  refine ⟨ne_top_of_le_ne_top fin (L.totalDegree_box_le hξ hζ), ?_⟩
  rw [← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono fin (L.totalDegree_box_le hξ hζ)

theorem four_point_height_bound {x : ι → M.F} {χ pZero : Filtration2 L.S} {β : ℝ} (hν : HasBoundedFibers ν π) (hComparisonStep : 0 ≤ ϑ) (hR : 0 ≤ R) (hβ : 0 ≤ β)
    (hz : ∀ i, norm2 (z i) ≤ m) (hχ : IsBoundedBy χ R) (fin : L.totalDegree2 χ ≠ ∞) (hx : ∀ i, dist (x i) (L.evalAt (ν i) χ) ≤ β)
    (h₀ : L.IsStrictMinimizer ν ϑ z pZero) (hGen2 : IsBoundedBy pZero R) (hε₀ : 0 ≤ ε)
    (hε : 2 * (π * (2 * R * ((L.totalDegree2 χ).toReal + (L.totalDegree2 pZero).toReal))) ≤ ε ^ 2) :
    L.penalizedEnergy ν ϑ (fun i => x i ⊞₂ z i) (χ ⊞₂ pZero) ≤
      L.penalizedEnergy ν ϑ z pZero + m * (β + ε) + (β + ε) ^ 2 / 2 + ϑ * (L.totalDegree2 χ).toReal := by
  have hSumGapLe : importedHeightGapProof L ν (fun i => x i ⊞₂ z i) (χ ⊞₂ pZero) ≤ importedHeightGapProof L ν z pZero + (β + ε) := by
    refine (root_mean_square_le_with_error hβ (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right (rms_eval_box_error_le hν hR hχ hGen2 fin h₀.1 hε₀ hε) _) _)
    linarith [dist_triangle_right (x i ⊞₂ z i) (L.evalAt (ν i) (χ ⊞₂ pZero)) (L.evalAt (ν i) χ ⊞₂ L.evalAt (ν i) pZero),
      dist_box_eq_of_compatible (x i) (z i) (L.evalAt (ν i) χ) (L.evalAt (ν i) pZero), hx i]
  have sq := pow_le_pow_left₀ (root_mean_square_nonneg _) hSumGapLe 2
  have cross := mul_le_mul_of_nonneg_right (minimizer_residual_and_height_le h₀ hComparisonStep hz).1 (add_nonneg hβ hε₀)
  have dg := mul_le_mul_of_nonneg_left (height_box_finite_and_subadditive hχ hGen2 fin h₀.1).2 hComparisonStep
  rw [objective_eq_sq_div_two_add_penalty, objective_eq_sq_div_two_add_penalty]
  linarith

theorem eval_box_error_sq_le_of_orthogonal {x : ι → M.F} {x₀ : M.F} {c₀ : K} {χ pZero : Filtration2 L.S} {β : ℝ} (hν : HasBoundedFibers ν π) (hR : 0 ≤ R)
    (hχ : IsBoundedBy χ R) (fin : L.totalDegree2 χ ≠ ∞) (hGen2 : IsBoundedBy pZero R) (hApprox9 : L.totalDegree2 pZero ≠ ∞) (hm : norm2 pZero ≤ m)
    (hx : ∀ i, dist (L.evalAt (ν i) χ) (x i) ≤ β) (hx₀ : dist (L.evalAt c₀ χ) x₀ ≤ β)
    (trace_zero_on_real_span : ∀ i, pairing2 (L.evalAt (ν i) pZero) (x i) = 0) (traceZeroBase : pairing2 (L.evalAt c₀ pZero) x₀ = 0)
    (hε : 2 * (π * (2 * R * ((L.totalDegree2 χ).toReal + (L.totalDegree2 pZero).toReal))) ≤ ε ^ 2) :
    dist (L.evalAt c₀ (χ ⊞₂ pZero)) (L.evalAt c₀ χ ⊞₂ L.evalAt c₀ pZero) ^ 2 ≤ 4 * m * β + ε ^ 2 := by
  have small : ∀ (c : K) (y : M.F), dist (L.evalAt c χ) y ≤ β → pairing2 (L.evalAt c pZero) y = 0 →
      |pairing2 (L.evalAt c χ) (L.evalAt c pZero)| ≤ m * β := fun c y hy h0 => by
    have := abs_inner_sub_le_norm_mul_dist (L.evalAt c pZero) (L.evalAt c χ) y
    rw [h0, sub_zero, inner_comm, L.norm_evalAt] at this
    exact this.trans (mul_le_mul hm hy dist_nonneg ((normOf_nonneg _).trans hm))
  have drop := L.expect_gram_evalAt_defect_le hν hR hχ hGen2 fin hApprox9
  have low : -(m * β) - pairing2 χ pZero ≤ 𝔼 i, (pairing2 (L.evalAt (ν i) χ) (L.evalAt (ν i) pZero) - pairing2 χ pZero) :=
    Finset.le_expect Finset.univ_nonempty fun i _ => by linarith [(abs_le.1 (small _ _ (hx i) (trace_zero_on_real_span i))).1]
  linarith [L.dist_evalAt_box_sq_le c₀ χ pZero, (abs_le.1 (small _ _ hx₀ traceZeroBase)).2]

end AuxiliaryTheory.PrimeCoordinates.IteratedContraction
