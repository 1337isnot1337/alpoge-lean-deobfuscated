/- Reading edition
Combines quantitative bounds for independent perturbations and minimizing filtrations to
control the squared evaluation error at a specified field point by 100(m + 1).
-/

module

public import P.PrimeCoordinates.I.IndependentCopyAveragingAndEvaluation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.IteratedContraction
open MetricCone

variable {K : Type} [Field K] [Infinite K] {W : EquivariantModel K} [W.IsDense] {L : EvaluationTransfer W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : SampleDomain → Γ} {Z : SampleDomain → Δ}

private theorem le_mul_of_weighted_le {ϑ P d B : ℝ} (hP : 0 ≤ P) (hComparisonStep : 1 ≤ ϑ * P) (hd : 0 ≤ d) (h : ϑ * d ≤ B) :
    d ≤ B * P := by nlinarith [mul_le_mul_of_nonneg_right h hP, mul_le_mul_of_nonneg_right hComparisonStep hd]

private theorem sq_add_add_three_le {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20) (hb : b ^ 2 ≤ 12 * m + 1) :
    (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]

theorem perturbed_minimizer_eval_dist_sq_le {π P τ ϑ R m : ℝ} {N : ℕ} {x indexedWittVariables z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K} {χ pZero ξ : Filtration2 L.S}
    (hν : HasBoundedFibers ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (hComparisonStep : 1 ≤ ϑ * P) (hAction : R ≤ P) (hτ : P * τ ≤ 1 / 20) (hN : 0 < N)
    (hκ : P ^ 2 ≤ N * τ ^ 2) (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : Uniform2 E) (hi : Indep E Z)
    (hx : ∀ i, InFixedPolar (x i) ∧ Invariant2 E (x i) ∧ IsBoundedBy (indexedWittVariables i) R ∧ dist (indexedWittVariables i) (x i) ≤ τ) (n₀ : InFixedPolar x₀) (f₀ : Invariant2 E x₀)
    (hz : ∀ i, Invariant2 Z (z i) ∧ IsBoundedBy (z i) R ∧ norm2 (z i) ≤ m) (hχ : IsBoundedBy χ R) (fin : L.totalDegree2 χ ≠ ∞)
    (hLe1 : ϑ * (L.totalDegree2 χ).toReal ≤ 1) (controlled_approx_of_same_point : ∀ i, dist (L.evalAt (ν i) χ) (x i) ≤ 3) (dist_le_of_le : dist (L.evalAt c₀ χ) x₀ ≤ 3)
    (h₀ : L.IsStrictMinimizer ν ϑ z pZero) (r₀ : IsBoundedBy pZero R) (hFSub : ∀ c, Invariant2 Z (L.evalAt c pZero))
    (h : L.IsStrictMinimizer ν ϑ (fun i => indexedWittVariables i ⊞₂ z i) ξ) (r : IsBoundedBy ξ (2 * R)) :
    dist (L.evalAt c₀ ξ) (x₀ ⊞₂ L.evalAt c₀ pZero) ^ 2 ≤ 100 * (m + 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hP₀ : 0 ≤ P := by linarith
  have hThetaNonneg : 0 ≤ ϑ := by nlinarith
  have hTauNonneg : 0 ≤ τ := dist_nonneg.trans (hx i₀).2.2.2
  have hτ₁ : τ ≤ 1 / 20 := by nlinarith
  have hm : 0 ≤ m := (normOf_nonneg _).trans (hz i₀).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hZBound : ∀ i, norm2 (z i) ≤ P := fun i => ((hz i).2.1.norm_le_of_boundedBy W.mass).1.trans hAction
  have hR : 0 ≤ R := (normOf_nonneg _).trans ((hz i₀).2.1.norm_le_of_boundedBy W.mass).1
  have hNormLe4 : ∀ i, norm2 (indexedWittVariables i ⊞₂ z i) ≤ 2 * P := fun i => by
    linarith [norm_box_le_add (indexedWittVariables i) (z i), ((hx i).2.2.1.norm_le_of_boundedBy W.mass).1, hZBound i]
  have hMassEstimate := le_mul_of_weighted_le hP₀ hComparisonStep ENNReal.toReal_nonneg hLe1
  have d₀ := le_mul_of_weighted_le hP₀ hComparisonStep ENNReal.toReal_nonneg (minimizer_residual_and_height_le h₀ hThetaNonneg hZBound).2
  have d := le_mul_of_weighted_le hP₀ hComparisonStep ENNReal.toReal_nonneg (minimizer_residual_and_height_le h hThetaNonneg hNormLe4).2
  have drop : 2 * (π * (2 * R * ((L.totalDegree2 χ).toReal + (L.totalDegree2 pZero).toReal))) ≤ (1 / 2) ^ 2 :=
    calc _ ≤ 2 * (π * (2 * P * (P ^ 3 + P ^ 3))) := by
          have : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
          gcongr <;> nlinarith
      _ ≤ 16 * π * 1 ^ 2 * P ^ 4 := by nlinarith [show 0 ≤ π * P ^ 4 by positivity]
      _ ≤ 16 * π * N ^ 2 * P ^ 4 := by gcongr
      _ ≤ (1 / 2) ^ 2 := by nlinarith
  have up := four_point_height_bound (β := 7 / 2) hν hThetaNonneg hR (by norm_num) (fun i => (hz i).2.2) hχ fin (x := indexedWittVariables) (fun i => by
    linarith [dist_triangle_right (indexedWittVariables i) (L.evalAt (ν i) χ) (x i), (hx i).2.2.2, controlled_approx_of_same_point i]) h₀ r₀ (by norm_num) drop
  obtain ⟨ζ, hZetaSpec, low⟩ := le_ack_five_factorial_add L (κ := 3 * τ) (ε := τ) hν hπ hThetaNonneg (by linarith) hE hi
    (fun i => ⟨(hx i).1, (hx i).2.1, (hx i).2.2.2⟩) (fun i => (hz i).1) hNormLe4 h r hN (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith) hTauNonneg <|
    calc _ ≤ 4 * π * N ^ 2 * (2 * P) * ((2 * P) ^ 2 / 2 * P) := by gcongr
      _ = 16 * π * N ^ 2 * P ^ 4 := by ring
      _ ≤ τ ^ 2 := hε
  have close : dist (χ ⊞₂ pZero) ξ ^ 2 ≤ 8 * m + 20 := by
    have h₁ := h.2 _ (height_box_finite_and_subadditive hχ r₀ fin h₀.1).1
    have h₂ := h₀.2 ζ hZetaSpec
    nlinarith [sq_nonneg (dist ζ pZero)]
  have fib := eval_box_error_sq_le_of_orthogonal hν hR hχ fin r₀ h₀.1 (minimizer_norm_le h₀ hThetaNonneg fun i => (hz i).2.2) controlled_approx_of_same_point dist_le_of_le
    (fun i => (inner_comm _ _).trans (gram_eq_zero_of_indep hi (hx i).1 (hx i).2.1 (hFSub _)))
    ((inner_comm _ _).trans (gram_eq_zero_of_indep hi n₀ f₀ (hFSub _))) drop
  refine le_trans (pow_le_pow_left₀ dist_nonneg ?_ 2) (sq_add_add_three_le hm close (fib.trans (by linarith)))
  have last : dist (L.evalAt c₀ χ ⊞₂ L.evalAt c₀ pZero) (x₀ ⊞₂ L.evalAt c₀ pZero) ≤ 3 :=
    (dist_box_eq_of_compatible _ _ _ _).trans (by simpa using dist_le_of_le)
  linarith [dist_triangle4 (L.evalAt c₀ ξ) (L.evalAt c₀ (χ ⊞₂ pZero)) (L.evalAt c₀ χ ⊞₂ L.evalAt c₀ pZero) (x₀ ⊞₂ L.evalAt c₀ pZero),
    L.dist_evalAt_le c₀ ξ (χ ⊞₂ pZero), dist_comm ξ (χ ⊞₂ pZero)]

end AuxiliaryTheory.PrimeCoordinates.IteratedContraction
