/- Reading edition
Combines two squared error estimates and scale comparisons to bound the squared distance
between a filtration evaluation and the prescribed sum by 100(m + 1).
-/

module

public import P.PrimeCoordinates.B.BoxAverageEnergyTransfer

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EventMeasure
open MetricCone
variable {K : Type} [Field K] [Infinite K] {W : EquivariantModel K} [W.IsDense] {L : EvaluationTransfer W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : SampleDomain → Γ} {Z : SampleDomain → Δ}


private theorem le_mul_of_weighted_le {ϑ P d B : ℝ} (hP : 0 ≤ P) (hTheta13 : 1 ≤ ϑ * P) (hd : 0 ≤ d)
    (h : ϑ * d ≤ B) : d ≤ B * P :=
  (le_mul_of_one_le_right hd hTheta13).trans (by nlinarith)
private theorem sq_add_add_three_le {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20)
    (hb : b ^ 2 ≤ 12 * m + 1) : (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]
theorem perturbed_minimizer_eval_dist_sq_le {π P τ ϑ R m : ℝ} {N : ℕ} {x indexedWittVariables z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K}
    {χ psi5 ξ : Filtration2 L.S} (hν : HasBoundedFibers ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (hTheta13 : 1 ≤ ϑ * P) (hRLeP : R ≤ P)
    (hτ : P * τ ≤ 1 / 20) (hN : 0 < N) (hκ : P ^ 2 ≤ N * τ ^ 2)
    (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : Uniform2 E) (hi : Indep E Z)
    (hx : ∀ i, InFixedPolar (x i) ∧ Invariant2 E (x i) ∧ IsBoundedBy (indexedWittVariables i) R ∧ dist (indexedWittVariables i) (x i) ≤ τ) (n₀ : InFixedPolar x₀)
    (f₀ : Invariant2 E x₀) (hz : ∀ i, Invariant2 Z (z i) ∧ IsBoundedBy (z i) R ∧ norm2 (z i) ≤ m) (hχ : IsBoundedBy χ R)
    (fin : L.totalDegree2 χ ≠ ∞) (hLe1 : ϑ * (L.totalDegree2 χ).toReal ≤ 1)
    (controlled_approx_of_same_point : ∀ i, dist (L.evalAt (ν i) χ) (x i) ≤ 3) (dist_le_of_le : dist (L.evalAt c₀ χ) x₀ ≤ 3)
    (h₀ : L.IsStrictMinimizer ν ϑ z psi5) (r₀ : IsBoundedBy psi5 R)
    (hFixed48 : ∀ c, Invariant2 Z (L.evalAt c psi5)) (h : L.IsStrictMinimizer ν ϑ (fun i => indexedWittVariables i ⊞₂ z i) ξ)
    (r : IsBoundedBy ξ (2 * R)) :
    dist (L.evalAt c₀ ξ) (x₀ ⊞₂ L.evalAt c₀ psi5) ^ 2 ≤ 100 * (m + 1) := by
  have hP₀ : 0 < P := by linarith
  have hThetaNonneg : 0 ≤ ϑ := by by_contra! c; nlinarith
  have hR : 0 ≤ R := hχ.radius_nonneg2 L.valueEqOne
  have hTauNonneg : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2.2
  have hm : 0 ≤ m := (normOf_nonneg _).trans (hz (Classical.arbitrary ι)).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hτ₁ : τ ≤ 1 / 20 := by linarith [le_mul_of_one_le_left hTauNonneg hP]
  have nz : ∀ i, norm2 (z i) ≤ P := fun i => (((hz i).2.1.norm_le_of_boundedBy W.mass).1).trans hRLeP
  have hA : ∀ i, norm2 (indexedWittVariables i ⊞₂ z i) ≤ 2 * P := fun i => (norm_box_le_add _ _).trans <| by
    linarith [(((hx i).2.2.1.norm_le_of_boundedBy W.mass).1).trans hRLeP, nz i]
  have hComparison := le_mul_of_weighted_le hP₀.le hTheta13 ENNReal.toReal_nonneg hLe1
  have d₀ := le_mul_of_weighted_le hP₀.le hTheta13 ENNReal.toReal_nonneg (minimizer_residual_and_height_le h₀ hThetaNonneg nz).2
  have d := le_mul_of_weighted_le hP₀.le hTheta13 ENNReal.toReal_nonneg (minimizer_residual_and_height_le h hThetaNonneg hA).2
  have hTwoRLeTwoP : 2 * R ≤ 2 * P := by linarith
  have hε' : 2 * (π * (2 * R * ((L.totalDegree2 χ).toReal + (L.totalDegree2 psi5).toReal))) ≤ τ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul hTwoRLeTwoP (add_le_add hComparison d₀) (by positivity)
      (by positivity)) hπ,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP (by norm_num : 2 ≤ 4)) hπ,
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hN₁ (n := 2)) :
        P ^ 4 ≤ N ^ 2 * P ^ 4) hπ, mul_nonneg hπ (sq_nonneg ((N : ℝ) * P ^ 2))]
  have hEvalDistLe : ∀ i, dist (indexedWittVariables i) (L.evalAt (ν i) χ) ≤ 3 + τ := fun i => by
    linarith [dist_triangle (indexedWittVariables i) (x i) (L.evalAt (ν i) χ), (hx i).2.2.2,
      dist_comm (x i) (L.evalAt (ν i) χ), controlled_approx_of_same_point i]
  have up := four_point_height_bound hν hThetaNonneg hR (by linarith) (fun i => (hz i).2.2) hχ fin hEvalDistLe h₀ r₀ hTauNonneg hε'
  have hκ' : (2 * P + τ) ^ 2 / N ≤ (3 * τ) ^ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hN)]
    linarith [pow_le_pow_left₀ (by linarith) (by linarith : 2 * P + τ ≤ 3 * P) 2]
  obtain ⟨ζ, hZetaSpec, low⟩ := le_ack_five_factorial_add L hν hπ hThetaNonneg (by linarith) hE hi (fun i => ⟨(hx i).1, (hx i).2.1,
    (hx i).2.2.2⟩) (fun i => (hz i).1) hA h r hN (by linarith) hκ' hTauNonneg <| by
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul hTwoRLeTwoP d ENNReal.toReal_nonneg (by positivity))
        (mul_nonneg (mul_nonneg (by norm_num) hπ) (sq_nonneg (N : ℝ)) : 0 ≤ 4 * π * N ^ 2)]
  have hτ₂ := mul_le_mul_of_nonneg_left hτ₁ hTauNonneg
  have hDistSqLe : dist (χ ⊞₂ psi5) ξ ^ 2 ≤ 8 * m + 20 := by
    linarith [sq_nonneg (dist ζ psi5), h.2 _ (height_box_finite_and_subadditive hχ r₀ fin h₀.1).1, h₀.2 ζ hZetaSpec,
      mul_le_mul_of_nonneg_left hτ₁ hm]
  have a := pow_le_pow_left₀ dist_nonneg ((L.dist_evalAt_le c₀ ξ (χ ⊞₂ psi5)).trans_eq (dist_comm _ _)) 2
  have hGramZero : ∀ {y u : W.M.F}, InFixedPolar y → Invariant2 E y → Invariant2 Z u → pairing2 u y = 0 := fun hy hyFixed huFixed => by
    rw [inner_comm]
    simpa using (indep_product_formulas hi hy (fun p _ => (gram_zero_left4 p).le) (by simpa using hy) hyFixed
      (stabilizer_fixed_closed_subcone E).1.zero (stabilizer_fixed_closed_subcone Z).1.zero huFixed).2.1
  have b := eval_box_error_sq_le_of_orthogonal hν hR hχ fin r₀ h₀.1 (minimizer_norm_le h₀ hThetaNonneg fun i => (hz i).2.2) controlled_approx_of_same_point dist_le_of_le
    (fun i => hGramZero (hx i).1 (hx i).2.1 (hFixed48 _)) (hGramZero n₀ f₀ (hFixed48 _)) hε'
  have c := dist_box_eq_of_compatible (L.evalAt c₀ χ) (L.evalAt c₀ psi5) x₀ (L.evalAt c₀ psi5)
  rw [dist_self, add_zero] at c
  have hEvalTriangle := dist_triangle4 (L.evalAt c₀ ξ) (L.evalAt c₀ (χ ⊞₂ psi5)) (L.evalAt c₀ χ ⊞₂ L.evalAt c₀ psi5)
    (x₀ ⊞₂ L.evalAt c₀ psi5)
  exact (pow_le_pow_left₀ dist_nonneg (by linarith) 2).trans (sq_add_add_three_le hm (a.trans hDistSqLe)
    (b.trans (by linarith)))
end AuxiliaryTheory.PrimeCoordinates.EventMeasure
