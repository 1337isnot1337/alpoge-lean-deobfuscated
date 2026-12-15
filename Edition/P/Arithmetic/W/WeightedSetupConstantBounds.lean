/- Reading edition
Bounds various explicit combinatorial constants of a bounded weighted basis setup by
iterates of a growth function, including the frame scaling bound and an exponential bound
on the scaled trace bound.
-/

module
public import P.Arithmetic.L.LagrangeCoefficientConstantBound
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Arithmetic.B.BranchDifferenceScalingConditions
public import P.Arithmetic.T.TraceMatrixPivotBounds

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {G : ℕ → ℕ} {i b : ℕ} {s : WeightedBasisSetup}

private theorem chart_constant_le_iterate (hG : Good G) (h : s.PolynomialSizeBound (G^[i] b)) :
    2 ^ (s.σ.chartDegree2 * s.β.d) * ((s.β.r + 2) ^ s.β.r) ^
      (s.σ.chartDegree2 * s.β.d + Fintype.card (ExtendedBasisIndex s.σ.g) * s.traceExponentCount) ≤ G^[i + 15] b := by
  have hn : s.σ.chartDegree2 * s.β.d ≤ G^[i + 4] b :=
    hG.val_prod_le_add (h.model.plane_degree_le_iterate hG) (hG.up h.branch.degree (by omega))
  have hR5 : s.β.r + 2 ≤ G^[i + 2] b := hG.add_one_le_iterate_succ (hG.add_one_le_iterate_succ h.branch.values)
  have hPowBound8 : (s.β.r + 2) ^ s.β.r ≤ G^[i + 3] b := hG.twice_pow_le hR5 (hG.up h.branch.values (by omega))
  have hF : Fintype.card (ExtendedBasisIndex s.σ.g) ≤ G^[i + 11] b := by
    rw [← Nat.card_eq_fintype_card]; exact card_extended_basis_index_le_iterate hG h.model.genus2
  have hE : s.σ.chartDegree2 * s.β.d + Fintype.card (ExtendedBasisIndex s.σ.g) * s.traceExponentCount ≤ G^[i + 13] b :=
    hG.val_add_le (hG.up hn (by omega)) (hG.val_prod_le_add hF (hG.up (h.traceExponentCount_le_iterate hG) (by omega)))
  exact hG.val_prod_le_add (hG.up (hG.two_pow_le_growth hn) (by omega)) (hG.twice_pow_le (hG.up hPowBound8 (by omega)) hE)

theorem WeightedBasisSetup.PolynomialSizeBound.frame_scaling_bound_le (hG : Good G) (h : s.PolynomialSizeBound (G^[i] b)) :
    s.frameScalingBound ≤ (G^[i + 40] b : ℕ) := by
  have hC : lagrangeCoeffConstant s.nodeErrorBound ≤ (G^[i + 30] b : ℕ) := by
    have := lagrange_coeff_constant_le_iterate hG (h.nodeErrorBound_le_iterate hG)
    rwa [show i + 20 + 10 = i + 30 by omega] at this
  have hM := hG.cast_le_iterate (i := i + 30) (hG.up (chart_constant_le_iterate hG h) (by omega))
  have hR : ((s.β.r + 2 : ℕ) : ℝ) ≤ (G^[i + 31] b : ℕ) :=
    hG.cast_le_iterate (hG.up (hG.add_one_le_iterate_succ (hG.add_one_le_iterate_succ h.branch.values)) (by omega))
  have heq : s.frameScalingBound = lagrangeCoeffConstant s.nodeErrorBound * ((2 ^ (s.σ.chartDegree2 * s.β.d) * ((s.β.r + 2) ^ s.β.r) ^
      (s.σ.chartDegree2 * s.β.d + Fintype.card (ExtendedBasisIndex s.σ.g) * s.traceExponentCount) : ℕ) : ℝ) + ((s.β.r + 2 : ℕ) : ℝ) := by
    rw [WeightedBasisSetup.frameScalingBound]; push_cast; ring
  rw [heq]
  exact hG.le_cast_iterate_of_le (hG.real_add_le_next_iterate (hG.real_mul_le_next_iterate hC hM (Nat.cast_nonneg _)) hR) (by omega)

private theorem trace_constant_le_iterate (hG : Good G) (h : s.PolynomialSizeBound (G^[i] b)) :
    (s.σ.chartDegree2 * s.β.d) ^ 2 * 2 ^ (s.σ.chartDegree2 * s.β.d) * ((s.σ.chartDegree2 * s.β.d * (4 * s.degreeSquaredAddRank) + 1) *
      (2 * (weightSpaceDimension s.σ.g 4 + 1)) ^ (s.σ.chartDegree2 * s.β.d - 1)) ≤ G^[i + 17] b := by
  have hn : s.σ.chartDegree2 * s.β.d ≤ G^[i + 4] b :=
    hG.val_prod_le_add (h.model.plane_degree_le_iterate hG) (hG.up h.branch.degree (by omega))
  have hA : (s.σ.chartDegree2 * s.β.d) ^ 2 * 2 ^ (s.σ.chartDegree2 * s.β.d) ≤ G^[i + 6] b :=
    hG.val_prod_le_add (hG.twice_pow_le hn (hG.le_iterate_add_two_of_le_thousand2 (i := i + 2) (by norm_num))) (hG.two_pow_le_growth hn)
  have hP : 4 * s.degreeSquaredAddRank ≤ G^[i + 13] b := hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 10) (by norm_num)) (h.degree_sq_add_values_le_iterate hG)
  have hB : s.σ.chartDegree2 * s.β.d * (4 * s.degreeSquaredAddRank) + 1 ≤ G^[i + 15] b :=
    hG.add_one_le_iterate_succ (hG.val_prod_le_add (hG.up hn (by omega)) hP)
  have hS : weightSpaceDimension s.σ.g 4 ≤ G^[i + 6] b :=
    weightSpaceDimension_le_iterate hG (i := i + 2) (hG.up h.model.genus2 (by omega)) (hG.le_iterate_add_two_of_le_thousand2 (i := i) (by norm_num))
  have hS2 : 2 * (weightSpaceDimension s.σ.g 4 + 1) ≤ G^[i + 8] b :=
    hG.val_prod_le_add (hG.le_iterate_add_two_of_le_thousand2 (i := i + 5) (by norm_num)) (hG.add_one_le_iterate_succ hS)
  have hSBound : (2 * (weightSpaceDimension s.σ.g 4 + 1)) ^ (s.σ.chartDegree2 * s.β.d - 1) ≤ G^[i + 9] b :=
    hG.twice_pow_le hS2 (hG.up (hG.scheme_sub_le_sum_pair hn) (by omega))
  exact hG.val_prod_le_add (hG.up hA (by omega)) (hG.val_prod_le_add (hG.up hB (by omega)) (hG.up hSBound (by omega)))

theorem WeightedBasisSetup.PolynomialSizeBound.scaled_trace_bound_le_exp (hG : Good G) (h : s.PolynomialSizeBound (G^[i] b)) {c Q x : ℝ} (hc : c ≤ (G^[i] b : ℕ))
    (hQ : 0 ≤ Q) (hx : 1 ≤ x) (hQx : Q ≤ Real.exp (c * x)) :
    s.scaledTraceBound Q ≤ Real.exp ((G^[i + 40] b : ℕ) * x) := by
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = s.σ.chartDegree2 * s.β.d := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = n ^ 2 * 2 ^ n * ((n * (4 * s.degreeSquaredAddRank) + 1) *
      (2 * (weightSpaceDimension s.σ.g 4 + 1)) ^ (n - 1)) := ⟨_, rfl⟩
  have hKUpper : (K : ℝ) ≤ (G^[i + 18] b : ℕ) := hG.cast_le_iterate (hG.up (by rw [hK, hn]; exact trace_constant_le_iterate hG h) (by omega))
  have heq : s.scaledTraceBound Q = (K : ℝ) * Q ^ (n - 1 + 1) := by
    rw [WeightedBasisSetup.scaledTraceBound, ← hn, mul_pow, hK]
    push_cast
    ring
  have hm : n - 1 + 1 ≤ G^[i + 5] b := by
    have : n ≤ G^[i + 4] b := hn ▸ hG.val_prod_le_add (h.model.plane_degree_le_iterate hG) (hG.up h.branch.degree (by omega))
    exact hG.add_one_le_iterate_succ (hG.scheme_sub_le_sum_pair this)
  have hc' : max c 0 ≤ (G^[i + 17] b : ℕ) := hG.le_cast_iterate_of_le (max_le hc (Nat.cast_nonneg _)) (by omega)
  have hExpFactor : max c 0 * ((n - 1 + 1 : ℕ) : ℝ) ≤ (G^[i + 18] b : ℕ) :=
    hG.real_mul_le_next_iterate hc' (hG.cast_le_iterate (hG.up hm (by omega))) (Nat.cast_nonneg _)
  have hL : (K : ℝ) + max c 0 * ((n - 1 + 1 : ℕ) : ℝ) ≤ (G^[i + 40] b : ℕ) :=
    hG.le_cast_iterate_of_le (hG.real_add_le_next_iterate hKUpper hExpFactor) (by omega)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hQ' : Q ≤ Real.exp (max c 0 * x) :=
    hQx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left c 0) hx0))
  have h1 : (K : ℝ) ≤ Real.exp (K * x) :=
    (by linarith [Real.add_one_le_exp (K : ℝ)] : (K : ℝ) ≤ Real.exp K).trans (Real.exp_le_exp.2 (by nlinarith))
  have h2 : Q ^ (n - 1 + 1) ≤ Real.exp (max c 0 * ((n - 1 + 1 : ℕ) : ℝ) * x) := by
    calc Q ^ (n - 1 + 1) ≤ Real.exp (max c 0 * x) ^ (n - 1 + 1) := pow_le_pow_left₀ hQ hQ' _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  rw [heq]
  calc (K : ℝ) * Q ^ (n - 1 + 1) ≤ Real.exp (K * x) * Real.exp (max c 0 * ((n - 1 + 1 : ℕ) : ℝ) * x) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp (((K : ℝ) + max c 0 * ((n - 1 + 1 : ℕ) : ℝ)) * x) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((G^[i + 40] b : ℕ) * x) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hL hx0)

end ArithmeticCore.FrobeniusProjectiveFiltration
