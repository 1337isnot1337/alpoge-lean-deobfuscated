/- Reading edition
Relates vanishing of initial binomial rows to divisibility of an associated polynomial by
linear factors, using power series coefficients, and computes the next row value with an
explicit scalar.
-/

module

public import P.Zeta.S.ShiftedNodePolynomialExpansions

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace NodeSeriesExpansion

section Node

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem power_series_coeff_vanish_order {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0)
    (coefficients2 : Fin (2 * F.radius8) × Fin k → ℚ) {o : ℕ} {B : ℚ[X]}
    (hB : tripleForm F a coefficients2 = (Polynomial.X - C (shiftedNode F a w)) ^ o * B) :
    (∀ o' < o, PowerSeries.coeff o' (nodeSeries F a w coefficients2) = 0) ∧
      PowerSeries.coeff o (nodeSeries F a w coefficients2) =
        B.eval (shiftedNode F a w) / (ratNodePoly F).eval (shiftedNode F a w) ^ (2 * F.radius8) := by
  have hEval := ratNodePoly_eval_shiftedNode_ne_zero F ha hu
  have hConstCoeff : PowerSeries.constantCoeff (shift (shiftedNode F a w) (ratNodePoly F ^ (2 * F.radius8))) =
      (ratNodePoly F).eval (shiftedNode F a w) ^ (2 * F.radius8) := by
    rw [constant_coeff_shift2, eval_pow]
  have hUnitShift : IsUnit (shift (shiftedNode F a w) (ratNodePoly F ^ (2 * F.radius8))) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hConstCoeff]; exact (pow_ne_zero _ hEval).isUnit)
  have hShiftMul : shift (shiftedNode F a w) (ratNodePoly F ^ (2 * F.radius8)) * nodeSeries F a w coefficients2 =
      PowerSeries.X ^ o * shift (shiftedNode F a w) B := by
    rw [← shift_eq_shift_pow_mul_node_series F ha hu, hB, map_mul, map_pow, shift_X_sub_C, sub_self, map_zero, zero_add]
  obtain ⟨G, hG⟩ : PowerSeries.X ^ o ∣ nodeSeries F a w coefficients2 := hUnitShift.dvd_mul_left.1 ⟨_, hShiftMul⟩
  have h2 : shift (shiftedNode F a w) (ratNodePoly F ^ (2 * F.radius8)) * G = shift (shiftedNode F a w) B := by
    rw [hG, mul_left_comm] at hShiftMul
    exact mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) hShiftMul
  refine ⟨fun o' ho' => ?_, ?_⟩
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, eq_div_iff (pow_ne_zero _ hEval)]
    have h3 := congrArg PowerSeries.constantCoeff h2
    rw [map_mul, hConstCoeff, constant_coeff_shift2] at h3
    rw [← h3, mul_comm]

theorem card_rotate_same_eq_div (c : Fin k) (n : ℕ) :
    ((Finset.range n).filter (fun m => F.cyclicNodeIndex c m = F.cyclicNodeIndex c n)).card = n / k := by
  have hk : 0 < k := by have := F.two_le; omega
  have h : ∀ m, F.cyclicNodeIndex c m = F.cyclicNodeIndex c n ↔ m ≡ n [MOD k] := by
    intro m
    simp only [UniformNodeData.cyclicNodeIndex, Fin.ext_iff]
    exact ⟨fun h => Nat.ModEq.add_right_cancel' _ h, fun h => Nat.ModEq.add_right _ h⟩
  rw [Finset.filter_congr (fun m _ => h m), ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card (b := n) hk n]
  simp

theorem eval_row_eq_product_quotient {a : ℕ} (ha : (a : ℚ) ≠ 0) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (coefficients2 : Fin (2 * F.radius8) × Fin k → ℚ) (n : ℕ) (q : ℚ[X])
    (hP : tripleForm F a coefficients2 = (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) * q) :
    normalizedNodeCoeff F a (F.cyclicNodeIndex c n) (n / k) coefficients2 =
      (∏ m ∈ (Finset.range n).filter (fun m => F.cyclicNodeIndex c m ≠ F.cyclicNodeIndex c n),
          (F.shiftedNodeLinearPoly a c m).eval (shiftedNode F a (F.cyclicNodeIndex c n))) /
        (ratNodePoly F).eval (shiftedNode F a (F.cyclicNodeIndex c n)) ^ (2 * F.radius8) * q.eval (shiftedNode F a (F.cyclicNodeIndex c n)) := by
  have heq : ∏ m ∈ (Finset.range n).filter (fun m => F.cyclicNodeIndex c m = F.cyclicNodeIndex c n), F.shiftedNodeLinearPoly a c m =
      (C (a : ℚ) * (Polynomial.X - C (shiftedNode F a (F.cyclicNodeIndex c n)))) ^ (n / k) := by
    rw [← card_rotate_same_eq_div F c n, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun m hm => by rw [linearFactor_eq_scaled_sub F ha, (Finset.mem_filter.1 hm).2]
  have hB : tripleForm F a coefficients2 = (Polynomial.X - C (shiftedNode F a (F.cyclicNodeIndex c n))) ^ (n / k) *
      (C ((a : ℚ) ^ (n / k)) * (∏ m ∈ (Finset.range n).filter (fun m => F.cyclicNodeIndex c m ≠ F.cyclicNodeIndex c n),
        F.shiftedNodeLinearPoly a c m) * q) := by
    rw [hP, ← Finset.prod_filter_mul_prod_filter_not (Finset.range n)
      (fun m => F.cyclicNodeIndex c m = F.cyclicNodeIndex c n), heq, _root_.mul_pow, C_pow]
    ring
  have h1 := (power_series_coeff_vanish_order F ha (hu _) coefficients2 hB).2
  rw [coeff_node_series F ha] at h1
  apply mul_left_cancel₀ (pow_ne_zero (n / k) ha)
  rw [h1]
  simp only [eval_mul, eval_C, eval_prod]
  ring

theorem combine_poly_coeffs {q : ℚ[X]} {e : ℕ} (hq : q.natDegree < e) :
    polynomialOfCoeffs5 (fun i : Fin e => q.coeff i) = q := by
  rw [polynomialOfCoeffs5, Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * Polynomial.X ^ i)]
  conv_rhs => rw [q.as_sum_range' e hq]
  simp [C_mul_X_pow_eq_monomial]

end Node

end NodeSeriesExpansion

namespace UniformNodeData

open NodeSeriesExpansion

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem exists_pivot_row_value {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.radius8))) : ∃ lam : ℚ,
      |lam| = (a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
          (∏ m ∈ (Finset.range n).filter (fun m => F.cyclicNodeIndex c m ≠ F.cyclicNodeIndex c n),
            |((F.node (F.cyclicNodeIndex c n) - F.node (F.cyclicNodeIndex c m) : ℤ) : ℚ)|) *
          ∏ v, |((F.u a (F.cyclicNodeIndex c n) v : ℤ) : ℚ)| ^ (-((2 * F.radius8 : ℕ) : ℤ)) ∧
      ∀ (f : Fin (k * (2 * F.radius8) - n) → ℚ) (coefficients2 : Fin (2 * F.radius8) × Fin k → ℚ),
        (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a).mulVec coefficients2 =
            (multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n) (k * (2 * F.radius8))).mulVec f →
          (∀ m : Fin (k * (2 * F.radius8)), (m : ℕ) < n → (F.binomialRowFactor a c).mulVec coefficients2 m = 0) ∧
            (F.binomialRowFactor a c).mulVec coefficients2 n = lam * (evalRow (F.rationalShiftedPoint a (F.cyclicNodeIndex c n)) (k * (2 * F.radius8) - n)).mulVec f () := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
      (∏ m ∈ (Finset.range n).filter (fun m => F.cyclicNodeIndex c m ≠ F.cyclicNodeIndex c n),
        ((F.node (F.cyclicNodeIndex c n) - F.node (F.cyclicNodeIndex c m) : ℤ) : ℚ)) *
      ∏ v, ((F.u a (F.cyclicNodeIndex c n) v : ℤ) : ℚ) ^ (-((2 * F.radius8 : ℕ) : ℤ)), ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Finset.abs_prod, Finset.abs_prod]
    simp only [abs_zpow]
  intro f coefficients2 hf
  have hP : tripleForm F a coefficients2 = (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) * polynomialOfCoeffs5 f := by
    refine Polynomial.ext fun r => ?_
    by_cases hr : r < k * (2 * F.radius8)
    · have := congrFun hf ⟨r, hr⟩
      rwa [scaled_interp_mulVec_eq_coeff, multMatrix_mulVec_eq_coeff] at this
    · have h1 := natDegree_interpPoly_lt F a coefficients2
      have h2 := natDegree_combinePoly_lt (by omega : 1 ≤ k * (2 * F.radius8) - n) f
      have h3 := natDegree_prod_linearFactor F ha' c n
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt]
      exact natDegree_mul_le.trans_lt (by omega)
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [binomialRowFactor_mulVec_eq]
    have hProdEq : tripleForm F a coefficients2 = (∏ i ∈ Finset.range (m : ℕ), F.shiftedNodeLinearPoly a c i) *
        (F.shiftedNodeLinearPoly a c (m : ℕ) * ((∏ i ∈ Finset.Ico ((m : ℕ) + 1) n, F.shiftedNodeLinearPoly a c i) * polynomialOfCoeffs5 f)) := by
      rw [hP, ← Finset.prod_range_mul_prod_Ico _ hm.le, Finset.prod_eq_prod_Ico_succ_bot hm]
      ring
    rw [eval_row_eq_product_quotient F ha' hu c coefficients2 (m : ℕ) _ hProdEq]
    simp [linearFactor_eval_shiftedNode F ha']
  · rw [binomialRowFactor_mulVec_eq, eval_row_eq_product_quotient F ha' hu c coefficients2 n _ hP]
    have hNodeEq : F.rationalShiftedPoint a (F.cyclicNodeIndex c n) =
        ((((a : ℤ) * F.node (F.cyclicNodeIndex c n) + 1 : ℤ) : ℚ), (((a : ℤ) : ℤ) : ℚ)) := rfl
    have hs : ((((a : ℤ) * F.node (F.cyclicNodeIndex c n) + 1 : ℤ) : ℚ)) / (((a : ℤ) : ℤ) : ℚ) =
        shiftedNode F a (F.cyclicNodeIndex c n) := by
      simp only [shiftedNode]
      push_cast
      field_simp
    rw [hNodeEq, evalRow_mulVec_eq_eval (by push_cast; exact ha'), hs, ratNodePoly_eval_shiftedNode F ha']
    have hU : ∏ v, ((F.u a (F.cyclicNodeIndex c n) v : ℤ) : ℚ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun v _ => Int.cast_ne_zero.2 (hu _ v)
    have hcard : ((Finset.range n).filter (fun m => F.cyclicNodeIndex c m ≠ F.cyclicNodeIndex c n)).card = n - n / k := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range (n : ℕ))
        (fun m => F.cyclicNodeIndex c m = F.cyclicNodeIndex c n)
      simp only [← ne_eq] at this
      rw [card_rotate_same_eq_div, Finset.card_range] at this
      omega
    have hProdFilter : ∏ m ∈ (Finset.range n).filter (fun m => F.cyclicNodeIndex c m ≠ F.cyclicNodeIndex c n),
        (F.shiftedNodeLinearPoly a c m).eval (shiftedNode F a (F.cyclicNodeIndex c n)) = (a : ℚ) ^ (n - n / k) *
          ∏ m ∈ (Finset.range n).filter (fun m => F.cyclicNodeIndex c m ≠ F.cyclicNodeIndex c n),
            ((F.node (F.cyclicNodeIndex c n) - F.node (F.cyclicNodeIndex c m) : ℤ) : ℚ) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m _ => by rw [linearFactor_eval_shiftedNode F ha']; push_cast; ring
    have hProductEq4 : ∏ v, ((F.u a (F.cyclicNodeIndex c n) v : ℤ) : ℚ) / (a : ℚ) =
        (∏ v, ((F.u a (F.cyclicNodeIndex c n) v : ℤ) : ℚ)) / (a : ℚ) ^ k := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hn : (n : ℕ) < k * (2 * F.radius8) := n.isLt
    have hDivLe : (n : ℕ) / k ≤ n := Nat.div_le_self _ _
    have hPowEq : (a : ℚ) ^ (2 * (n : ℕ) + 1 - (n : ℕ) / k) =
        (a : ℚ) ^ ((n : ℕ) - (n : ℕ) / k) * ((a : ℚ) ^ k) ^ (2 * F.radius8) /
          (a : ℚ) ^ (k * (2 * F.radius8) - n - 1) := by
      rw [eq_div_iff (pow_ne_zero _ ha'), ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [hProdFilter, hProductEq4, Finset.prod_zpow, hPowEq, _root_.zpow_neg, _root_.zpow_natCast, Int.cast_natCast, div_pow]
    field_simp

theorem exists_factor_of_prefix_vanish {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.radius8)) (coefficients2 : Fin (2 * F.radius8) × Fin k → ℚ)
    (h : ∀ m : Fin (k * (2 * F.radius8)), (m : ℕ) < n → (F.binomialRowFactor a c).mulVec coefficients2 m = 0) :
    ∃ f : Fin (k * (2 * F.radius8) - n) → ℚ, (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a).mulVec coefficients2 =
      (multMatrix (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) (k * (2 * F.radius8) - n) (k * (2 * F.radius8))).mulVec f := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key : ∀ n' ≤ n, ∃ q : ℚ[X], tripleForm F a coefficients2 = (∏ m ∈ Finset.range n', F.shiftedNodeLinearPoly a c m) * q := by
    intro n' hn'
    induction n' with
    | zero => exact ⟨tripleForm F a coefficients2, by simp⟩
    | succ n' ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have h0 := h ⟨n', by omega⟩ (by simp only; omega)
      rw [binomialRowFactor_mulVec_eq, eval_row_eq_product_quotient F ha' hu c coefficients2 n' q hq] at h0
      have hμ : ∏ m ∈ (Finset.range n').filter (fun m => F.cyclicNodeIndex c m ≠ F.cyclicNodeIndex c n'),
          (F.shiftedNodeLinearPoly a c m).eval (shiftedNode F a (F.cyclicNodeIndex c n')) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun m hm => by
          rw [linearFactor_eval_shiftedNode F ha']
          exact mul_ne_zero ha' (sub_ne_zero.2 (by exact_mod_cast F.inj.ne (Finset.mem_filter.1 hm).2.symm))
      have hRoot : q.IsRoot (shiftedNode F a (F.cyclicNodeIndex c n')) := by
        rcases mul_eq_zero.1 h0 with h1 | h1
        · exact absurd h1 (div_ne_zero hμ (pow_ne_zero _ (ratNodePoly_eval_shiftedNode_ne_zero F ha' (hu _))))
        · exact h1
      have hProductEq4 := mul_divByMonic_eq_iff_isRoot.2 hRoot
      refine ⟨C (a : ℚ)⁻¹ * (q /ₘ (Polynomial.X - C (shiftedNode F a (F.cyclicNodeIndex c n')))), ?_⟩
      rw [Finset.prod_range_succ, hq, linearFactor_eq_scaled_sub F ha']
      conv_lhs => rw [← hProductEq4]
      rw [show ∀ L d : ℚ[X], L * ((Polynomial.X - C (shiftedNode F a (F.cyclicNodeIndex c n'))) * d) =
          L * (C (a : ℚ) * (Polynomial.X - C (shiftedNode F a (F.cyclicNodeIndex c n')))) * (C (a : ℚ)⁻¹ * d) from fun L d => by
        rw [show L * (C (a : ℚ) * (Polynomial.X - C (shiftedNode F a (F.cyclicNodeIndex c n')))) * (C (a : ℚ)⁻¹ * d) =
          L * ((Polynomial.X - C (shiftedNode F a (F.cyclicNodeIndex c n'))) * d) * C ((a : ℚ) * (a : ℚ)⁻¹) by rw [C_mul]; ring,
          mul_inv_cancel₀ ha', C_1, mul_one]]
  obtain ⟨q, hq⟩ := key n le_rfl
  by_cases hRoot : q = 0
  · refine ⟨0, funext fun r => ?_⟩
    rw [scaled_interp_mulVec_eq_coeff, hq, hRoot, mul_zero, coeff_zero, Matrix.mulVec_zero, Pi.zero_apply]
  · have hDegLt : q.natDegree < k * (2 * F.radius8) - n := by
      have h1 := natDegree_interpPoly_lt F a coefficients2
      rw [hq, natDegree_mul (prod_linearFactor_ne_zero F ha' c n) hRoot, natDegree_prod_linearFactor F ha' c n] at h1
      omega
    refine ⟨fun i => q.coeff i, funext fun r => ?_⟩
    rw [scaled_interp_mulVec_eq_coeff, multMatrix_mulVec_eq_coeff, combine_poly_coeffs hDegLt, hq]

end UniformNodeData

end ZetaTheory.Probabilistic
