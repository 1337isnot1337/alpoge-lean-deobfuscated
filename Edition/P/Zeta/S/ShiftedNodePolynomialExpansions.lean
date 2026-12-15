/- Reading edition
Expresses interpolation matrix products as polynomial coefficients and factors the Taylor
expansion at shifted nodes using explicit inverse power series with binomial coefficients.
-/

module

public import P.Zeta.C.CyclicBinomialJetConstraints

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace NodeSeriesExpansion

def inverseLinearPower (t : ℚ) (i : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (t⁻¹ ^ i) * PowerSeries.rescale (-t⁻¹) (PowerSeries.mk 1 ^ i)

theorem linear_pow_mul_inverseLinearPower {t : ℚ} (ht : t ≠ 0) (i : ℕ) :
    (PowerSeries.C t + PowerSeries.X) ^ i * inverseLinearPower t i = 1 := by
  have h1 : PowerSeries.C t + PowerSeries.X =
      PowerSeries.C t * PowerSeries.rescale (-t⁻¹) (1 - PowerSeries.X) := by
    rw [map_sub, map_one, PowerSeries.rescale_X, mul_sub, mul_one, ← mul_assoc, ← map_mul,
      mul_neg, mul_inv_cancel₀ ht, map_neg, map_one]
    ring
  rw [h1, inverseLinearPower, _root_.mul_pow, ← map_pow, ← map_pow]
  calc _ = PowerSeries.C (t ^ i * t⁻¹ ^ i) *
        PowerSeries.rescale (-t⁻¹) ((1 - PowerSeries.X) ^ i * PowerSeries.mk 1 ^ i) := by
        rw [map_mul, map_mul]; ring
    _ = 1 := by
        rw [← _root_.mul_pow, ← _root_.mul_pow, mul_inv_cancel₀ ht, mul_comm (1 - PowerSeries.X),
          PowerSeries.mk_one_mul_one_sub_eq_one]
        simp

theorem coeff_inverseLinearPower (t : ℚ) {i : ℕ} (hi : 1 ≤ i) (o : ℕ) :
    PowerSeries.coeff o (inverseLinearPower t i) =
      (-1) ^ o * ((i + o - 1).choose o : ℚ) * t ^ (-((i + o : ℕ) : ℤ)) := by
  obtain ⟨d, rfl⟩ : ∃ d, i = d + 1 := ⟨i - 1, by omega⟩
  rw [inverseLinearPower, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk,
    show d + 1 + o - 1 = d + o by omega, Nat.choose_symm_add, _root_.zpow_neg, _root_.zpow_natCast, ← _root_.inv_pow,
    pow_add, _root_.neg_pow]
  ring

def polynomialOfCoeffs5 {e : ℕ} (f : Fin e → ℚ) : ℚ[X] := ∑ i : Fin e, C (f i) * Polynomial.X ^ (i : ℕ)

theorem natDegree_combinePoly_lt {e : ℕ} (he : 1 ≤ e) (f : Fin e → ℚ) : (polynomialOfCoeffs5 f).natDegree < e := by
  by_cases h : polynomialOfCoeffs5 f = 0
  · rw [h, natDegree_zero]; omega
  · exact (natDegree_lt_iff_degree_lt h).2 (degree_sum_fin_lt f)

theorem multMatrix_mulVec_eq_coeff (q : ℚ[X]) {e e' : ℕ} (f : Fin e → ℚ) (r : Fin e') :
    (multMatrix q e e').mulVec f r = (q * polynomialOfCoeffs5 f).coeff r := by
  simp only [Matrix.mulVec, dotProduct, multMatrix, polynomialOfCoeffs5, Finset.mul_sum, finset_sum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem evalRow_mulVec_eq_eval {x y : ℚ} (hy : y ≠ 0) {e : ℕ} (f : Fin e → ℚ) :
    (evalRow (x, y) e).mulVec f () = y ^ (e - 1) * (polynomialOfCoeffs5 f).eval (x / y) := by
  simp only [Matrix.mulVec, dotProduct, evalRow, polynomialOfCoeffs5, eval_finset_sum, eval_mul, eval_C,
    eval_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : y ^ (e - 1) = y ^ (e - 1 - i) * y ^ (i : ℕ) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hi, div_pow]
  field_simp

section Node

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

def ratNodePolyExcept (v : Fin k) : ℚ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - C (F.node w : ℚ))

def ratNodePoly : ℚ[X] := ∏ w, (Polynomial.X - C (F.node w : ℚ))

theorem ratNodePoly_factor (v : Fin k) : ratNodePoly F = (Polynomial.X - C (F.node v : ℚ)) * ratNodePolyExcept F v :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm

def tripleForm (a : ℕ) (coefficients2 : Fin (2 * F.radius8) × Fin k → ℚ) : ℚ[X] :=
  ∑ rowIndex : Fin (2 * F.radius8) × Fin k, C ((a : ℚ) ^ (-((2 * F.radius8 - rowIndex.1 : ℕ) : ℤ)) * coefficients2 rowIndex) *
    ((Polynomial.X - C (F.node rowIndex.2 : ℚ)) ^ (rowIndex.1 : ℕ) * ratNodePolyExcept F rowIndex.2 ^ (2 * F.radius8))

theorem scaled_interp_mulVec_eq_coeff (a : ℕ) (coefficients2 : Fin (2 * F.radius8) × Fin k → ℚ) (r : Fin (k * (2 * F.radius8))) :
    (intMatrixCast ℚ F.nodeInterpolationMatrix * F.extendedDegree a).mulVec coefficients2 r = (tripleForm F a coefficients2).coeff r := by
  have hMapEq : ∀ rowIndex : Fin (2 * F.radius8) × Fin k,
      (((Polynomial.X - C (F.node rowIndex.2)) ^ (rowIndex.1 : ℕ) * F.nodePolyExcept2 rowIndex.2 ^ (2 * F.radius8) : ℤ[X]).map (Int.castRingHom ℚ)) =
        (Polynomial.X - C (F.node rowIndex.2 : ℚ)) ^ (rowIndex.1 : ℕ) * ratNodePolyExcept F rowIndex.2 ^ (2 * F.radius8) := by
    intro rowIndex
    simp [UniformNodeData.nodePolyExcept2, ratNodePolyExcept, Polynomial.map_prod]
  rw [← Matrix.mulVec_mulVec]
  have hd : (F.extendedDegree a).mulVec coefficients2 = fun rowIndex => (a : ℚ) ^ (-((2 * F.radius8 - rowIndex.1 : ℕ) : ℤ)) * coefficients2 rowIndex := by
    funext rowIndex
    simp [UniformNodeData.extendedDegree, Matrix.mulVec_diagonal]
  rw [hd]
  simp only [Matrix.mulVec, dotProduct, tripleForm, finset_sum_coeff, coeff_C_mul]
  refine Finset.sum_congr rfl fun rowIndex _ => ?_
  rw [← hMapEq rowIndex, coeff_map]
  simp only [intMatrixCast, Matrix.map_apply, UniformNodeData.nodeInterpolationMatrix, Matrix.of_apply, eq_intCast]
  ring

theorem natDegree_interpPoly_lt (a : ℕ) (coefficients2 : Fin (2 * F.radius8) × Fin k → ℚ) :
    (tripleForm F a coefficients2).natDegree < k * (2 * F.radius8) := by
  have hpi : ∀ v, (ratNodePolyExcept F v).natDegree ≤ k - 1 := by
    intro v
    refine (natDegree_prod_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun w _ => natDegree_X_sub_C (F.node w : ℚ), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hR := F.one_le_radius
  have hk := F.two_le
  have hle : (tripleForm F a coefficients2).natDegree ≤ (2 * F.radius8 - 1) + 2 * F.radius8 * (k - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun rowIndex _ => ?_
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (add_le_add ?_ ?_))
    · refine natDegree_pow_le.trans ?_
      rw [natDegree_X_sub_C, mul_one]
      omega
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hpi rowIndex.2))
  have h2 : k * (2 * F.radius8) = 2 * F.radius8 * (k - 1) + 2 * F.radius8 := by
    obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [h2]
  generalize 2 * F.radius8 * (k - 1) = M at hle ⊢
  omega

def shiftedNode (a : ℕ) (w : Fin k) : ℚ := F.node w + (a : ℚ)⁻¹

theorem linearFactor_eq_scaled_sub {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (m : ℕ) :
    F.shiftedNodeLinearPoly a c m = C (a : ℚ) * (Polynomial.X - C (shiftedNode F a (F.cyclicNodeIndex c m))) := by
  rw [UniformNodeData.shiftedNodeLinearPoly, shiftedNode, mul_sub, ← C_mul, mul_add, mul_inv_cancel₀ ha]

theorem linearFactor_eval_shiftedNode {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (m : ℕ) (w : Fin k) :
    (F.shiftedNodeLinearPoly a c m).eval (shiftedNode F a w) = a * ((F.node w : ℚ) - F.node (F.cyclicNodeIndex c m)) := by
  rw [UniformNodeData.shiftedNodeLinearPoly, shiftedNode]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  rw [mul_add, mul_inv_cancel₀ ha]
  ring

theorem natDegree_prod_linearFactor {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (n : ℕ) :
    (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m).natDegree = n := by
  rw [natDegree_prod _ _ (fun m _ => ?_)]
  · have h1 : ∀ m ∈ Finset.range n, (F.shiftedNodeLinearPoly a c m).natDegree = 1 := fun m _ => by
      rw [linearFactor_eq_scaled_sub F ha, natDegree_C_mul ha, natDegree_X_sub_C]
    rw [Finset.sum_congr rfl h1]
    simp
  · rw [linearFactor_eq_scaled_sub F ha]
    exact mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero _)

theorem prod_linearFactor_ne_zero {a : ℕ} (ha : (a : ℚ) ≠ 0) (c : Fin k) (n : ℕ) :
    (∏ m ∈ Finset.range n, F.shiftedNodeLinearPoly a c m) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun m _ => by
    rw [linearFactor_eq_scaled_sub F ha]
    exact mul_ne_zero (C_ne_zero.2 ha) (X_sub_C_ne_zero _)

theorem shiftedNode_sub_eq_u_div {a : ℕ} (ha : (a : ℚ) ≠ 0) (w v : Fin k) :
    shiftedNode F a w - F.node v = (F.u a w v : ℚ) / a := by
  simp only [shiftedNode, UniformNodeData.u]
  push_cast
  field_simp
  ring

theorem ratNodePoly_eval_shiftedNode {a : ℕ} (ha : (a : ℚ) ≠ 0) (w : Fin k) :
    (ratNodePoly F).eval (shiftedNode F a w) = ∏ v, (F.u a w v : ℚ) / a := by
  rw [ratNodePoly, eval_prod]
  exact Finset.prod_congr rfl fun v _ => by rw [eval_sub, eval_X, eval_C, shiftedNode_sub_eq_u_div F ha]

theorem ratNodePoly_eval_shiftedNode_ne_zero {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0) :
    (ratNodePoly F).eval (shiftedNode F a w) ≠ 0 := by
  rw [ratNodePoly_eval_shiftedNode F ha]
  exact Finset.prod_ne_zero_iff.2 fun v _ => div_ne_zero (Int.cast_ne_zero.2 (hu v)) ha

def shift (s : ℚ) : ℚ[X] →+* PowerSeries ℚ :=
  Polynomial.coeToPowerSeries.ringHom.comp (taylorAlgHom s).toRingHom

theorem shift_eq_coe_taylor (s : ℚ) (p : ℚ[X]) : shift s p = ((taylor s p : ℚ[X]) : PowerSeries ℚ) := rfl

theorem shift_const (s r : ℚ) : shift s (C r) = PowerSeries.C r := by
  rw [shift_eq_coe_taylor, taylor_C, Polynomial.coe_C]

theorem shift_X_sub_C (s r : ℚ) :
    shift s (Polynomial.X - C r) = PowerSeries.C (s - r) + PowerSeries.X := by
  rw [map_sub, shift_const, shift_eq_coe_taylor, taylor_X, Polynomial.coe_add, Polynomial.coe_X,
    Polynomial.coe_C, map_sub]
  ring

theorem constant_coeff_shift2 (s : ℚ) (p : ℚ[X]) :
    PowerSeries.constantCoeff (shift s p) = p.eval s := by
  rw [shift_eq_coe_taylor, Polynomial.constantCoeff_coe, taylor_coeff_zero]

def normalizedNodeCoeff (a : ℕ) (w : Fin k) (o : ℕ) (coefficients2 : Fin (2 * F.radius8) × Fin k → ℚ) : ℚ :=
  ∑ rowIndex : Fin (2 * F.radius8) × Fin k, (-1 : ℚ) ^ o * ((2 * F.radius8 - rowIndex.1 + o - 1).choose o : ℚ) *
    (F.u a w rowIndex.2 : ℚ) ^ (-((2 * F.radius8 - rowIndex.1 + o : ℕ) : ℤ)) * coefficients2 rowIndex

theorem binomialRowFactor_mulVec_eq (a : ℕ) (c : Fin k) (coefficients2 : Fin (2 * F.radius8) × Fin k → ℚ)
    (n : Fin (k * (2 * F.radius8))) : (F.binomialRowFactor a c).mulVec coefficients2 n = normalizedNodeCoeff F a (F.cyclicNodeIndex c n) (n / k) coefficients2 := by
  simp only [Matrix.mulVec, dotProduct, UniformNodeData.binomialRowFactor, Matrix.of_apply, normalizedNodeCoeff]

def nodeSeries (a : ℕ) (w : Fin k) (coefficients2 : Fin (2 * F.radius8) × Fin k → ℚ) : PowerSeries ℚ :=
  ∑ rowIndex : Fin (2 * F.radius8) × Fin k, PowerSeries.C ((a : ℚ) ^ (-((2 * F.radius8 - rowIndex.1 : ℕ) : ℤ)) * coefficients2 rowIndex) *
    inverseLinearPower ((F.u a w rowIndex.2 : ℚ) / a) (2 * F.radius8 - rowIndex.1)

theorem coeff_node_series {a : ℕ} (ha : (a : ℚ) ≠ 0) (w : Fin k) (coefficients2 : Fin (2 * F.radius8) × Fin k → ℚ)
    (o : ℕ) : PowerSeries.coeff o (nodeSeries F a w coefficients2) = (a : ℚ) ^ o * normalizedNodeCoeff F a w o coefficients2 := by
  rw [nodeSeries, map_sum, normalizedNodeCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rowIndex _ => ?_
  have hi : 1 ≤ 2 * F.radius8 - rowIndex.1 := by omega
  have hPowMul : (a : ℚ) ^ (-((2 * F.radius8 - rowIndex.1 : ℕ) : ℤ)) * (a : ℚ) ^ (((2 * F.radius8 - rowIndex.1 + o : ℕ) : ℤ)) =
      (a : ℚ) ^ o := by
    rw [← _root_.zpow_add₀ ha, ← _root_.zpow_natCast]
    congr 1
    push_cast
    ring
  rw [PowerSeries.coeff_C_mul, coeff_inverseLinearPower _ hi, div_eq_mul_inv, _root_.mul_zpow, _root_.inv_zpow', neg_neg, ← hPowMul]
  ring

theorem factor_pow_of_mul_inverse (c T P I : PowerSeries ℚ) {j i R : ℕ} (hR : R = j + i) (h : T ^ i * I = 1) :
    c * (T ^ j * P ^ R) = (T * P) ^ R * (c * I) := by
  subst hR
  linear_combination (-(c * (T ^ j * P ^ (j + i)))) * h

theorem shift_eq_shift_pow_mul_node_series {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0)
    (coefficients2 : Fin (2 * F.radius8) × Fin k → ℚ) :
    shift (shiftedNode F a w) (tripleForm F a coefficients2) = shift (shiftedNode F a w) (ratNodePoly F ^ (2 * F.radius8)) * nodeSeries F a w coefficients2 := by
  rw [tripleForm, map_sum, nodeSeries, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rowIndex _ => ?_
  have ht : (F.u a w rowIndex.2 : ℚ) / a ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 (hu rowIndex.2)) ha
  have key := linear_pow_mul_inverseLinearPower ht (2 * F.radius8 - rowIndex.1)
  rw [ratNodePoly_factor F rowIndex.2]
  simp only [map_mul, map_pow, shift_X_sub_C, shift_const, shiftedNode_sub_eq_u_div F ha]
  exact factor_pow_of_mul_inverse _ _ _ _ (by omega) key

end Node

end NodeSeriesExpansion

end ZetaTheory.Probabilistic
