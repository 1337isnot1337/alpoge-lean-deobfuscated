/- Reading edition
Computes inverse entries of determinant one matrices and base level vertex matrix entries,
proving vectors annihilated by Vandermonde type power relations vanish in high
coordinates.
-/

module

public import P.Zeta.H.HomogeneousEvaluationRules

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace ZetaTheory.GridApproximation.Scatter.BaseCaseKernel

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone ZetaTheory.GridApproximation.Scatter ZetaTheory.GridApproximation.Scatter.HomogeneousEvaluation
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

theorem inv_zero_one_of_det_one (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) : g⁻¹ 0 1 = -g 0 1 := by
  rw [Matrix.inv_def, hg, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  simp

theorem inv_one_one_of_det_one (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) : g⁻¹ 1 1 = g 0 0 := by
  rw [Matrix.inv_def, hg, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  simp

def firstRowKernelVector (E : h.ExpansionData k) (v : Fin k) : L × L :=
  (-algebraMap (𝓞 L) L (E.mappedLift v 0 1), algebraMap (𝓞 L) L (E.mappedLift v 0 0))

theorem baseEntry_row_zero (E : h.ExpansionData k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (expansionSize k 1)) :
    (toF (𝔽 := L) (vertexProduct E 1) * toF (𝔽 := L) (productPowerCoeffMatrix E 1)) (v, i) m =
      evalHomogenized (linearFactorProduct2 E ^ ((expansionSize k 1 - 1 - m) / k) * X ^ (m : ℕ)) (expansionSize k 1 - 1) (firstRowKernelVector E v) := by
  have hk : expansionSize k 1 - 1 + 1 = expansionSize k 1 := by have := m.isLt; omega
  rw [toF, toF, ← (Matrix.map_mul (f := algebraMap (𝓞 L) L)), Matrix.map_apply, Matrix.mul_apply, evalHomogenized, hk,
    ← Fin.sum_univ_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, vertexProduct, productPowerCoeffMatrix, hi, coeff_zero_eq_eval_zero]
  simp only [eval_mul, eval_pow, LocalModels.linearForm, eval_add, eval_C, eval_X, mul_zero, zero_add]
  rw [inv_zero_one_of_det_one _ (E.one v), inv_one_one_of_det_one _ (E.one v)]
  have hcoe : ∀ x : 𝓞 L, ((x : 𝓞 L) : L) = algebraMap (𝓞 L) L x := fun _ => rfl
  simp only [firstRowKernelVector, map_mul, map_pow, map_neg, hcoe]
  ring

theorem baseEntry_low_eq_zero (E : h.ExpansionData k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (expansionSize k 1))
    (hm : (m : ℕ) < k) : (toF (𝔽 := L) (vertexProduct E 1) * toF (𝔽 := L) (productPowerCoeffMatrix E 1)) (v, i) m = 0 := by
  rw [baseEntry_row_zero E v i hi m]
  have hj : (expansionSize k 1 - 1 - m) / k = 1 :=
    Nat.div_eq_of_lt_le (by simp only [expansionSize]; omega) (by simp only [expansionSize]; omega)
  have e : expansionSize k 1 - 1 = (Finset.univ : Finset (Fin k)).card + (expansionSize k 1 - 1 - k) := by
    simp only [Finset.card_univ, Fintype.card_fin, expansionSize]; omega
  have hd : (X ^ (m : ℕ) : (𝓞 L)[X]).natDegree ≤ expansionSize k 1 - 1 - k :=
    (natDegree_X_pow_le _).trans (by simp only [expansionSize]; omega)
  rw [hj, pow_one, e, show linearFactorProduct2 E = ∏ w, (C (E.mappedLift w 0 0) * X + C (E.mappedLift w 0 1)) from rfl,
    homogeneousEval_prod_linear_mul _ _ _ _ _ hd]
  rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
  have hcoe : ∀ x : 𝓞 L, ((x : 𝓞 L) : L) = algebraMap (𝓞 L) L x := fun _ => rfl
  simp only [firstRowKernelVector, hcoe]
  ring

theorem baseEntry_high_eq_pow (E : h.ExpansionData k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (expansionSize k 1))
    (hm : k ≤ (m : ℕ)) : (toF (𝔽 := L) (vertexProduct E 1) * toF (𝔽 := L) (productPowerCoeffMatrix E 1)) (v, i) m =
      (firstRowKernelVector E v).1 ^ (m : ℕ) * (firstRowKernelVector E v).2 ^ (expansionSize k 1 - 1 - m) := by
  rw [baseEntry_row_zero E v i hi m]
  have hMLt := m.isLt
  have hj : (expansionSize k 1 - 1 - m) / k = 0 := Nat.div_eq_of_lt (by simp only [expansionSize] at *; omega)
  rw [hj, pow_zero, one_mul, homogeneousEval_X_pow _ _ (by omega)]

theorem eq_zero_of_power_relations (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) (x : Fin (expansionSize k 1) → h.W.M.W)
    (hx : ∀ v, ∑ m : Fin (expansionSize k 1), (if (m : ℕ) < k then (0 : L) else
      (firstRowKernelVector E v).1 ^ (m : ℕ) * (firstRowKernelVector E v).2 ^ (expansionSize k 1 - 1 - m)) • x m = 0)
    (m : Fin (expansionSize k 1)) (hm : k ≤ (m : ℕ)) : x m = 0 := by
  classical
  have hMLt : (m : ℕ) < 2 * k := by have := m.isLt; simpa [expansionSize] using this
  have hc : ∀ v, algebraMap (𝓞 L) L (E.mappedLift v 0 1) ≠ 0 := by
    intro v hWitness
    apply h₀.2 v
    simp only [LocalModels.Data2.ratio_scalar_descends, E.cast v, toF, Matrix.map_apply, hWitness, mul_zero, zero_add, mul_one]
  have hb : ∀ v, (firstRowKernelVector E v).1 ≠ 0 := fun v => neg_ne_zero.2 (hc v)
  have hinj : Function.Injective fun v => (firstRowKernelVector E v).2 / (firstRowKernelVector E v).1 := by
    intro v w hvw
    by_contra hNonzero
    apply E.pairwise_first_rows_independent hNonzero
    simp only at hvw
    rw [div_eq_div_iff (hb v) (hb w)] at hvw
    simp only [firstRowKernelVector] at hvw
    simp only [E.cast v, E.cast w, toF, Matrix.map_apply]
    linear_combination -hvw
  rw [← Module.forall_dual_apply_eq_zero_iff L (x m)]
  intro φ
  set N := expansionSize k 1 - 1 with hN
  let Q : L[X] := ∑ m' : Fin (expansionSize k 1), C (if (m' : ℕ) < k then 0 else φ (x m')) * X ^ (N - m')
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hinj (fun v => ?_) ?_
    · have hWitness := congrArg φ (hx v)
      rw [map_sum, map_zero] at hWitness
      simp only [map_smul, smul_eq_mul] at hWitness
      have hPowNeZero : (firstRowKernelVector E v).1 ^ N ≠ 0 := pow_ne_zero _ (hb v)
      refine (mul_eq_zero.1 ?_).resolve_left hPowNeZero
      rw [eval_finset_sum, Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun m' _ => ?_) hWitness
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      split_ifs with h1
      · simp
      · obtain ⟨j, hj⟩ : ∃ j, N = m' + j := ⟨N - m', by have := m'.isLt; simp only [hN, expansionSize] at *; omega⟩
        have hbv := hb v
        rw [hj, Nat.add_sub_cancel_left, pow_add, div_pow]
        field_simp
    · rw [Fintype.card_fin]
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := k - 1) fun m' _ => ?_) (by omega)
      split_ifs with h1
      · simp
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := m'.isLt; simp only [hN, expansionSize] at *; omega)
  have hQCoeff : Q.coeff (N - m) = φ (x m) := by
    simp only [Q, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m]
    · rw [if_pos rfl, if_neg (not_lt.2 hm)]
    · intro m' _ hNonzero
      rw [if_neg]
      intro heq
      apply hNonzero
      ext
      have := m'.isLt
      simp only [hN, expansionSize] at *
      omega
    · simp
  rw [← hQCoeff, hQ, coeff_zero]

end ZetaTheory.GridApproximation.Scatter.BaseCaseKernel
