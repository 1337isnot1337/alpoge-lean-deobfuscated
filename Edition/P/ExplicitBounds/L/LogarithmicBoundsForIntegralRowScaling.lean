/- Reading edition
Expresses finite logarithmic shifts through valuations and bounds the aggregate
logarithmic contribution of linear forms after scaling their rows to integral
coefficients.
-/

import P.ExplicitBounds.L.LocalShiftsAndFrameLogBounds
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem ord_mul_log_place_norm_eq_neg_log (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) :
    (finiteLogShift v y : ℝ) * Real.log (placeNorm2 v) = -Real.log (v y) := by
  have hx : (⟨y, hyi⟩ : 𝓞 K) ≠ 0 := fun h => hy (by
    have h1 : y = ((0 : 𝓞 K) : K) := congrArg (fun z : 𝓞 K => (z : K)) h
    simpa using h1)
  obtain ⟨m, he⟩ : ∃ m : ℕ, v y * placeNorm2 v ^ m = 1 := ⟨_, by
    have h := FinitePlace.apply_mul_absNorm_pow_eq_one v hx
    push_cast at h
    exact h⟩
  have hN : 0 < Real.log (placeNorm2 v) := Real.log_pos (by linarith [two_le_place_norm v])
  have hNormPos : 0 < placeNorm2 v := by linarith [two_le_place_norm v]
  have hvPos : 0 < v y := FinitePlace.pos_iff.mpr hy
  have hWitness : Real.log (v y) = -((m : ℝ) * Real.log (placeNorm2 v)) := by
    have h1 := congrArg Real.log he
    rw [Real.log_mul hvPos.ne' (pow_pos hNormPos m).ne', Real.log_pow, Real.log_one] at h1
    linarith
  have hk : finiteLogShift v y = m := by
    unfold finiteLogShift
    rw [hWitness, neg_neg, mul_div_cancel_right₀ _ hN.ne']
    exact Nat.floor_natCast m
  rw [hk, hWitness, neg_neg]

theorem sum_log_scaled_forms_le_log_lhs_add {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (hIntegral36 : ∀ r j, IsIntegral ℤ (L' r j))
    (T : Finset (FinitePlace K))
    (matrixIndex2 : InfinitePlace K → Fin n → Fin R) (hSmulFixed5 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (matrixIndex2 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (hSmulFixed5 v i) ⬝ᵥ x ≠ 0) :
    logVolume (LocalFormMatrices.ofLinearForms L' T matrixIndex2 hSmulFixed5) (fun v i => finiteLogShift v (L' (hSmulFixed5 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (matrixIndex2 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T matrixIndex2 hSmulFixed5 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x) +
        n * Module.finrank ℚ K * c := by
  have hPlacePos : ∀ v : FinitePlace K, 0 < finiteNorm2 v x := fun v => finite_norm_pos v hx
  have hFiniteNormLeOne : ∀ v : FinitePlace K, finiteNorm2 v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => finite_place_le_one_of_integral2 v (hxi j)) zero_le_one
  have hMCastNeZero : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have hScaleDot : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have hInfLogLe : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (matrixIndex2 w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (matrixIndex2 w i) ⬝ᵥ x)) - Real.log (infiniteNorm2 w x)) +
        (w.mult : ℝ) * (n * (Real.log (infiniteNorm2 w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (matrixIndex2 w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (matrixIndex2 w i) ⬝ᵥ x)) - Real.log (infiniteNorm2 w x)) +
          (Real.log (infiniteNorm2 w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (matrixIndex2 w i) := by exact_mod_cast hm _
      rw [hScaleDot, map_mul, infinite_place_nat_cast,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (matrixIndex2 w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hFinLogLe : ∀ v ∈ T, -∑ i, (finiteLogShift v (L' (hSmulFixed5 v i) ⬝ᵥ x) : ℝ) * Real.log (placeNorm2 v) ≤
      ∑ i, (Real.log (v (L (hSmulFixed5 v i) ⬝ᵥ x)) - Real.log (finiteNorm2 v x)) := by
    intro v hWitness
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hy : 0 < v (L (hSmulFixed5 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v hWitness i)
    have hy0 : L' (hSmulFixed5 v i) ⬝ᵥ x ≠ 0 := by
      rw [hScaleDot]
      exact mul_ne_zero (hMCastNeZero _) (hT v hWitness i)
    have hy' : 0 < v (L' (hSmulFixed5 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr hy0
    have hle : v (L' (hSmulFixed5 v i) ⬝ᵥ x) ≤ v (L (hSmulFixed5 v i) ⬝ᵥ x) := by
      rw [hScaleDot, map_mul]
      exact mul_le_of_le_one_left (apply_nonneg v _)
        (finite_place_le_one_of_integral2 v (is_integral_nat_cast _))
    have h2 := ord_mul_log_place_norm_eq_neg_log v hy0 (is_integral_dot_product (fun j => hIntegral36 _ j) hxi)
    have h3 := Real.log_le_log hy' hle
    have h4 := Real.log_nonpos (hPlacePos v).le (hFiniteNormLeOne v)
    linarith
  have hInfSumLe := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hInfLogLe w
  have hSumLe := Finset.sum_le_sum hFinLogLe
  rw [Finset.sum_add_distrib] at hInfSumLe
  rw [Finset.sum_neg_distrib] at hSumLe
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm2 w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm2 w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm2 w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infiniteNorm2 w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have hMain := log_lhs_eq_sum_log_ratios L T matrixIndex2 hSmulFixed5 hx hI hT
  simp only [logVolume, LocalFormMatrices.ofLinearForms]
  rw [e1] at hInfSumLe
  linarith

end ArithBounds.SubspaceTheorem2
