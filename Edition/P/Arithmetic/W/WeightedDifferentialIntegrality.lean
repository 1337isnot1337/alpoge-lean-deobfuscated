/- Reading edition
Establishes integrality of weighted differential expressions and shows that a unit
corrected fourth power forces the relevant ratio to have order zero or eight.
-/

import P.Arithmetic.Q.QuadrilateralWeightedWronskianBounds

noncomputable section
namespace ArithmeticCore.QuadrilateralBound.WeightedWronskian
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples Equiv

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {v : Valuation F Γ}
  {b : Fin 4 → F} {κ t : F}

section
variable {σ : Type} [SetLike σ F] [SubringClass σ F] {O : σ} (hD : ∀ g ∈ O, D g ∈ O) (hl : lam D b ∈ O)
  (ho : firstPairLogDeriv D b ∈ O) (hκ : κ ∈ O) (h7 : (7 : F)⁻¹ ∈ O) (hw : wt b ∈ O)
include hD hl ho hκ h7 hw in
omit [CharZero F] in
theorem weighted_fourth_powers_mem : weightedFourthPower D b ∈ O ∧ weightedCorrectedFourthPower D b κ ∈ O := by
  have a1 := hD _ hl
  have a2 := hD _ ho
  simp only [weightedFourthPower, weightedCorrectedFourthPower, differentialForm, quadraticCorrection, div_eq_mul_inv]
  exact ⟨by vr, by vr⟩
end

omit [CharZero F] in
theorem weighted_forms_mem_subalgebra {R : Subalgebra K F} [CharZero K] (hD : ∀ g ∈ R, D g ∈ R) (hb : ∀ i, b i ∈ R ∧ (b i)⁻¹ ∈ R)
    (hκ : κ ∈ R) : (firstPairLogDeriv D b + κ) ^ 7 ∈ R ∧ weightedSeventhPower D b κ ∈ R ∧ weightedFourthPower D b ∈ R ∧ weightedCorrectedFourthPower D b κ ∈ R := by
  have r : ∀ i j, b i / b j ∈ R := fun i j => div_eq_mul_inv (b i) _ ▸ mul_mem (hb i).1 (hb j).2
  have o : ∀ i j, logDeriv2 D (b i / b j) ∈ R := fun i j => by
    rw [logDeriv2, div_eq_mul_inv (D _), inv_div]; exact mul_mem (hD _ (r i j)) (r j i)
  have a : (firstPairLogDeriv D b + κ) ^ 7 ∈ R := pow_mem (add_mem (o 0 1) hκ) 7
  refine ⟨a, ?_, weighted_fourth_powers_mem hD (o 1 3) (o 0 1) hκ (by simpa only [map_inv₀, map_ofNat] using R.algebraMap_mem (7 : K)⁻¹) ?_⟩
  · rw [weightedSeventhPower, div_eq_mul_inv (_ * _), inv_div]
    exact mul_mem (mul_mem (mul_mem (r 0 3) (r 1 3)) (r 3 2)) a
  · rw [wt, div_eq_mul_inv (_ ^ 2), ← inv_pow, inv_div]
    exact mul_mem (r 0 1) (mul_mem (pow_mem (r 1 3) 2) (pow_mem (r 3 2) 3))

variable (hWitness : IsGeometricValuation K v) (ht : secondaryOrder (v t) = 1) (hE : ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring)
  (hb : ∀ i, b i ≠ 0) (hκ : κ ∈ v.valuationSubring)

include hE in
omit [CharZero F] in
theorem log_deriv_mem_of_valuation_one {g : F} (h : v g = 1) : logDeriv2 D g ∈ v.valuationSubring := by
  rw [logDeriv2, div_eq_mul_inv]; exact mul_mem (hE g h.le) (inv_mem_valuation_subring_of_eq_one h)

include hWitness ht hE hb hκ
omit [CharZero F] in
theorem weighted_seventh_power_le_one (h2 : v (b 2 / b 3) = 1) (h : ∀ i, secondaryOrder (v (b i / b 3)) = 0 ∨ 7 ≤ secondaryOrder (v (b i / b 3))) :
    v (weightedSeventhPower D b κ) ≤ 1 := by
  have n := fun i => div_ne_zero (hb i) (hb 3)
  have p := fun i => uniformizer_and_log_deriv_bounds (E := D) hWitness ht hE (n i) (Int.toNat_of_nonneg (by have := h i; omega)).symm
  have le : ∀ i, v (b i / b 3) ≤ 1 := fun i => (valuation_le_one_iff_order_nonneg2 hWitness).2 (by have := h i; omega)
  have e : firstPairLogDeriv D b = logDeriv2 D (b 0 / b 3) - logDeriv2 D (b 1 / b 3) := by
    rw [firstPairLogDeriv, log_deriv_div4 (hb 0) (hb 1), log_deriv_div4 (hb 0) (hb 3), log_deriv_div4 (hb 1) (hb 3)]; ring
  have a : v (t * (firstPairLogDeriv D b + κ)) ≤ 1 := by
    rw [e, mul_add, mul_sub]
    exact (add_mem (sub_mem (p 0).2.2.2.1 (p 1).2.2.2.1) (mul_mem (p 0).1.le hκ) : _ ∈ v.valuationSubring)
  have hundred_le_lam : ∀ i, 7 ≤ secondaryOrder (v (b i / b 3)) → v (b i / b 3) * v (firstPairLogDeriv D b + κ) ^ 7 ≤ 1 := fun i z => by
    rw [(p i).2.1]
    refine (mul_le_mul' (pow_le_pow_of_le_one zero_le' (p i).1.le (show 7 ≤ _ by omega)) le_rfl).trans ?_
    rw [← mul_pow, ← map_mul]
    exact pow_le_one₀ zero_le' a
  rw [weightedSeventhPower, map_mul, map_div₀ v (_ * _), map_mul, map_pow, h2, div_one]
  rcases h 0 with z0 | z0
  · rw [mul_assoc]
    refine mul_le_one' (le 0) ((h 1).elim (fun hOneLeZ2 => mul_le_one' (le 1) (pow_le_one₀ zero_le' ?_)) (hundred_le_lam 1))
    rw [e]
    exact (add_mem (sub_mem (log_deriv_mem_of_valuation_one hE (valuation_eq_one_of_order_eq_zero hWitness (n 0) z0)) (log_deriv_mem_of_valuation_one hE (valuation_eq_one_of_order_eq_zero hWitness (n 1) hOneLeZ2))) hκ :
      _ ∈ v.valuationSubring)
  · rw [mul_right_comm]
    exact mul_le_one' (hundred_le_lam 0 z0) (le 1)

theorem corrected_fourth_bound_and_order_cases (h1 : v (b 1 / b 3) = 1) (h2 : v (b 2 / b 3) = 1)
    (h : secondaryOrder (v (b 0 / b 1)) = 0 ∨ 7 ≤ secondaryOrder (v (b 0 / b 1))) : v (weightedCorrectedFourthPower D b κ) ≤ 1 ∧
    (v (weightedCorrectedFourthPower D b κ) = 1 → secondaryOrder (v (b 0 / b 1)) = 0 ∨ secondaryOrder (v (b 0 / b 1)) = 8) ∧
    (secondaryOrder (v (b 0 / b 1)) = 8 → v (lam D b) = 1 → (∃ c : K, v (b 1 / b 3 - algebraMap K F c) < 1) →
      v (differentialForm D b 1 - quadraticCorrection D b κ - hNonneg7 D b) < v (hNonneg7 D b)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, secondaryOrder (v (b 0 / b 1)) = m := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  have hStepAux5 := div_ne_zero (hb 0) (hb 1)
  have l : lam D b ∈ v.valuationSubring := log_deriv_mem_of_valuation_one hE h1
  have l' := hE _ l
  have inv_seven_mem_valuation_subring : (7 : F)⁻¹ ∈ v.valuationSubring := by simpa using natCast_inv_mem_valuationSubring hWitness 7
  obtain ⟨a1, a2, a3⟩ := lead hWitness ht hE hStepAux5 hm (X := differentialForm D b 1 - quadraticCorrection D b κ) l
    (show lam D b ^ 2 - D (lam D b) - 12 * 7⁻¹ * lam D b * κ ∈ _ by vr)
    (show -(6 * 7⁻¹ * lam D b * κ ^ 2) ∈ _ by vr) (by simp only [differentialForm, quadraticCorrection, firstPairLogDeriv]; ring) (by omega)
  have e : v (weightedCorrectedFourthPower D b κ) = v (b 0 / b 1 * (differentialForm D b 1 - quadraticCorrection D b κ) ^ 4) := by
    rw [weightedCorrectedFourthPower, wt, map_mul, map_mul, map_div₀ v (_ ^ 2), map_pow, map_pow v _ 3, h1, h2, map_mul]; simp
  rw [e, hm]
  refine ⟨a1, fun z => (Classical.em (m = 0)).imp (by omega) fun y => by have := a2 y z; omega, ?_⟩
  rintro hSecondBound3 l1 ⟨c, hc⟩
  obtain rfl : m = 8 := by omega
  refine (a3 rfl (.inl ?_)).1
  have d1 : v (D (b 1 / b 3 - algebraMap K F c)) = 1 := by
    rw [lam, logDeriv2, map_div₀, h1, div_one] at l1
    rwa [map_sub, D.map_algebraMap, sub_zero]
  generalize b 1 / b 3 - algebraMap K F c = s at hc d1
  have s0 : s ≠ 0 := fun z => by simp [z] at d1
  have t0 : t ≠ 0 := fun z => by simp [z, valuation_order_zero3] at ht
  have hUnitPoint := (valuation_le_one_iff_order_nonneg2 hWitness).1 hc.le
  have s1 : secondaryOrder (v s) = 1 := by
    have p : v (t * logDeriv2 D s) ≤ 1 := (uniformizer_and_log_deriv_bounds (E := D) hWitness ht hE s0 (Int.toNat_of_nonneg hUnitPoint).symm).2.2.2.1
    rw [logDeriv2, map_mul, map_div₀, d1, mul_one_div, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 s0)),
      valuation_le_iff_order_ge3 hWitness t0 s0, ht] at p
    have : secondaryOrder (v s) ≠ 0 := fun z => hc.ne (valuation_eq_one_of_order_eq_zero hWitness s0 z)
    omega
  have f1 : v (b 0 / b 1 / s ^ 8) = 1 :=
    valuation_div_eq_one_of_eq (pow_ne_zero 8 s0) (by rw [map_pow]; exact (uniformizer_and_log_deriv_bounds (E := D) hWitness s1 hE hStepAux5 hm).2.1)
  have c1 : ∀ n : ℕ, n ≠ 0 → v (n : F) = 1 := fun n z =>
    valuation_eq_one_of_order_eq_zero hWitness (Nat.cast_ne_zero.2 z) (by simpa using hWitness.2 (n : K))
  have hC8Le : v (8 * D s) = 1 := by rw [map_mul, d1, mul_one]; simpa using c1 8 (by norm_num)
  have hValFiftySix : v 56 = 1 := by simpa using c1 56 (by norm_num)
  have outSlot : v (s * logDeriv2 D (b 0 / b 1)) = 1 := by
    have : s * logDeriv2 D (b 0 / b 1) = 8 * D s + s * logDeriv2 D (b 0 / b 1 / s ^ 8) := by
      rw [log_deriv_div4 hStepAux5 (pow_ne_zero 8 s0), logDeriv2, logDeriv2, D.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; field_simp; ring
    rw [this, Valuation.map_add_eq_of_lt_left, hC8Le]
    rw [hC8Le, map_mul]
    exact (drop rfl (log_deriv_mem_of_valuation_one hE f1)).trans_lt hc
  rw [show b 0 / b 1 * (lam D b * logDeriv2 D (b 0 / b 1) ^ 2 / 56) ^ 4 =
    b 0 / b 1 / s ^ 8 * (lam D b * (s * logDeriv2 D (b 0 / b 1)) ^ 2 / 56) ^ 4 by field_simp, map_mul, map_pow,
    map_div₀ v (_ * _), map_mul, map_pow, f1, l1, outSlot, hValFiftySix]
  simp

end ArithmeticCore.QuadrilateralBound.WeightedWronskian
