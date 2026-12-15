/- Reading edition
Combines a bounded shear, an inverse translation, and a flat model parametrization to
bound the heights of rational functions representing the original genus-zero curve
coordinates.
-/

import P.Arithmetic.I.IntegralBoundsFromSIntegralHeights

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open NumberField Polynomial IntermediateField Module
open PlaneModel2 (AlgNumbers)

namespace genusZeroParametrizationFromModels
variable {F : Type} [Field F] [NumberField F]

theorem ht_add_le (x y : F) : StatementData.ht (x + y) ≤ 1 + StatementData.ht x + StatementData.ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank F] at h
  have h2 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F :=
    mul_le_of_le_one_right hd.le (by linarith [Real.log_two_lt_d9])
  unfold StatementData.ht
  rw [add_assoc, ← add_div, add_div' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

theorem ht_mul_le (x y : F) : StatementData.ht (x * y) ≤ StatementData.ht x + StatementData.ht y := by
  unfold StatementData.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem ht_nat_cast_le_log5 (e : ℕ) : StatementData.ht (e : F) ≤ Real.log e := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le (K := F) (Finset.range e) fun _ => 1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    mul_zero, add_zero, totalWeight_eq_finrank F] at h
  unfold StatementData.ht
  rw [div_le_iff₀ hd, mul_comm]
  exact h

theorem ht_int_cast_le_log_house {n : ℤ} (hn : n ≠ 0) : StatementData.ht (n : F) ≤ Real.log (max 1 (house (n : ℚ))) := by
  have h : StatementData.ht (n : F) = StatementData.ht (n.natAbs : F) := by
    rcases Int.natAbs_eq n with h | h
    · conv_lhs => rw [h, Int.cast_natCast]
    · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast]
      unfold StatementData.ht
      rw [Height.logHeight₁_neg]
  rw [h, house_intCast]
  refine (ht_nat_cast_le_log5 _).trans (Real.log_le_log (by exact_mod_cast Int.natAbs_pos.2 hn) (le_max_of_le_right ?_))
  rw [Nat.cast_natAbs]

theorem parametrization_height_budget_le {X Y : ℝ} (hX : 2 ≤ X) (hY : 1 ≤ Y) :
    2 * (X ^ 20 * Y) + 2 * X ^ 3 + X + 2 + 3 * (X ^ 150 * (X ^ 20 * (X ^ 20 * Y + 1) + 1)) ≤ X ^ 200 * Y := by
  have h1 : 1 ≤ X := by linarith
  have hPowLeScaledPow : ∀ i : ℕ, i ≤ 190 → X ^ i ≤ X ^ 190 * Y := fun i hi =>
    (pow_le_pow_right₀ h1 hi).trans (le_mul_of_one_le_right (by positivity) hY)
  have a : X ^ 20 * Y ≤ X ^ 190 * Y := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num)) (by linarith)
  have b : 2 ^ 10 * (X ^ 190 * Y) ≤ X ^ 10 * (X ^ 190 * Y) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hX 10) (by positivity)
  have c : X ^ 150 * (X ^ 20 * (X ^ 20 * Y + 1) + 1) = X ^ 190 * Y + X ^ 170 + X ^ 150 := by ring
  have d : X ^ 200 * Y = X ^ 10 * (X ^ 190 * Y) := by ring
  have e := hPowLeScaledPow 1 (by norm_num)
  rw [pow_one] at e
  rw [c, d]
  linarith [hPowLeScaledPow 3 (by norm_num), hPowLeScaledPow 170 (by norm_num), hPowLeScaledPow 150 (by norm_num)]

end genusZeroParametrizationFromModels

open genusZeroParametrizationFromModels in
theorem genus_zero_parametrization_of_models : genusZeroParametrizationFromModels := by
  intro hS hF hP δ H f Ω _ _ x y hf hgen hg
  obtain ⟨M, C₀, κ, a₀, hκ, ha₀, hAZeroHeightBound, ht, hM, hDegree, -⟩ := hS δ ℚ (algebraMap ℚ AlgNumbers)
    (MvPolynomial.map (Int.castRingHom ℚ) f) H Ω x y
    ((Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hf.1)
    (fun m => by
      rw [MvPolynomial.coeff_map]
      exact ((integralBoundFromSIntegralBound.int_height_le_iff_abs_le_pow_two _ H).2 (hf.2 m)).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])))
    (by rwa [MvPolynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom AlgNumbers)])
  obtain ⟨M', C₁, b, hb, ht', hM', hShiftedDegree⟩ := hF δ _ M Ω C₀ _ hM hDegree
  obtain ⟨E, _, _, i, A, B, Q, u, hu, hQ, hPolynomialBounds, e₁, e₂⟩ := hP δ _ M' Ω C₁ _ hM' hShiftedDegree hg
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (a₀ : ℚ) = n := ⟨Rat.ringOfIntegersEquiv a₀, (Rat.ringOfIntegersEquiv_apply_coe a₀).symm⟩
  have hNNeZero : n ≠ 0 := fun h => ha₀ (RingOfIntegers.coe_eq_zero_iff.1 (hn.trans (by rw [h, Int.cast_zero])))
  simp only [finrank_self, Nat.cast_one, mul_one] at hAZeroHeightBound hPolynomialBounds
  rw [hn] at hAZeroHeightBound e₂
  rw [map_intCast, map_intCast] at e₂
  have hTSubBNeZero : C₀.t - b ≠ 0 := fun h => C₀.transcendental (by
    rw [sub_eq_zero.1 h]; exact isAlgebraic_natCast b)
  have e₀ : (x - κ * y - b) * C₁.t = 1 := by rw [ht', ← ht]; exact mul_inv_cancel₀ hTSubBNeZero
  have hANeZero : A ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero, map_zero, mul_eq_zero, ht', inv_eq_zero] at e₁
    have alg : IsAlgebraic AlgNumbers u := ⟨Q.map i, (Polynomial.map_ne_zero_iff i.injective).2 hQ, e₁.resolve_left hTSubBNeZero⟩
    have := isAlgebraic_adjoin_simple alg.isIntegral
    exact hgen.2.1 (IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (R := AlgNumbers) (⟨x, hu ▸ mem_top⟩ : AlgNumbers⟮u⟯)))
  generalize hX : (δ : ℝ) + 2 = Z at hAZeroHeightBound hPolynomialBounds ⊢
  generalize hY : (H : ℝ) + 1 = Y at hAZeroHeightBound hPolynomialBounds ⊢
  obtain ⟨dA, hASize⟩ := hPolynomialBounds A (by simp)
  obtain ⟨degB, hBSize⟩ := hPolynomialBounds B (by simp)
  obtain ⟨degQ, sQ⟩ := hPolynomialBounds Q (by simp)
  have hδ : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hZ2 : 2 ≤ Z := by linarith
  have hOneLeY : 1 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have num := parametrization_height_budget_le hZ2 hOneLeY
  have hMappedHeightBound := (ht_int_cast_le_log_house (F := E) hNNeZero).trans hAZeroHeightBound
  have hBHeightLe : StatementData.ht (b : E) ≤ 2 * Z ^ 3 := by
    have h₁ : (b : ℝ) ≤ 2 * (δ : ℝ) ^ 3 := by exact_mod_cast hb
    have h₂ : (δ : ℝ) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ hδ (by linarith) 3
    linarith [ht_nat_cast_le_log5 (F := E) b, Real.log_le_self (Nat.cast_nonneg (α := ℝ) b)]
  have hKappaHeightLe : StatementData.ht (κ : E) ≤ Z := by
    have h₁ : (κ : ℝ) ≤ δ := by exact_mod_cast hκ
    linarith [ht_nat_cast_le_log5 (F := E) κ, Real.log_le_self (Nat.cast_nonneg (α := ℝ) κ)]
  have p₁ : (0 : ℝ) ≤ Z ^ 20 * Y := by positivity
  have p₂ : (0 : ℝ) ≤ Z ^ 3 := by positivity
  have p₃ : (0 : ℝ) ≤ Z ^ 150 * (Z ^ 20 * (Z ^ 20 * Y + 1) + 1) := by
    positivity
  refine ⟨E, inferInstance, inferInstance, i, C ((n : E) * b) * A + C (n : E) * Q + C (κ : E) * B, B, C (n : E) * A, u,
    hu, mul_ne_zero (C_ne_zero.2 (Int.cast_ne_zero.2 hNNeZero)) hANeZero, fun P hP => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · refine ⟨natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans dA)
        ((natDegree_C_mul_le _ _).trans degQ)) ((natDegree_C_mul_le _ _).trans degB), fun k => ?_⟩
      rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
      linarith [ht_add_le ((n : E) * b * A.coeff k + n * Q.coeff k) (κ * B.coeff k),
        ht_add_le ((n : E) * b * A.coeff k) (n * Q.coeff k), ht_mul_le ((n : E) * b) (A.coeff k),
        ht_mul_le (n : E) b, ht_mul_le (n : E) (Q.coeff k), ht_mul_le (κ : E) (B.coeff k), hASize k, hBSize k, sQ k]
    · exact ⟨degB, fun k => by linarith [hBSize k]⟩
    · refine ⟨(natDegree_C_mul_le _ _).trans dA, fun k => ?_⟩
      rw [coeff_C_mul]
      linarith [ht_mul_le (n : E) (A.coeff k), hASize k]
  · simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_add, map_mul, aeval_C, map_intCast, map_natCast,
      Polynomial.map_intCast, Polynomial.map_natCast]
    rw [← e₁, ← e₂]
    linear_combination ((n : Ω) * aeval u (Q.map i)) * e₀
  · simp only [Polynomial.map_mul, map_C, map_mul, aeval_C, map_intCast, Polynomial.map_intCast]
    rw [← e₁, ← e₂]
    ring

end ArithmeticCore.EffectiveDiophantineBounds
