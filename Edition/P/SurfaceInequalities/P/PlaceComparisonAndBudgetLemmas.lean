/- Reading edition
Shows that an absolute value equal to a positive power of a finite place preserves order
comparisons. Also bounds logs of uniformizer-to-prime ratios, sums under measures, and
weighted budgets.
-/

import P.SurfaceInequalities.F.FrameReductionStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

section PrimeUnder

variable {F : Type} [Field F] [NumberField F] [Algebra F Qbar] {v : AbsoluteValue Qbar ℝ} {l : FinitePlace F}

theorem IsCompatible6.apply_up_le_iff (h : IsCompatible6 v l) (a a' : F) : v (up a) ≤ v (up a') ↔ l a ≤ l a' := by
  obtain ⟨_, t, ht, e⟩ := h
  rw [e, e, Real.rpow_le_rpow_iff (apply_nonneg _ _) (apply_nonneg _ _) ht]

theorem IsCompatible6.apply_le_one (h : IsCompatible6 v l) (a : F) : v (up a) ≤ 1 ↔ l a ≤ 1 := by
  simpa using h.apply_up_le_iff a 1

theorem IsCompatible6.apply_up_lt_one_iff (h : IsCompatible6 v l) (a : F) : v (up a) < 1 ↔ l a < 1 := by
  simpa using (h.apply_up_le_iff 1 a).not

theorem IsCompatible6.natCast_lt_one_of_place_lt_one (h : IsCompatible6 v l) {n : ℕ} (hn : l n < 1) : v n < 1 := by
  simpa using (h.apply_up_lt_one_iff n).2 hn

theorem IsCompatible6.natCast_eq_one_of_place_eq_one (h : IsCompatible6 v l) {n : ℕ} (hn : l n = 1) : v n = 1 := by
  obtain ⟨_, t, _, e⟩ := h
  simpa [hn] using e n

theorem abs_nat_cast_le_one (hWitness : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 := hWitness.apply_natCast_le_one (by simp) (by simp)

omit [Algebra F Qbar]

theorem PrimeUniformizerData.log_abs_norm_pos5 (P : PrimeUniformizerData F) (l : FinitePlace F) : 0 < logAbsNorm l :=
  (Real.log_pos (by exact_mod_cast (P.prime l).one_lt)).trans_le (P.le l)

theorem PrimeUniformizerData.place_uniformizer_pos (P : PrimeUniformizerData F) (l : FinitePlace F) : 0 < l (P.π l) := P.size l ▸ Real.exp_pos _

theorem PrimeUniformizerData.place_uniformizer_lt_one (P : PrimeUniformizerData F) (l : FinitePlace F) : l (P.π l) < 1 := by
  rw [P.size, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_neg_of_pos (P.log_abs_norm_pos5 l))

theorem PrimeUniformizerData.place_prime_pos (P : PrimeUniformizerData F) (l : FinitePlace F) : 0 < l (P.p l) :=
  FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (P.prime l).ne_zero)

theorem PrimeUniformizerData.log_uniformizer_div_prime_eq (P : PrimeUniformizerData F) (l : FinitePlace F) : P.ramificationIndex l = -logAbsNorm l - Real.log (l (P.p l)) := by
  rw [PrimeUniformizerData.ramificationIndex, map_div₀, Real.log_div (P.place_uniformizer_pos l).ne' (P.place_prime_pos l).ne', P.size, Real.log_exp]

theorem PrimeUniformizerData.log_uniformizer_div_prime_nonneg (P : PrimeUniformizerData F) (l : FinitePlace F) : 0 ≤ P.ramificationIndex l := by
  rw [PrimeUniformizerData.ramificationIndex, map_div₀]
  exact Real.log_nonneg ((one_le_div (P.place_prime_pos l)).2 (P.top l _ (P.lt l)))

end PrimeUnder

section Auxiliary55

variable {K : Type} [Field K] [Algebra Qbar K] {β : Valuation Qbar ℝ≥0} {x : K} {c : Qbar} {ρ : ℝ}
  {μ : Valuation K ℝ≥0}

theorem measure_smul_eq_mul (V : Val.BoxEstimates) (hρ : 0 < ρ) (h : IsGaussValuationAt β x c ρ μ) (a : Qbar) (φ : K) : μ (a • φ) = β a * μ φ := by
  have := h (C a)
  rw [(V.poly Qbar β c ρ hρ).const, aeval_C] at this
  rw [Algebra.smul_def, map_mul, NNReal.coe_injective this]

omit [Algebra Qbar K] in
theorem valuation_sum_mul_le3 {ι : Type} (s : Finset ι) (φ : ι → K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : ∀ i ∈ s, μ (φ i) * r ≤ t) : μ (∑ i ∈ s, φ i) * r ≤ t :=
  Finset.sum_induction φ (fun y => μ y * r ≤ t) (fun a b ha hb => by
    rcases le_max_iff.1 (μ.map_add a b) with h | h
    exacts [(mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans ha,
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans hb]) (by simpa using ht) h

omit [Algebra Qbar K] in
theorem sum_mul_lt_of_forall_lt {ι : Type} (s : Finset ι) (φ : ι → K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t)
    (h : ∀ i ∈ s, μ (φ i) * r < t) : μ (∑ i ∈ s, φ i) * r < t :=
  Finset.sum_induction φ (fun y => μ y * r < t) (fun a b ha hb => by
    rcases le_max_iff.1 (μ.map_add a b) with h | h
    exacts [(mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans_lt ha,
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans_lt hb]) (by simpa using ht) h

theorem budget_le_of_forall_measures (V : Val.BoxEstimates) [IsCurveFunctionField Qbar K] {X : Frame Qbar K} {s : ℕ} {b : Fin s → Qbar} (hb : GoodReductionData X b) {w : ℕ}
    (hw : 0 < w) {φ : K} (hφ : φ ∈ X.R w 0) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ c, ∀ ρ > 0, ∀ μ, IsGaussValuationAt β X.x c ρ μ → μ φ * ρ ^ w ≤ t) : maxPairwiseEqualityExponent (valuationReal β) X b w φ ≤ t := by
  refine Real.iSup_le (fun π => ?_) ht
  rcases (NNReal.coe_nonneg (β (b π.1 - b π.2))).eq_or_lt with h0 | h0
  · simp only [auxiliaryImage, valuationReal, ← h0, zero_div, zero_pow hw.ne', mul_zero, ht]
  · obtain ⟨μ, h1, h2⟩ := V.above2 Qbar K X s b hb β w φ hφ (b π.1) _ h0
    exact h2.trans (h _ _ h0 μ h1)

theorem iSup_single_le_one (v : AbsoluteValue Qbar ℝ) {r : ℕ} (i : Fin r) : ⨆ j, v ((Pi.single i 1 : Fin r → Qbar) j) ≤ 1 :=
  Real.iSup_le (fun j => by by_cases h : j = i <;> simp [h]) zero_le_one

end Auxiliary55

theorem mem_three_point_weights {n₀ n₁ w : ℕ} (h₀ : 2 ≤ n₀) (h₁ : 2 ≤ n₁) (h : w ∈ auxiliaryWeights n₀ n₁) : 2 ≤ w := by
  simp only [auxiliaryWeights, Finset.mem_insert, Finset.mem_singleton] at h
  omega

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
