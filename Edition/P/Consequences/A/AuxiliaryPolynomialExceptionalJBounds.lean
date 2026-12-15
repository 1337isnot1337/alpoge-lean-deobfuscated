/- Reading edition
Combines local power series approximation, auxiliary polynomial vanishing and explicit
height estimates to control weighted orders of j(j − 1728) at selected finite places.
-/

module
public import P.Consequences.A.AuxiliaryPolynomialHeightCriteria
import P.Arithmetic.N.NumberFieldHeightUnderExtension

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module PowerSeries Height

private def doubleExponential2 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma doubleExp_pos (k : ℕ) : 0 < doubleExponential2 k := by
  unfold doubleExponential2
  positivity

private lemma log_doubleExp (k : ℕ) : log (doubleExponential2 k : ℝ) = 2 ^ k * log 2 := by
  unfold doubleExponential2
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  ring

private lemma pow_mul_log_two_le_log {k p : ℕ} (hp : doubleExponential2 k ≤ p) : 2 ^ k * log 2 ≤ log p := by
  have hpos : (0 : ℝ) < (doubleExponential2 k : ℝ) := by exact_mod_cast doubleExp_pos k
  have hle : (doubleExponential2 k : ℝ) ≤ p := by exact_mod_cast hp
  rw [← log_doubleExp]
  exact Real.log_le_log hpos hle

private lemma ten_pow_forty_five_le_log {p : ℕ} (hp : hugePrimeThreshold ≤ p) : (10 : ℝ) ^ 45 ≤ log p := by
  have hp' : doubleExponential2 160 ≤ p := hp
  have h1 := pow_mul_log_two_le_log hp'
  have h2 : (10 : ℝ) ^ 45 ≤ 2 ^ 160 * log 2 := by
    have := Real.log_two_gt_d9
    nlinarith
  linarith

private lemma ht_algebraMap_eq (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have _ : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hCompEq : (algebraMap F L ∘ ![x, 1]) = ![algebraMap F L x, 1] := by
    funext i
    fin_cases i <;> simp
  have hLogHeight6 : logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
    rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← hCompEq, ArithmeticCore.HeightUnderFieldExtension.log_height_algebra_map]
  have hk : (0 : ℝ) < finrank F L := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht, ht, hLogHeight6, ← Module.finrank_mul_finrank ℚ F L]
  push_cast
  field_simp

private lemma jInv_baseChange2 {F L : Type} [Field F] [Field L] [Algebra F L]
    (W : WeierstrassCurve F) : jInv2 (W.baseChange L) = algebraMap F L (jInv2 W) := by
  rw [jInv2, jInv2, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
    map_div₀, map_pow]

private lemma valuation_1728_of_six_unit2 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (hValSixEq : w.valuation L (6 : L) = 1) :
    w.valuation L (1728 : L) = 1 := by
  have hVal2_2 : w.valuation L (2 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (2 : 𝓞 L)
    exact_mod_cast h
  have hVal3 : w.valuation L (3 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (3 : 𝓞 L)
    exact_mod_cast h
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul]
    norm_num
    exact hValSixEq
  have h2 : w.valuation L (2 : L) = 1 := by
    refine le_antisymm hVal2_2 ?_
    by_contra hlt
    rw [not_le] at hlt
    have : w.valuation L (2 : L) * w.valuation L (3 : L) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' hVal3) hlt
    rw [h23] at this
    exact lt_irrefl _ this
  have : (1728 : L) = 6 ^ 3 * 2 ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, hValSixEq, h2]
  simp

private lemma order_j_product_eq_order_sub {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (j : L) (j₀ : ℤ) (hValSixEq : w.valuation L (6 : L) = 1) (hj0 : j₀ = 0 ∨ j₀ = 1728)
    (hValSubLt2 : w.valuation L (j - j₀) < 1) : projectiveVanishingOrder w (j * (j - 1728)) = projectiveVanishingOrder w (j - j₀) := by
  have h1728 := valuation_1728_of_six_unit2 w hValSixEq
  rcases hj0 with rfl | rfl
  · have hValLtOne29 : w.valuation L j < 1 := by simpa using hValSubLt2
    have hsub : w.valuation L (j - 1728) =    1 := by
      rw [(w.valuation L).map_sub_swap,
        (w.valuation L).map_sub_eq_of_lt_left (by rw [h1728]; exact hValLtOne29), h1728]
    simp only [projectiveVanishingOrder, map_mul, hsub, mul_one, Int.cast_zero, sub_zero]
  · have hValLtOne29 : w.valuation L (j - 1728) < 1 := by simpa using hValSubLt2
    have hj : w.valuation L j = 1 := by
      have : j = 1728 + (j - 1728) := by ring
      rw [this, (w.valuation L).map_add_eq_of_lt_left  (by rw [h1728]; exact hValLtOne29), h1728]
    simp only [projectiveVanishingOrder, map_mul, hj, one_mul]
    push_cast
    rfl

private lemma mul_order_le_of_valuation_le_pow {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {z s : L} (M : ℕ) (hz : z ≠ 0)
    (h : w.valuation L z ≤ w.valuation L s ^ M) : (M : ℤ) * projectiveVanishingOrder w s ≤ projectiveVanishingOrder w z := by
  have hValZNe : w.valuation L z ≠ 0 := by simpa using hz
  have hvs : w.valuation L s ^ M ≠ 0 := by
    intro h0
    exact hValZNe (le_antisymm (h0 ▸ h) zero_le)
  have hLogHeight6 := (WithZero.log_le_log hValZNe hvs).mpr h
  rw [WithZero.log_pow, nsmul_eq_mul] at hLogHeight6
  simp only [projectiveVanishingOrder]
  linarith

private lemma weighted_j_orders_le_eval_height {L : Type} [Field L] [NumberField L] (hOrderSumBound : PositiveOrderSumHeightBound)
    (hLocalEval2 : LocalEvaluationOfFormalVanishing) (p M : ℕ) (H : ℝ) (P : MvPolynomial (Fin 2) ℚ) (j j' : L)
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), isSpecialJPrimeSlope p j₀ u ∧ IsNormalizedSchwarzianSolution (j₀ : L) u φ ∧
      w.valuation L (6 : L) = 1 ∧ w.valuation L (j - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (j' - j₀ - (trunc μ φ).eval (j - j₀)) ≤ w.valuation L (j - j₀) ^ μ)
    (hP : HasBoundedIntegerCoeffs H P) (hVanishes3 : VanishesAlongAdaptedLifts p M P)
    (hNonzero : MvPolynomial.aeval ![j, j'] P ≠ 0) :
    (M : ℝ) * ∑ w ∈ S, (projectiveVanishingOrder w (j * (j - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) ≤
      logHeight₁ (MvPolynomial.aeval ![j, j'] P) := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun w hw => ?_) (hOrderSumBound L _ S hNonzero)
  obtain ⟨j₀, u, φ, hJ0Spec, hAlong, hValSixEq, hValSubLt2, hint, hcong⟩ := hS w hw
  have hj0 : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨a, b, θ, h | h⟩ := hJ0Spec
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hHeightDiv := hVanishes3 L j₀ u φ hJ0Spec hAlong
  have hEApplied := hLocalEval2 L w P H M j₀ φ j j' hP hHeightDiv hint hValSubLt2 hcong
  have hBoundApplied := mul_order_le_of_valuation_le_pow w M hNonzero hEApplied
  rw [order_j_product_eq_order_sub w j j₀ hValSixEq hj0 hValSubLt2]
  have hN : 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) := log_natCast_nonneg _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hN
  refine le_trans ?_ (le_max_left _ _)
  exact_mod_cast hBoundApplied

private lemma small_degree_height_estimate (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l))) / 10 ^ 9 ≤
      h / 5000 + l ^ 3 := by
  have hLogHeight6 : Real.log (99999 + 1) ≤ 99999 + 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hl102 : (102 : ℝ) ≤ l := le_trans (by norm_num) hl
  have hll : 102 * l ≤ l * l := by nlinarith
  have hlCubeBound : l * l ≤ l ^ 3 := by nlinarith
  have e1 : 10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l)) ≤
      199998 * h + 100009999900 * l + 200000 := by
    norm_num at hLogHeight6 ⊢
    linarith
  have e2 : (h / 5000 + l ^ 3) * 10 ^ 9 = 200000 * h + 1000000000 * l ^ 3 := by ring
  rw [div_le_iff₀ (by norm_num), e2]
  linarith

private lemma large_degree_height_estimate (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 33 * l + 2 * Real.log (2 * 10 ^ 8 + 1) + 2 * 10 ^ 8 * (h + (h + 100 * l))) /
      (3 * 10 ^ 15) ≤ h / 5000 + l ^ 3 := by
  have hLogHeight6 : Real.log (2 * 10 ^ 8 + 1) ≤ 2 * 10 ^ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 10 ^ 8 + 1 by norm_num)
    linarith
  have hlNonneg4 : 0 ≤ l := le_trans (by positivity) hl
  have hLSqGe : (10 : ℝ) ^ 90 ≤ l ^ 2 := by
    calc (10 : ℝ) ^ 90 = ((10 : ℝ) ^ 45) ^ 2 := by norm_num
      _ ≤ l ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
  have hlCubeBound : (10 : ℝ) ^ 90 * l ≤ l ^ 3 := by
    have e : l ^ 3 = l ^ 2 * l := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hLSqGe hlNonneg4
  rw [div_le_iff₀ (by positivity)]
  have e1 : (h / 5000 + l ^ 3) * (3 * 10 ^ 15) = 6 * 10 ^ 11 * h + 3 * 10 ^ 15 * l ^ 3 := by ring
  have e2 : (2 * 10 ^ 8 : ℝ) * (h + (h + 100 * l)) = 4 * 10 ^ 8 * h + 2 * 10 ^ 10 * l := by ring
  rw [e1, e2]
  have hOneLe : (1 : ℝ) ≤ l := le_trans (by norm_num) hl
  linarith

private lemma coefficient_error_le_cube (l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) :
    (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l) ≤ l ^ 3 := by
  have hlNonneg4 : 0 ≤ l := le_trans (by positivity) hl
  have hLogHeight6 : Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) ≤ 10 ^ 33 * l := by
    have h1 := Real.log_le_sub_one_of_pos (x := 4 * (2 * 10 ^ 8 + 1) ^ 2) (by norm_num)
    have h2 : (4 * (2 * 10 ^ 8 + 1) ^ 2 - 1 : ℝ) ≤ 10 ^ 33 * 10 ^ 45 := by norm_num
    have h3 : (10 : ℝ) ^ 33 * 10 ^ 45 ≤ 10 ^ 33 * l := by gcongr
    linarith
  have hll : (10 : ℝ) ^ 90 ≤ l * l := by
    have := mul_le_mul hl hl (by positivity) hlNonneg4
    have e : (10 : ℝ) ^ 45 * 10 ^ 45 = 10 ^ 90 := by norm_num
    linarith
  calc (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l)
      ≤ (2 * (2 * 10 ^ 8) : ℝ) * (10 ^ 33 * l + 10 ^ 33 * l) := by gcongr
    _ ≤ 10 ^ 90 * l := by nlinarith
    _ ≤ (l * l) * l := by gcongr
    _ = l ^ 3 := by ring

private lemma valuation_six_of_six_mul_prime_unit {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L (6 : L) = 1 := by
  have hValSixEq : w.valuation L (6 : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (6 : 𝓞 L)
    exact_mod_cast this
  have hp : w.valuation L (p : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (p : 𝓞 L)
    exact_mod_cast this
  rw [map_mul] at h
  refine le_antisymm hValSixEq ?_
  by_contra hlt
  rw [not_le] at hlt
  have := mul_lt_one_of_lt_of_le hlt hp
  rw [h] at this
  exact lt_irrefl _ this

@[expose] public section

theorem exceptional_j_bound_of_aux_polys : HeightBoundOfAuxiliaryPolynomials := by
  intro hGrowth hAC hControl hMAux hComparison hOrderSumBound hAux hPairSpec hAuxPolys hLocalEval2 hCB hcSpec hSBasic hBalance hFirstStep hEqAux F L _ _ _ _ _ W p T S ξ
    hΔ hp hpc hξ hT hS
  by_cases hJHeightSmall : ht (jInv2 W) ≤ log p ^ 3
  · exact Or.inl hJHeightSmall
  right
  have hl := ten_pow_forty_five_le_log hpc
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hFiveLe : 5 ≤ p := by
    by_contra hlt
    have h4 : (p : ℝ) ≤ 4 := by exact_mod_cast (by omega : p ≤ 4)
    have h1 : log (p : ℝ) ≤ log 4 := Real.log_le_log (by linarith) h4
    have h2 : log (4 : ℝ) ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h3 : (4 : ℝ) < 10 ^ 45 := by norm_num
    linarith
  obtain ⟨B, hB0, hBDegree, hBc, hBSpec⟩ := hAuxPolys hAC hAux hPairSpec p hp hpc
  obtain ⟨A, hAPairSum, hASpec, hAv, hAB⟩ := hSBasic hAC hControl hMAux hAux hPairSpec hCB hcSpec p B hp hpc hB0 hBDegree
  clear hpc
  have hLogNonneg : 0 ≤ log (p : ℝ) := by linarith [show (0 : ℝ) < 10 ^ 45 by positivity]
  have hpos : 0 ≤ ht (jInv2 W) := by
    have : 0 ≤ log (p : ℝ) ^ 3 := by positivity
    linarith [not_le.mp hJHeightSmall]
  have hJBaseChange : jInv2 (W.baseChange L) = algebraMap F L (jInv2 W) := jInv_baseChange2 W
  have hDeltaBaseNe : (W.baseChange L).Δ ≠ 0 := by
    change (W.map (algebraMap F L)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have hHtMap : ht (algebraMap F L (jInv2 W)) = ht (jInv2 W) := ht_algebraMap_eq F L (jInv2 W)
  have hHtTorsion : ht (torsionInvariant (W.baseChange L) p T) ≤ ht (jInv2 W) + 100 * log p := by
    have := hGrowth L (W.baseChange L) p T hDeltaBaseNe hp hFiveLe hT
    rwa [hJBaseChange, hHtMap] at this
  have hS' : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), isSpecialJPrimeSlope p j₀ u ∧
      IsNormalizedSchwarzianSolution (j₀ : L) u φ ∧ w.valuation L (6 : L) = 1 ∧
      w.valuation L (algebraMap F L (jInv2 W) - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (torsionInvariant (W.baseChange L) p T - j₀ -
        (trunc μ φ).eval (algebraMap F L (jInv2 W) - j₀)) ≤
          w.valuation L (algebraMap F L (jInv2 W) - j₀) ^ μ := by
    intro w hw
    obtain ⟨j₀, u, φ, hm, ha, hc, hμ⟩ := hComparison F L W p T w ξ hΔ hp hFiveLe hT hξ (hS w hw)
    rw [hJBaseChange] at hc hμ
    exact ⟨j₀, u, φ, hm, ha, valuation_six_of_six_mul_prime_unit w p (hS w hw).1, hc, fun μ => (hμ μ).1,
      fun μ => (hμ μ).2⟩
  have hsum : (∑ w ∈ S, (projectiveVanishingOrder w (algebraMap F L (jInv2 W * (jInv2 W - 1728))) : ℝ) *
      log (Ideal.absNorm w.asIdeal)) = ∑ w ∈ S, (projectiveVanishingOrder w (algebraMap F L (jInv2 W) *
        (algebraMap F L (jInv2 W) - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) := by
    simp only [map_mul, map_sub, map_ofNat]
  rw [hsum]
  have hDegPos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hHeightBound : ∀ (P : MvPolynomial (Fin 2) ℚ) (M D : ℕ) (H : ℝ), 0 < M → 1 ≤ H →
      (∀ i, P.degreeOf i ≤ D) → HasBoundedIntegerCoeffs H P → VanishesAlongAdaptedLifts p M P →
      MvPolynomial.aeval ![algebraMap F L (jInv2 W), torsionInvariant (W.baseChange L) p T] P ≠ 0 →
      (∑ w ∈ S, (projectiveVanishingOrder w (algebraMap F L (jInv2 W) * (algebraMap F L (jInv2 W) - 1728)) : ℝ) *
        log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
          (Real.log H + 2 * Real.log (D + 1) +
            D * (ht (jInv2 W) + (ht (jInv2 W) + 100 * log p))) / M := by
    intro P M D H hM hH hDeg hPc hPApply hNonzero
    have hEvalHeight := weighted_j_orders_le_eval_height hOrderSumBound hLocalEval2 p M H P _ _ S hS' hPc hPApply hNonzero
    have hEqApplied := hEqAux L P D H (algebraMap F L (jInv2 W)) (torsionInvariant (W.baseChange L) p T) hH hDeg hPc
    rw [hHtMap] at hEqApplied
    have hLogHeightEq : logHeight₁ (MvPolynomial.aeval
        ![algebraMap F L (jInv2 W), torsionInvariant (W.baseChange L) p T] P) =
        finrank ℚ L * ht (MvPolynomial.aeval
          ![algebraMap F L (jInv2 W), torsionInvariant (W.baseChange L) p T] P) := by
      unfold ht
      field_simp
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hD0 : (0 : ℝ) ≤ D := by positivity
    have hHtLe : ht (MvPolynomial.aeval
        ![algebraMap F L (jInv2 W), torsionInvariant (W.baseChange L) p T] P) ≤
        Real.log H + 2 * Real.log (D + 1) + D * (ht (jInv2 W) + (ht (jInv2 W) + 100 * log p)) :=
      hEqApplied.trans (by nlinarith [hHtTorsion])
    rw [div_le_div_iff₀ hDegPos hMr]
    nlinarith [mul_le_mul_of_nonneg_left hHtLe hDegPos.le]
  have hDegLe : ∀ i, B.degreeOf i ≤ 99999 := fun i => by have := hBDegree i; omega
  have hPow11Ge : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 11 := one_le_pow₀ hp1
  have hPow33Ge : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 33 := one_le_pow₀ hp1
  by_cases hSecondEvalZero : MvPolynomial.aeval ![algebraMap F L (jInv2 W), torsionInvariant (W.baseChange L) p T] B = 0
  · by_cases hFirstEvalZero : MvPolynomial.aeval
        ![algebraMap F L (jInv2 W), torsionInvariant (W.baseChange L) p T] A = 0
    · exfalso
      have hBCoeff : HasBoundedIntegerCoeffs ((p : ℝ) ^ 10 ^ 33) B := fun m => by
        obtain ⟨z, hz, hzb⟩ := hBc m
        exact ⟨z, hz, hzb.trans (pow_le_pow_right₀ hp1 (by norm_num))⟩
      obtain ⟨f, hfNe, hfSpec, hfz⟩ := hFirstStep A B (2 * 10 ^ 8) ((p : ℝ) ^ 10 ^ 33) hPow33Ge hAB hAPairSum
        (fun i => (hDegLe i).trans (by norm_num)) hASpec hBCoeff
      have hfzApplied := hfz L _ _ hFirstEvalZero hSecondEvalZero
      have hEvalZero2 : Polynomial.aeval (jInv2 W) f = 0 := by
        apply (algebraMap F L).injective
        rw [← Polynomial.aeval_algebraMap_apply, map_zero]
        exact hfzApplied
      have hBalanceApplied := hBalance F f (jInv2 W) hfNe hEvalZero2
      obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hfNe
      have hCoeffSumPos : 0 < ∑ i ∈ f.support, |(f.coeff i : ℝ)| := by
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ => abs_nonneg _) hi)
        exact abs_pos.mpr (by exact_mod_cast Polynomial.mem_support_iff.mp hi)
      have hLogHeight6 := Real.log_le_log hCoeffSumPos hfSpec
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hLogHeight6
      push_cast at hLogHeight6
      have := coefficient_error_le_cube (log p) hl
      norm_num at this hLogHeight6
      linarith [not_le.mp hJHeightSmall]
    · refine (hHeightBound A (3 * 10 ^ 15) (2 * 10 ^ 8) _ (by norm_num) hPow33Ge hAPairSum hASpec hAv hFirstEvalZero).trans ?_
      rw [Real.log_pow]
      push_cast
      have := large_degree_height_estimate (ht (jInv2 W)) (log p) hl hpos
      linarith
  · refine (hHeightBound B (10 ^ 9) 99999 _ (by norm_num) hPow11Ge hDegLe hBc hBSpec hSecondEvalZero).trans ?_
    rw [Real.log_pow]
    push_cast
    have := small_degree_height_estimate (ht (jInv2 W)) (log p) hl hpos
    linarith

end

end ArithmeticResults
