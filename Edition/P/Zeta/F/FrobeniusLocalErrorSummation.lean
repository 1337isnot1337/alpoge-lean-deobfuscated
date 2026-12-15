/- Reading edition
Shows Frobenius proportions of primes lie in the unit interval, bounds a log-weighted
inverse prime sum, and combines these with a numerical lemma to make summed local errors
eventually below a0 over 3√x.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.L.LeftInputFrobeniusReindexing

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.CorrelationBound

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}

omit [IsGalois ℚ L] in
theorem frobeniusShare_nonneg (c' : L ≃ₐ[ℚ] L) (P : ℕ) : 0 ≤ frobeniusShare L c' P := by
  unfold frobeniusShare
  split_ifs
  · positivity
  · exact le_rfl

omit [IsGalois ℚ L] in
theorem frobeniusShare_le_one (c' : L ≃ₐ[ℚ] L) (P : ℕ) : frobeniusShare L c' P ≤ 1 := by
  unfold frobeniusShare
  split_ifs
  · by_cases hb : Nat.card {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} = 0
    · rw [hb, Nat.cast_zero, div_zero]
      exact zero_le_one
    · have := Nat.finite_of_card_ne_zero hb
      apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      have hinj := Nat.card_le_card_of_injective
        (fun (y : {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ c' P'}) =>
          (⟨y.1, y.2.1⟩ : {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)}))
        (fun y z h => Subtype.ext (by simpa using congrArg Subtype.val h))
      exact_mod_cast hinj
  · exact zero_le_one

theorem sum_logPrime_inv_le (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent) :
    ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * (1 / ((R.L' p).P : ℝ)) ≤
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) *
        (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) := by
  have h := R.sum_logPrimeWeight_eq_frobeniusShare_sum (fun P _ => 1 / (P : ℝ))
  have h' : ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * (1 / ((R.L' p).P : ℝ)) =
      ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
        Real.log P * ∑ c', frobeniusShare L c' P * (1 / (P : ℝ)) := h
  rw [h']
  have hM : 1 ≤ R.q₀ ^ 2 := Nat.one_le_pow _ _ R.hqZeroPrime.pos
  have hLogQ0SqNonneg : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hG : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hH : ∑ i ∈ Finset.Icc 1 (R.q₀ ^ 2), (1 / (i : ℝ)) ≤ 1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := by
    have := harmonic_le_one_add_log (R.q₀ ^ 2)
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  calc ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
        Real.log P * ∑ c', frobeniusShare L c' P * (1 / (P : ℝ))
      ≤ ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
          Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ))) := by
        apply Finset.sum_le_sum
        intro P hP
        simp only [Finset.mem_filter, Finset.mem_Iic] at hP
        have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP.2.1.one_lt.le
        have hLogP : Real.log P ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hP.1)
        have hinv : 0 ≤ 1 / (P : ℝ) := by positivity
        have hsum : ∑ c', frobeniusShare L c' P * (1 / (P : ℝ)) ≤
            (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ)) := by
          calc ∑ c', frobeniusShare L c' P * (1 / (P : ℝ)) ≤ ∑ _c' : L ≃ₐ[ℚ] L, 1 * (1 / (P : ℝ)) :=
                Finset.sum_le_sum fun c' _ => mul_le_mul_of_nonneg_right (frobeniusShare_le_one c' P) hinv
            _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul]
        have hSumNonneg : 0 ≤ ∑ c', frobeniusShare L c' P * (1 / (P : ℝ)) :=
          Finset.sum_nonneg fun c' _ => mul_nonneg (frobeniusShare_nonneg c' P) hinv
        exact mul_le_mul hLogP hsum hSumNonneg hLogQ0SqNonneg
    _ ≤ ∑ P ∈ Finset.Icc 1 (R.q₀ ^ 2),
          Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro P hP
          simp only [Finset.mem_filter, Finset.mem_Iic] at hP
          exact Finset.mem_Icc.mpr ⟨hP.2.1.one_lt.le, hP.1⟩
        · intro P _ _
          exact mul_nonneg hLogQ0SqNonneg (mul_nonneg hG (by positivity))
    _ = Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          ∑ P ∈ Finset.Icc 1 (R.q₀ ^ 2), (1 / (P : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hH (mul_nonneg hLogQ0SqNonneg hG)
    _ = _ := by ring

theorem error_product_le_inv_sqrt (G e x n a₀ lambdaVal : ℝ) (hG : 0 ≤ G) (he : 0 ≤ e) (hx : 2 ≤ x)
    (hxC : 6912 * G ^ 2 * (1 + e) ^ 2 ≤ x) (hnNonneg : 0 ≤ n) (hn : n ≤ 2 * x) (hLambdaNonneg7 : 0 ≤ lambdaVal)
    (hl : lambdaVal ≤ 2 * (1 + e) * x) (ha : 0 ≤ a₀) :
    G * lambdaVal * (1 + lambdaVal) * (96 * G * n ^ 2 * a₀ * (x ^ 27)⁻¹) ≤ a₀ / (3 * Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have hSqrtPos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx : Real.sqrt x ≤ x := by
    calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = x := Real.sqrt_sq hx0.le
  rw [le_div_iff₀ (by positivity)]
  have hOnePlusLe : 1 + lambdaVal ≤ 3 * (1 + e) * x := by nlinarith
  have hA : G * lambdaVal * (1 + lambdaVal) ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 := by
    have : lambdaVal * (1 + lambdaVal) ≤ (2 * (1 + e) * x) * (3 * (1 + e) * x) :=
      mul_le_mul hl hOnePlusLe (by linarith) (by positivity)
    calc G * lambdaVal * (1 + lambdaVal) = G * (lambdaVal * (1 + lambdaVal)) := by ring
      _ ≤ G * ((2 * (1 + e) * x) * (3 * (1 + e) * x)) :=                    mul_le_mul_of_nonneg_left this hG
      _ = 6 * G * (1 + e) ^ 2 * x ^ 2 := by ring
  have hProdNonneg : 0 ≤ G * lambdaVal * (1 + lambdaVal) := mul_nonneg (mul_nonneg hG hLambdaNonneg7) (by linarith)
  have hB : n ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  have hRhsNonneg : 0 ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) (sq_nonneg _)) (sq_nonneg _)
  have hAB : G * lambdaVal * (1 + lambdaVal) * n ^ 2 ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) :=
    mul_le_mul hA hB (sq_nonneg n) hRhsNonneg
  have hMainIneq : G * lambdaVal * (1 + lambdaVal) * n ^ 2 * Real.sqrt x ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) * x :=
    mul_le_mul hAB hsx hSqrtPos.le (mul_nonneg hRhsNonneg (by positivity))
  have hD : 0 ≤ 288 * G * a₀ * (x ^ 27)⁻¹ := by
    have : 0 ≤ (x ^ 27)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) ha) this
  have hX6LeX27 : x ^ 6 ≤ x ^ 27 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hA0MulLe : a₀ * (x ^ 6 * (x ^ 27)⁻¹) ≤ a₀ := by
    apply mul_le_of_le_one_right ha
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ hX6LeX27 (by positivity)
  have hTermNonneg : 0 ≤ x ^ 5 * a₀ * (x ^ 27)⁻¹ := by
    have : 0 ≤ (x ^ 27)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (by positivity) ha) this
  calc G * lambdaVal * (1 + lambdaVal) * (96 * G * n ^ 2 * a₀ * (x ^ 27)⁻¹) * (3 * Real.sqrt x)
      = G * lambdaVal * (1 + lambdaVal) * n ^ 2 * Real.sqrt x * (288 * G * a₀ * (x ^ 27)⁻¹) := by ring
    _ ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) * x * (288 * G * a₀ * (x ^ 27)⁻¹) :=
        mul_le_mul_of_nonneg_right hMainIneq hD
    _ = (6912 * G ^ 2 * (1 + e) ^ 2) * (x ^ 5 * a₀ * (x ^ 27)⁻¹) := by ring
    _ ≤ x * (x ^ 5 * a₀ * (x ^ 27)⁻¹) := mul_le_mul_of_nonneg_right hxC hTermNonneg
    _ = a₀ * (x ^ 6 * (x ^ 27)⁻¹) := by ring
    _ ≤ a₀ := hA0MulLe

theorem local_error_le_scaled (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent) (hx : 2 ≤ Support2.x) (p : R.supp) :
    8 * Fintype.card (L ≃ₐ[ℚ] L) * (Support2.sc.n : ℝ) ^ 2 * (R.L' p).bandScale ((R.L' p).index7 - (R.L' p).m₁) /
        (R.L' p).P *
      ((((⌈Support2.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).bandWidth + 1 / (((R.L' p).N₁ : ℝ) - 1)) ≤
    1 / ((R.L' p).P : ℝ) *
      (96 * Fintype.card (L ≃ₐ[ℚ] L) * (Support2.sc.n : ℝ) ^ 2 * Support2.a₀ * Support2.x ^ (-27 : ℝ)) := by
  set E := R.L' p with hE
  have hx1 : 1 ≤ Support2.x := by linarith
  have hx0 : 0 < Support2.x := by linarith
  have ha := R.ha0_2
  have hh : 0 < Support2.h := lt_of_lt_of_le (pow_pos (by linarith [R.hundred_le]) _) R.hZPowLeH
  have ha₀ : 0 < Support2.a₀ := mul_pos hh hx0
  have hFiveLeP : 5 ≤ E.P := E.primeBound
  have hPPos : (0 : ℝ) < E.P := by exact_mod_cast (show 0 < E.P by omega)
  have hLogP : 0 < Real.log (E.P : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < E.P by omega))
  have hLogPEq : (E.N₁ : ℝ) * E.m₁ * E.g.η = Real.log (E.P : ℝ) := E.clippedFloor
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hFiberCondition
  have hm1Pos : (0 : ℝ) < E.m₁ := by exact_mod_cast (show 0 < E.m₁ by have := E.hFiberBound2; omega)
  have hη : 0 < E.g.η := by
    rcases lt_or_ge 0 E.g.η with h | h
    · exact h
    · nlinarith [mul_pos (show (0 : ℝ) < E.N₁ by linarith) hm1Pos]
  have hm1Eq : E.m₁ = ⌈Real.log (E.P : ℝ) * Support2.x ^ (a + 30)⌉₊ := R.hPlanMOneEq p.1 p.2
  have hLogPMulLe : Real.log (E.P : ℝ) * Support2.x ^ (a + 30) ≤ E.m₁ := by
    rw [hm1Eq]; exact Nat.le_ceil _
  have hxa : 0 < Support2.x ^ (a + 30) := Real.rpow_pos_of_pos hx0 _
  have hNEta : (E.N₁ : ℝ) * E.g.η ≤ Support2.x ^ (-(a + 30)) := by
    have h1 : (E.N₁ : ℝ) * E.g.η = Real.log (E.P : ℝ) / E.m₁ := by
      rw [eq_div_iff hm1Pos.ne', ← hLogPEq]; ring
    rw [h1, Real.rpow_neg hx0.le, div_le_iff₀ hm1Pos]
    calc Real.log (E.P : ℝ) = (Support2.x ^ (a + 30))⁻¹ * (Real.log (E.P : ℝ) * Support2.x ^ (a + 30)) := by
          field_simp
      _ ≤ (Support2.x ^ (a + 30))⁻¹ * E.m₁ := mul_le_mul_of_nonneg_left hLogPMulLe (inv_nonneg.mpr hxa.le)
  have hlen : E.bandWidth ≤ E.N₁ * E.g.η := by
    show ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η
    nlinarith
  have hlen0 : 0 ≤ E.bandWidth := by
    show 0 ≤ ((E.N₁ : ℝ) - 1) * E.g.η
    exact mul_nonneg (by linarith) hη.le
  have hy1 : 1 ≤ Support2.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have hceil : (((⌈Support2.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) ≤ 3 * Support2.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Support2.x ^ (a + 3) by linarith)
    linarith
  have hCeilMulLe : (((⌈Support2.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.bandWidth ≤ 3 * Support2.x ^ (-27 : ℝ) := by
    calc (((⌈Support2.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.bandWidth ≤ (3 * Support2.x ^ (a + 3)) * Support2.x ^ (-(a + 30)) :=
          mul_le_mul hceil (hlen.trans hNEta) hlen0 (by positivity)
      _ = 3 * Support2.x ^ (-27 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hx0]
          congr 2
          ring
  have hN1Eq : E.N₁ = ⌈Support2.x ^ (2 * (a + 30))⌉₊ := R.hPlanNOneEq p.1 p.2
  have hN1Ge : Support2.x ^ (2 * (a + 30)) ≤ E.N₁ := by rw [hN1Eq]; exact Nat.le_ceil _
  have hX28Le : Support2.x ^ (28 : ℝ) ≤ Support2.x ^ (2 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hPow28 : Support2.x ^ (28 : ℝ) = Support2.x * Support2.x ^ (27 : ℝ) := by
    rw [show (28 : ℝ) = 1 + 27 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have hOneLeX27 : 1 ≤ Support2.x ^ (27 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h2t : 2 * Support2.x ^ (27 : ℝ) ≤ Support2.x * Support2.x ^ (27 : ℝ) := mul_le_mul_of_nonneg_right hx (by linarith)
  have hPow27Le : Support2.x ^ (27 : ℝ) ≤ (E.N₁ : ℝ) - 1 := by
    have h3 : 2 * Support2.x ^ (27 : ℝ) ≤ (E.N₁ : ℝ) := by
      calc 2 * Support2.x ^ (27 : ℝ) ≤ Support2.x * Support2.x ^ (27 : ℝ) := h2t
        _ = Support2.x ^ (28 : ℝ) := hPow28.symm
        _ ≤ Support2.x ^ (2 * (a + 30)) := hX28Le
        _ ≤ E.N₁ := hN1Ge
    generalize Support2.x ^ (27 : ℝ) = t at h3 hOneLeX27 ⊢
    generalize ((E.N₁ : ℕ) : ℝ) = N at h3 ⊢
    linarith
  have hlast : 1 / ((E.N₁ : ℝ) - 1) ≤ Support2.x ^ (-27 : ℝ) := by
    rw [Real.rpow_neg hx0.le, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) hPow27Le
  have hF : (((⌈Support2.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.bandWidth + 1 / ((E.N₁ : ℝ) - 1) ≤ 4 * Support2.x ^ (-27 : ℝ) := by
    linarith
  have hF0 : 0 ≤ (((⌈Support2.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.bandWidth + 1 / ((E.N₁ : ℝ) - 1) := by
    have : 0 ≤ 1 / ((E.N₁ : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
    have : 0 ≤ (((⌈Support2.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.bandWidth := mul_nonneg (by positivity) hlen0
    linarith
  have hStageLe : E.bandScale (E.index7 - E.m₁) ≤ 3 * Support2.a₀ := by
    have h1 : R.β * Real.exp ((((E.index7 : ℝ) - 1 - E.m₁)) * E.N₁ * E.g.η) < Support2.h * Support2.x :=
      R.hPrevExpLt p.1 p.2
    have h2 : E.g.β = R.β := R.hPlanBetaEq p.1 p.2
    have hStageEq : E.bandScale (E.index7 - E.m₁) = E.g.β * Real.exp (((E.index7 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := rfl
    have hExpEq : Real.exp (((E.index7 - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) =
        Real.exp ((((E.index7 : ℝ) - 1 - E.m₁)) * E.N₁ * E.g.η) * Real.exp (E.N₁ * E.g.η) := by
      rw [← Real.exp_add, Nat.cast_sub E.hFiberRange]
      congr 1
      ring
    have hB : Real.exp (E.N₁ * E.g.η) ≤ 3 := by
      have hNEtaLeOne : (E.N₁ : ℝ) * E.g.η ≤ 1 := le_trans E.hFiberEstimate (by norm_num)
      calc Real.exp (E.N₁ * E.g.η) ≤ Real.exp 1 := Real.exp_le_exp.mpr hNEtaLeOne
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hB0 := Real.exp_pos ((E.N₁ : ℝ) * E.g.η)
    have hA0Eq : Support2.a₀ = Support2.h * Support2.x := rfl
    rw [hStageEq, hExpEq, h2, hA0Eq, ← mul_assoc]
    nlinarith [mul_pos hh hx0]
  have hK : (0 : ℝ) ≤ 8 * Fintype.card (L ≃ₐ[ℚ] L) * (Support2.sc.n : ℝ) ^ 2 := by positivity
  calc 8 * Fintype.card (L ≃ₐ[ℚ] L) * (Support2.sc.n : ℝ) ^ 2 * E.bandScale (E.index7 - E.m₁) / E.P *
        ((((⌈Support2.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.bandWidth + 1 / ((E.N₁ : ℝ) - 1))
      ≤ 8 * Fintype.card (L ≃ₐ[ℚ] L) * (Support2.sc.n : ℝ) ^ 2 * (3 * Support2.a₀) / E.P * (4 * Support2.x ^ (-27 : ℝ)) := by
        apply mul_le_mul _ hF hF0 (div_nonneg (mul_nonneg hK (by linarith)) hPPos.le)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hStageLe hK) hPPos.le
    _ = 1 / (E.P : ℝ) * (96 * Fintype.card (L ≃ₐ[ℚ] L) * (Support2.sc.n : ℝ) ^ 2 * Support2.a₀ * Support2.x ^ (-27 : ℝ)) := by
        ring

theorem eventually_sum_local_error_le (β₀ A a : ℝ) (K₀ Q cH windowProfileFamily2 bound5 upperExponent c : ℕ) (B : ℝ) : ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
      ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 *
          (8 * Fintype.card (L ≃ₐ[ℚ] L) * (Support2.sc.n : ℝ) ^ 2 * (R.L' p).bandScale ((R.L' p).index7 - (R.L' p).m₁) /
              (R.L' p).P *
            ((((⌈Support2.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).bandWidth + 1 / (((R.L' p).N₁ : ℝ) - 1))) ≤
        Support2.a₀ / (3 * Real.sqrt Support2.x) := by
  refine ⟨max 2 (6912 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (1 + ((a + 12) * c + 10 * (a + 8))) ^ 2), ?_⟩
  intro Support2 R hx
  set e : ℝ := (a + 12) * c + 10 * (a + 8) with heDef2
  have hx2 : 2 ≤ Support2.x := le_trans (le_max_left _ _) hx
  have hxC : 6912 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (1 + e) ^ 2 ≤ Support2.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < Support2.x := by linarith
  have hx1 : 1 ≤ Support2.x := by linarith
  have ha := R.ha0_2
  have he : 0 ≤ e := add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg c)) (by linarith)
  have hh : 0 < Support2.h := lt_of_lt_of_le (pow_pos (by linarith [R.hundred_le]) _) R.hZPowLeH
  have ha₀ : 0 ≤ Support2.a₀ := (mul_pos hh hx0).le
  have hG : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hn : (Support2.sc.n : ℝ) ≤ 2 * Support2.x := by
    have h1 : Support2.sc.n = ⌈Support2.x⌉₊ := Support2.hSieve2.n_eq
    rw [h1]
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have hQ0Le : (R.q₀ : ℝ) ≤ 2 * Support2.x ^ e := by
    refine R.hLogQBound5.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by norm_num))
    have : (cH : ℝ) ≤ c := by exact_mod_cast R.hCHLeC
    rw [heDef2]
    nlinarith
  have hTwoLeQZero : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.two_le
  have hLogQ0Le : Real.log R.q₀ ≤ (1 + e) * Support2.x := by
    have h1 : Real.log R.q₀ ≤ Real.log (2 * Support2.x ^ e) := Real.log_le_log (by linarith) hQ0Le
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
    have h2 := Real.log_two_lt_d9
    have h3 : Real.log Support2.x ≤ Support2.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have h4 : e * Real.log Support2.x ≤ e * Support2.x := mul_le_mul_of_nonneg_left h3 he
    nlinarith
  have hLogSqEq : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) = 2 * Real.log R.q₀ := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hLogSqNonneg : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ R.hqZeroPrime.pos)
  have hLogQ0 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) ≤ 2 * (1 + e) * Support2.x := by
    rw [hLogSqEq]
    nlinarith
  have hRpowNegEq : Support2.x ^ (-27 : ℝ) = (Support2.x ^ 27)⁻¹ := by
    rw [Real.rpow_neg hx0.le]
    norm_cast
  have hErrNonneg : 0 ≤ 96 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (Support2.sc.n : ℝ) ^ 2 * Support2.a₀ * Support2.x ^ (-27 : ℝ) := by
    have : 0 ≤ Support2.x ^ (-27 : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
    exact mul_nonneg (mul_nonneg (by positivity) ha₀) this
  calc ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 *
          (8 * Fintype.card (L ≃ₐ[ℚ] L) * (Support2.sc.n : ℝ) ^ 2 * (R.L' p).bandScale ((R.L' p).index7 - (R.L' p).m₁) /
              (R.L' p).P *
            ((((⌈Support2.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).bandWidth + 1 / (((R.L' p).N₁ : ℝ) - 1)))
      ≤ ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * (1 / ((R.L' p).P : ℝ) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (Support2.sc.n : ℝ) ^ 2 * Support2.a₀ * Support2.x ^ (-27 : ℝ))) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (local_error_le_scaled R hx2 p) (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    _ = (∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * (1 / ((R.L' p).P : ℝ))) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (Support2.sc.n : ℝ) ^ 2 * Support2.a₀ * Support2.x ^ (-27 : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) *
          (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ))) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (Support2.sc.n : ℝ) ^ 2 * Support2.a₀ * Support2.x ^ (-27 : ℝ)) :=
        mul_le_mul_of_nonneg_right (sum_logPrime_inv_le R) hErrNonneg
    _ ≤ Support2.a₀ / (3 * Real.sqrt Support2.x) := by
        rw [hRpowNegEq]
        exact error_product_le_inv_sqrt _ _ _ _ _ _ hG he hx2 hxC (Nat.cast_nonneg _) hn hLogSqNonneg hLogQ0 ha₀

end ZetaTheory.CorrelationBound
