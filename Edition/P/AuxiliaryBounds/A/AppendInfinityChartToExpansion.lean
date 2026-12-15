/- Reading edition
Appends the infinity chart and an integer step to graded shear data, constructs integral
expansion data, and bounds the normalized reduction height budget by one quarter.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeTransferHypotheses
public import P.AuxiliaryBounds.F.FieldReductionNormSandwich

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.InfinityChartExtension
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def infinityChartLift : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]

theorem toF_infinityChartLift : (toF (infinityChartLift (L := L)) : Matrix (Fin 2) (Fin 2) L) = LocalModels.chartMatrix (OnePoint.infty : OnePoint L) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toF, infinityChartLift, LocalModels.chartMatrix]

private theorem infinityChartLift_entry_bound (i l : Fin 2) : ∃ x : ℤ, infinityChartLift (L := L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨0, by simp [infinityChartLift], by omega⟩
  · exact ⟨1, by simp [infinityChartLift], by omega⟩
  · exact ⟨-1, by simp [infinityChartLift], by omega⟩
  · exact ⟨0, by simp [infinityChartLift], by omega⟩

private theorem exists_int_entry_nat_abs_le2 (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upperShear2 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [upperShear2], by omega⟩
  · exact ⟨-c, by simp [upperShear2], by simp⟩
  · exact ⟨0, by simp [upperShear2], by omega⟩
  · exact ⟨1, by simp [upperShear2], by omega⟩

private theorem house_int_cast_eq_nat_abs (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private def appendInfinityData (w : Setup2 L) {k : ℕ} (cN : Fin k → ℤ) (D : LocalModels.Data2 w.W.M k)
    (hg : ∀ v, D.g v = toF (upperShear2 ((cN v : ℤ) : 𝓞 L))) (y : w.W.M.F) {R₁ : ℕ} (hyI : IsIntegerStep y R₁) :
    LocalModels.Data2 w.W.M (k + 1) where
  g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (infinityChartLift (L := L)))
  det v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [toF_infinityChartLift, LocalModels.chartMatrix, Matrix.det_fin_two]
    · simpa using D.det v
  pairwise_first_rows_independent := by
    intro v v'
    refine Fin.lastCases ?_ (fun u => ?_) v <;> refine Fin.lastCases ?_ (fun u' => ?_) v' <;> intro h
    · exact absurd rfl h
    · simp [hg, toF_infinityChartLift, LocalModels.chartMatrix, upperShear2]
    · simp [hg, toF_infinityChartLift, LocalModels.chartMatrix, upperShear2]
    · simpa using D.pairwise_first_rows_independent (fun e => h (by rw [e]))
  z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
  R := Fin.snoc (α := fun _ => ℕ) D.R R₁
  int v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using hyI
    · simpa using D.int v

private def appendInfinityExpansion (w : Setup2 L) {k : ℕ} (cN : Fin k → ℤ) (D : LocalModels.Data2 w.W.M k)
    (hg : ∀ v, D.g v = toF (upperShear2 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.isFiniteBasic (D.z v)) (hk : 1 ≤ k)
    (y : w.W.M.F) (hyf : w.isFiniteBasic y) {R₁ : ℕ} (hyI : IsIntegerStep y R₁) : w.ExpansionData (k + 1) where
  toData2 := appendInfinityData w cN D hg y hyI
  mappedLift := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => upperShear2 ((cN v : ℤ) : 𝓞 L)) infinityChartLift
  cast v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [appendInfinityData]
    · simp [appendInfinityData, hg]
  one v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [infinityChartLift, Matrix.det_fin_two]
    · simp [upperShear2, Matrix.det_fin_two]
  fin v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa [appendInfinityData] using hyf
    · simpa [appendInfinityData] using hfin v
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    have hOneLeSum2 : 1 ≤ ∑ v, ((cN v).natAbs + 1) := le_trans (by omega) (Finset.single_le_sum
      (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
    refine Fin.lastCases ?_ (fun v => ?_) v
    · obtain ⟨x, hx, hx1⟩ := infinityChartLift_entry_bound (L := L) i l
      simp only [Fin.snoc_last]
      rw [hx, house_int_cast_eq_nat_abs]
      exact_mod_cast hx1.trans hOneLeSum2
    · obtain ⟨x, hx, hxc⟩ := exists_int_entry_nat_abs_le2 (L := L) (cN v) i l
      simp only [Fin.snoc_castSucc]
      rw [hx, house_int_cast_eq_nat_abs]
      have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
        (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
      exact_mod_cast h1

private theorem scaled_height_budget_le_quarter (w : Setup2 L) {ω : PrimeWeights2} {m : ℕ} (E : w.ExpansionData m) {T X : ℝ} (hT : 100 ≤ T)
    (hFiveHundredLe : 500 ≤ X) (hTLeX : T ≤ X) (hRadiusLe11 : (E.degree2 : ℝ) ≤ X) (hSumHeightLe : ∑ v, w.negativeDegreeIntegral (E.z v) ≤ X)
    (hLogHLe : Real.log (E.H : ℝ) ≤ X + X ^ 2) (hHeightLeT : w.supportedSet ≤ T) (hCardLeT5 : (Fintype.card w.D : ℝ) ≤ T)
    (hΛ : X ^ 90 ≤ ω.Λ) : 2 * (Fintype.card w.D : ℝ) * reductionHeightBudget w E / ω.Λ ≤ 1 / 4 := by
  have hTotalRadiusNonneg : (0 : ℝ) ≤ (E.degree2 : ℝ) := Nat.cast_nonneg _
  have hOneLeSum2 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have hLogProductNonneg : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) := by
    rcases eq_or_lt_of_le hTotalRadiusNonneg with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.degree2 : ℝ) := by
        have : 0 < E.degree2 := by exact_mod_cast h0
        exact_mod_cast this
      exact Real.log_nonneg (by nlinarith only [h1, hOneLeSum2])
  have hLogProductLeTwoXSq : Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le hTotalRadiusNonneg with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [hOneLeSum2])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, hLogHLe, hRadiusLe11, hFiveHundredLe]
  have hXNonneg : 0 ≤ X := by linarith only [hFiveHundredLe]
  have hRadiusSqLogNonneg : 0 ≤ (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) := by positivity
  have hA : (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left hLogProductLeTwoXSq (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hTotalRadiusNonneg hRadiusLe11 2) (by positivity))
  have hScaledRadiusSqLogLe : w.supportedSet * (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    have h1 := mul_le_mul_of_nonneg_right hHeightLeT hRadiusSqLogNonneg
    have h2 := mul_le_mul hTLeX (show (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) ≤ 2 * X ^ 4 by
      nlinarith only [hA]) hRadiusSqLogNonneg hXNonneg
    linarith only [h1, h2]
  have hI : ∑ v, w.negativeDegreeIntegral (E.z v) + w.supportedSet * (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) ≤
      X + 2 * X ^ 5 := by nlinarith only [hScaledRadiusSqLogLe, hSumHeightLe]
  have hE : reductionHeightBudget w E = 2 * (E.degree2 : ℝ) * (∑ v, w.negativeDegreeIntegral (E.z v) +
      w.supportedSet * (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ))) := rfl
  have hB1 : reductionHeightBudget w E ≤ 2 * X * (X + 2 * X ^ 5) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (E.degree2 : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (E.degree2 : ℝ) ≤ 2 * X by linarith only [hRadiusLe11])
      (show 0 ≤ X + 2 * X ^ 5 by positivity)
    linarith only [h1, h2]
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hCardMulBound : (Fintype.card w.D : ℝ) * reductionHeightBudget w E ≤ X * (2 * X * (X + 2 * X ^ 5)) :=
    (mul_le_mul_of_nonneg_left hB1 hCardDNonneg).trans
      (mul_le_mul_of_nonneg_right (hCardLeT5.trans hTLeX) (by positivity))
  have hEightMulLeXPowEight : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have hXCubeLeXPowSeven : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [hFiveHundredLe]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, hXCubeLeXPowSeven, hFiveHundredLe]
  have hXPowLeHigherPow : X ^ 8 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [hFiveHundredLe]) (by norm_num)
  rw [div_le_iff₀ ω.lambda_pos2]
  linarith only [hCardMulBound, hEightMulLeXPowEight, hXPowLeHigherPow, hΛ]

theorem exists_append_infinity_expansion (w : Setup2 L) {ω : PrimeWeights2} {k : ℕ} (cN : Fin k → ℤ) (D : LocalModels.Data2 w.W.M k)
    (hg : ∀ v, D.g v = toF (upperShear2 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.isFiniteBasic (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.negativeDegreeIntegral (D.z v) ≤ B) (hLogBound28 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (hHeightLeT : w.supportedSet ≤ T)
    (hCardLeT5 : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (y : w.W.M.F) (hyf : w.isFiniteBasic y) {R₁ : ℕ} (hyI : IsIntegerStep y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.negativeDegreeIntegral y ≤ R) :
    ∃ E : w.ExpansionData (k + 1), (∀ v : Fin k, E.mappedLift v.castSucc = upperShear2 ((cN v : ℤ) : 𝓞 L)) ∧
      E.mappedLift (Fin.last k) = infinityChartLift ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * reductionHeightBudget w E / ω.Λ ≤ 1 / 4 := by
  set E := appendInfinityExpansion w cN D hg hfin (by omega) y hyf hyI with hEDef11
  refine ⟨E, fun v => by simp [hEDef11, appendInfinityExpansion], by simp [hEDef11, appendInfinityExpansion],
    fun v => by simp [hEDef11, appendInfinityExpansion, appendInfinityData], fun v => by simp [hEDef11, appendInfinityExpansion, appendInfinityData],
    by simp [hEDef11, appendInfinityExpansion, appendInfinityData], by simp [hEDef11, appendInfinityExpansion, appendInfinityData], ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have hThreeLeKReal : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have hFiveHundredLe : 500 ≤ X := by rw [hX]; nlinarith only [hThreeLeKReal, hS]
  have hSuccMulYLeX : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → ((k : ℝ) + 1) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have hTLeX : T ≤ X := by
    have := hSuccMulYLeX T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, hThreeLeKReal, hT]
  have hKLeX : (k : ℝ) ≤ X := by
    have := hSuccMulYLeX 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have hESumEq : (E.degree2 : ℝ) = ∑ v, (D.R v : ℝ) + R₁ := by
    simp [LocalModels.Data2.degree2, hEDef11, appendInfinityExpansion, appendInfinityData, Fin.sum_univ_castSucc]
  have hRadiusLe11 : (E.degree2 : ℝ) ≤ X := by
    have h1 : ∑ v, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := hSuccMulYLeX R (by linarith only [hR1]) (by linarith only [hB0, hT])
    rw [hESumEq]
    linarith only [h1, h2, hR₁]
  have hHeightSumEq : ∑ v, w.negativeDegreeIntegral (E.z v) = ∑ v, w.negativeDegreeIntegral (D.z v) + w.negativeDegreeIntegral y := by
    simp [hEDef11, appendInfinityExpansion, appendInfinityData, Fin.sum_univ_castSucc]
  have hSumHeightLe : ∑ v, w.negativeDegreeIntegral (E.z v) ≤ X := by
    have h1 : ∑ v, w.negativeDegreeIntegral (D.z v) ≤ k * B := by
      calc ∑ v, w.negativeDegreeIntegral (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := hSuccMulYLeX (R + B) (by linarith only [hR1, hB0]) (by linarith only [hT])
    rw [hHeightSumEq]
    nlinarith only [h1, h2, hyh, hThreeLeKReal, hB0, hR1]
  have hHLeKExp : (E.H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((cN v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(cN v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (hLogBound28 v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have hOneLeSum2 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have hLogHLe : Real.log (E.H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [hOneLeSum2]) hHLeKExp
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) hTLeX 2
    linarith only [h1, h2, h3, hKLeX]
  exact scaled_height_budget_le_quarter w E hT hFiveHundredLe hTLeX hRadiusLe11 hSumHeightLe hLogHLe hHeightLeT hCardLeT5 hΛ

end ZeroEstimates.Field.Quantitative2.InfinityChartExtension
