/- Reading edition
Extends expansion data by one unipotent row with controlled house and height. Integer
entries and coefficient counts are bounded so that the reduction height budget ratio stays
at most one quarter.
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
namespace ZeroEstimates.Field.Quantitative2.TransferCost
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ChainExtension

private theorem addRows_intCast_entry_bound (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, upperShear2 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [upperShear2], by omega⟩
  · exact ⟨-c, by simp [upperShear2], by simp⟩
  · exact ⟨0, by simp [upperShear2], by omega⟩
  · exact ⟨1, by simp [upperShear2], by omega⟩

private theorem house_intCast_eq_natAbs (x : ℤ) :
    NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private theorem house_addRows_entry_le (a : 𝓞 L) (i l : Fin 2) :
    NumberField.house ((upperShear2 a i l : 𝓞 L) : L) ≤ NumberField.house (a : L) + 1 := by
  have h0 := NumberField.house_nonneg (a : L)
  have h1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have hz : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by
    simp [NumberField.house]
  fin_cases i <;> fin_cases l <;> simp [upperShear2, h1, hz, hneg] <;> linarith

private theorem coefficient_count_le_exp {k : ℕ} (cN : Fin k → ℤ) (a : 𝓞 L) {T : ℝ}
    (hLogBound28 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2)
    (hLogHouseLe4 : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2) :
    ((∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 : ℕ) : ℝ) ≤
      ((k : ℝ) + 2) * Real.exp (T ^ 2) := by
  have he1 : 1 ≤ Real.exp (T ^ 2) := Real.one_le_exp (by positivity)
  have hc : ∀ v, ((cN v).natAbs : ℝ) + 1 ≤ Real.exp (T ^ 2) := fun v => by
    have h := (Real.log_le_iff_le_exp (by positivity)).1 (hLogBound28 v)
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith only [h]
  have ha0 := NumberField.house_nonneg (a : L)
  have ha := (Real.log_le_iff_le_exp (by positivity)).1 hLogHouseLe4
  have hceil := Nat.ceil_lt_add_one ha0
  push_cast
  have hs : ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ (k : ℝ) * Real.exp (T ^ 2) := by
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => hc v
      _ = k * Real.exp (T ^ 2) := by simp
  nlinarith only [hs, ha, hceil, he1]

private theorem reductionHeightBudget_ratio_le (w : Setup2 L) {ω : PrimeWeights2} {m : ℕ} (E : w.ExpansionData m) {X : ℝ} (hXLarge : 500 ≤ X)
    (hRadiusLe11 : (E.degree2 : ℝ) ≤ X) (hSumHeightLe : ∑ v, w.negativeDegreeIntegral (E.z v) ≤ X) (hHeightLeT : w.supportedSet ≤ X)
    (hCardLe34 : (Fintype.card w.D : ℝ) ≤ X) (hLogHLe : Real.log (E.H : ℝ) ≤ X + X ^ 2) (hΛ : X ^ 8 ≤ ω.Λ) :
    2 * (Fintype.card w.D : ℝ) * reductionHeightBudget w E / ω.Λ ≤ 1 / 4 := by
  have hTotalRadiusNonneg : (0 : ℝ) ≤ (E.degree2 : ℝ) := Nat.cast_nonneg _
  have hOneLeH : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have hLogProductNonneg : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) := by
    rcases eq_or_lt_of_le hTotalRadiusNonneg with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.degree2 : ℝ) := by
        have : 0 < E.degree2 := by exact_mod_cast h0
        exact_mod_cast this
      exact Real.log_nonneg (by nlinarith only [h1, hOneLeH])
  have hLogProductLeTwoXSq : Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le hTotalRadiusNonneg with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [hOneLeH])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, hLogHLe, hRadiusLe11, hXLarge]
  have hXNonneg : 0 ≤ X := by linarith only [hXLarge]
  have hRadiusSqLogNonneg : 0 ≤ (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) := mul_nonneg (by positivity) hLogProductNonneg
  have hA : (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left hLogProductLeTwoXSq (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hTotalRadiusNonneg hRadiusLe11 2) (by positivity))
  have hScaledRadiusSqLogLe : w.supportedSet * (E.degree2 : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.degree2 : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    exact mul_le_mul hHeightLeT (by nlinarith only [hA]) hRadiusSqLogNonneg hXNonneg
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
    (mul_le_mul_of_nonneg_left hB1 hCardDNonneg).trans (mul_le_mul_of_nonneg_right hCardLe34 (by positivity))
  have hEightMulLeXPowEight : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have hXCubeLeXPowSeven : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [hXLarge]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, hXCubeLeXPowSeven, hXLarge]
  rw [div_le_iff₀ ω.lambda_pos2]
  linarith only [hCardMulBound, hEightMulLeXPowEight, hΛ]

end ChainExtension

open ChainExtension in
theorem exists_extension_by_row (w : Setup2 L) {ω : PrimeWeights2} {k : ℕ} (cN : Fin k → ℤ) (D : LocalModels.Data2 w.W.M k)
    (hg : ∀ v, D.g v = toF (upperShear2 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.isFiniteBasic (D.z v)) {T R B : ℝ}
    (hT : 100 ≤ T) (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R)
    (hD : ∀ v, w.negativeDegreeIntegral (D.z v) ≤ B) (hLogBound28 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ T ^ 2) (hHeightLeT : w.supportedSet ≤ T)
    (hCardLe34 : (Fintype.card w.D : ℝ) ≤ T) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ)
    (a : 𝓞 L) (ha : ∀ v, a ≠ ((cN v : ℤ) : 𝓞 L)) (hLogHouseLe4 : Real.log (1 + NumberField.house (a : L)) ≤ T ^ 2)
    (y : w.W.M.F) (hyf : w.isFiniteBasic y) {R₁ : ℕ} (hyI : IsIntegerStep y R₁) (hR₁ : (R₁ : ℝ) ≤ R) (hyh : w.negativeDegreeIntegral y ≤ R) :
    ∃ E : w.ExpansionData (k + 1), (∀ v : Fin k, E.mappedLift v.castSucc = upperShear2 ((cN v : ℤ) : 𝓞 L)) ∧
      E.mappedLift (Fin.last k) = upperShear2 a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      2 * (Fintype.card w.D : ℝ) * reductionHeightBudget w E / ω.Λ ≤ 1 / 4 := by
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 L) L
  obtain ⟨E, h1, h2, h3, h4, h5, hEProperty, hH⟩ : ∃ E : w.ExpansionData (k + 1),
      (∀ v : Fin k, E.mappedLift v.castSucc = upperShear2 ((cN v : ℤ) : 𝓞 L)) ∧
      E.mappedLift (Fin.last k) = upperShear2 a ∧ (∀ v : Fin k, E.z v.castSucc = D.z v) ∧
      (∀ v : Fin k, E.R v.castSucc = D.R v) ∧ E.z (Fin.last k) = y ∧ E.R (Fin.last k) = R₁ ∧
      E.H = ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by
    refine ⟨{
      toData2 :=
        { g := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) L) D.g (toF (upperShear2 a))
          det := fun v => by
            induction v using Fin.lastCases with
            | last => simp [toF, upperShear2, Matrix.det_fin_two]
            | cast v => simpa using D.det v
          pairwise_first_rows_independent := fun v u hvu => by
            induction v using Fin.lastCases with
            | last =>
              induction u using Fin.lastCases with
              | last => exact absurd rfl hvu
              | cast u =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg u, toF, upperShear2]
                intro h
                apply ha u
                apply hinj
                simp at h
                simpa using h.symm
            | cast v =>
              induction u using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Fin.snoc_castSucc, hg v, toF, upperShear2]
                intro h
                apply ha v
                apply hinj
                simp at h
                simpa using h
              | cast u =>
                simpa using D.pairwise_first_rows_independent (fun h => hvu (by rw [h]))
          z := Fin.snoc (α := fun _ => w.W.M.F) D.z y
          R := Fin.snoc (α := fun _ => ℕ) D.R R₁
          int := fun v => by
            induction v using Fin.lastCases with
            | last => simpa using hyI
            | cast v => simpa using D.int v }
      mappedLift := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) (𝓞 L)) (fun v => upperShear2 ((cN v : ℤ) : 𝓞 L))
        (upperShear2 a)
      cast := fun v => by
        induction v using Fin.lastCases with
        | last => simp
        | cast v => simpa using hg v
      one := fun v => by
        induction v using Fin.lastCases with
        | last => simp [upperShear2, Matrix.det_fin_two]
        | cast v => simp [upperShear2, Matrix.det_fin_two]
      fin := fun v => by
        induction v using Fin.lastCases with
        | last => simpa using hyf
        | cast v => simpa using hfin v
      H := ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1
      one_le := Nat.le_add_left 1 _
      bound := fun v i l => by
        induction v using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last]
          have h := house_addRows_entry_le a i l
          have hc := Nat.le_ceil (NumberField.house (a : L))
          push_cast
          have : (0 : ℝ) ≤ ∑ v, (((cN v).natAbs : ℝ) + 1) := by positivity
          linarith only [h, hc, this]
        | cast v =>
          simp only [Fin.snoc_castSucc]
          obtain ⟨x, hx, hxc⟩ := addRows_intCast_entry_bound (L := L) (cN v) i l
          rw [hx, house_intCast_eq_natAbs]
          have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
            (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ v))
          have h2 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) + ⌈NumberField.house (a : L)⌉₊ + 1 := by omega
          exact_mod_cast h2 }, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> intros <;> simp
  refine ⟨E, h1, h2, h3, h4, h5, hEProperty, ?_⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have hThreeLeKReal : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have hXLarge : 500 ≤ X := by rw [hX]; nlinarith only [hThreeLeKReal, hS]
  have hKMulLeX : ∀ z : ℝ, 0 ≤ z → z ≤ R + B + T + 100 → (k : ℝ) * z ≤ X := fun z hzNonneg hz => by
    rw [hX]
    exact mul_le_mul (by linarith only) hz hzNonneg (by linarith only [hS])
  have hRLeX : R ≤ X := by
    have := hKMulLeX R (by linarith only [hR1]) (by linarith only [hB0, hT]); nlinarith only [this, hThreeLeKReal, hR1]
  have hTLeX : T ≤ X := by
    have := hKMulLeX T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, hThreeLeKReal, hT]
  have hKAddOneLeX : (k : ℝ) + 1 ≤ X := by
    have := hKMulLeX 2 (by norm_num) (by linarith only [hS]); linarith only [this, hThreeLeKReal]
  have hRadiusLe11 : (E.degree2 : ℝ) ≤ 2 * X := by
    unfold LocalModels.Data2.degree2
    push_cast
    rw [Fin.sum_univ_castSucc]
    simp only [h4, hEProperty]
    have h1 : ∑ v : Fin k, (D.R v : ℝ) ≤ k * R := by
      calc ∑ v : Fin k, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    have h2 := hKMulLeX R (by linarith only [hR1]) (by linarith only [hB0, hT])
    linarith only [h1, h2, hR₁, hRLeX]
  have hSumHeightLe : ∑ v, w.negativeDegreeIntegral (E.z v) ≤ 2 * X := by
    rw [Fin.sum_univ_castSucc]
    simp only [h3, h5]
    have h1 : ∑ v : Fin k, w.negativeDegreeIntegral (D.z v) ≤ k * B := by
      calc ∑ v : Fin k, w.negativeDegreeIntegral (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    have h2 := hKMulLeX B hB0 (by linarith only [hR1, hT])
    linarith only [h1, h2, hyh, hRLeX]
  have hLogHLe : Real.log (E.H : ℝ) ≤ 2 * X + (2 * X) ^ 2 := by
    have hParameterEstimate := coefficient_count_le_exp (L := L) cN a hLogBound28 hLogHouseLe4
    have hOneLeH : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
    rw [← hH] at hParameterEstimate
    have h1 := Real.log_le_log (by linarith only [hOneLeH]) hParameterEstimate
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 2 by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) hTLeX 2
    nlinarith only [h1, h2, h3, hKAddOneLeX, hXLarge]
  have hDoubleXPowLeLambda : (2 * X) ^ 8 ≤ ω.Λ := by
    have hDoubleXPowEq : (2 * X) ^ 8 = 256 * X ^ 8 := by ring
    have hp : 0 ≤ X ^ 8 := by positivity
    have hXPowNineLeXPowNinety : X ^ 9 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [hXLarge]) (by norm_num)
    have hXPowNineEqMul : X ^ 9 = X * X ^ 8 := by ring
    rw [hDoubleXPowEq]
    nlinarith only [hp, hXPowNineLeXPowNinety, hXPowNineEqMul, hXLarge, hΛ]
  exact reductionHeightBudget_ratio_le w E (by linarith only [hXLarge]) hRadiusLe11 hSumHeightLe (by linarith only [hHeightLeT, hTLeX, hXLarge])
    (by linarith only [hCardLe34, hTLeX, hXLarge]) hLogHLe hDoubleXPowLeLambda

end ZeroEstimates.Field.Quantitative2.TransferCost
