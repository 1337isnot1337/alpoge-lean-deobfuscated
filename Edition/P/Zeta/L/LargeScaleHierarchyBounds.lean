/- Reading edition
Proves that for sufficiently large exponent and base thresholds, a chain of polynomial
scale inequalities yields the power and exponential domination bounds required for
intermediate grid scales β1 and Z.
-/

module

public import P.Zeta.G.GridParameterDefinitions

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PrimeScaleAux

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_scale_hierarchy_bounds (a : ℝ) (ha : 0 ≤ a) (cH d windowProfileFamily2 upperExponent c' depth6 bound5 : ℕ) (expFactor : ℝ) (hExponentBound4 : 1 ≤ expFactor) (hCLogTNonneg : 2 ≤ windowProfileFamily2)
    (hBoundLeCard : bound5 ≤ windowProfileFamily2) (hcR : depth6 = bound5 + 8) (hSqTermLe : depth6 ≤ c') (hConstLe10 : 5 * windowProfileFamily2 * expFactor + 1 ≤ upperExponent) :
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ (x T h lo Y Λ supportedSet Z : ℝ), x₀ ≤ x → x ^ c ≤ T →
      T ^ c ≤ h → (h * T) ^ c ≤ lo → (h * T) ^ c ≤ Λ → lo ≤ Y → Real.log Y ≤ B * Real.log x → x ≤ Z →
      Z ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) → 10 * expFactor * max supportedSet 1 ≤ Z →
      Z ^ (10 * (windowProfileFamily2 + upperExponent) + 100) ≤ h ∧ (Z ^ windowProfileFamily2) ^ 20 ≤ T ∧ (Z ^ windowProfileFamily2) ^ c' ≤ T ∧ (x ^ (a + 12)) ^ (cH + 1) ≤ T ∧
      (T ^ c)⁻¹ ≤ ((Z ^ windowProfileFamily2) ^ (depth6 + 2))⁻¹ ∧ (T ^ c)⁻¹ ≤ ((Z ^ windowProfileFamily2) ^ depth6)⁻¹ ∧ (T ^ c)⁻¹ ≤ (T ^ c')⁻¹ ∧
      (⌈Z⌉₊ : ℝ) * Real.log Y ≤ Z ^ windowProfileFamily2 ∧ 1 ≤ h * x * Z ^ windowProfileFamily2 ∧ (h * x * Z ^ windowProfileFamily2) ^ c' ≤ lo ∧
      (h * x * Z ^ windowProfileFamily2 * Z ^ windowProfileFamily2) ^ c' ≤ Λ ∧ h * x * (Z ^ windowProfileFamily2) ^ (c' + 1) ≤ Real.exp ((Z ^ windowProfileFamily2) ^ 5) ∧
      (c' : ℝ) ≤ Z ^ windowProfileFamily2 ∧ Z ^ 2 * Real.exp (((Z ^ windowProfileFamily2) ^ 5) ^ expFactor * expFactor) ≤ Real.exp (Z ^ upperExponent) ∧
      expFactor * max supportedSet 1 * (Z ^ windowProfileFamily2) ^ 2 * (10 * (((Z ^ windowProfileFamily2) ^ depth6)⁻¹ * (Z ^ windowProfileFamily2) ^ 2)) ≤ ((Z ^ windowProfileFamily2) ^ bound5)⁻¹ ∧
      ∀ β₁ : ℝ, h * x / (Real.exp 1 * Z) ≤ β₁ → β₁ ≤ h * x →
        (Z ^ windowProfileFamily2) ^ c' ≤ β₁ ∧ (Z ^ windowProfileFamily2) ^ depth6 ≤ β₁ ∧ (β₁ * Z ^ windowProfileFamily2) ^ depth6 ≤ lo ∧ (β₁ * Z ^ windowProfileFamily2) ^ depth6 ≤ Λ ∧
          1 ≤ β₁ * Z ∧ β₁ * Z ≤ Real.exp ((Z ^ windowProfileFamily2) ^ 5) := by
  subst hcR
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31)) ≤ K :=
    ⟨_, Nat.le_ceil _⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (a + 12) * ((cH + 1 : ℕ) : ℝ) ≤ A := ⟨_, Nat.le_ceil _⟩
  refine ⟨K * (10 * (windowProfileFamily2 + upperExponent) + 100 + windowProfileFamily2 * (c' + 2) + 20 * windowProfileFamily2 + 2) + A + c' + 1,
    fun c hc B => ?_⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = 2 * (|B| + 1 + (K : ℝ) * windowProfileFamily2 * (c' + 1)) := ⟨_, rfl⟩
  refine ⟨max 10 (max (c' : ℝ) (4 * B' ^ 2)), ?_⟩
  intro x T h lo Y Λ supportedSet Z hx hxScale hHScale hlo hΛ hLoLeY hY hXBound hZPowerBound hFinalScaleCond
  have hTenLeX : 10 ≤ x := le_trans (le_max_left _ _) hx
  have hCAuxLeX : (c' : ℝ) ≤ x := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hx
  have hxB : 4 * B' ^ 2 ≤ x := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hTenLeZ : 10 ≤ Z := by linarith
  have hOneLeZ : 1 ≤ Z := by linarith
  have hZPos : 0 < Z := by linarith
  have hZne : Z ≠ 0 := hZPos.ne'
  have hWNeZero2 : windowProfileFamily2 ≠ 0 := by omega
  have hZLeXPowK : Z ≤ x ^ K := by
    calc Z ≤ x ^ (40 * (d : ℝ) * ((a + 12) * cH + 11 * (a + 31))) := hZPowerBound
      _ ≤ x ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hK
      _ = x ^ K := Real.rpow_natCast x K
  have hCAuxLeC : c' ≤ c := by omega
  have hOneLeT : 1 ≤ T := le_trans (one_le_pow₀ hx1) hxScale
  have hTPos : 0 < T := by linarith
  have hXPowLeT : ∀ m : ℕ, m ≤ c → x ^ m ≤ T := fun m hm =>
    le_trans (pow_le_pow_right₀ hx1 hm) hxScale
  have hZT : ∀ n : ℕ, n ≤ 10 * (windowProfileFamily2 + upperExponent) + 100 + windowProfileFamily2 * (c' + 2) + 20 * windowProfileFamily2 + 2 →
      Z ^ n ≤ T := by
    intro n hn
    calc Z ^ n ≤ (x ^ K) ^ n := pow_le_pow_left₀ hZPos.le hZLeXPowK n
      _ = x ^ (K * n) := (pow_mul x K n).symm
      _ ≤ T := hXPowLeT _ (le_trans (Nat.mul_le_mul_left K hn) (by omega))
  have hTLeTPowC : T ≤ T ^ c := le_self_pow₀ hOneLeT (by omega)
  have hTLeH2 : T ≤ h := le_trans hTLeTPowC hHScale
  have hOneLeH : 1 ≤ h := le_trans hOneLeT hTLeH2
  have hhPos : 0 < h := by linarith
  have hOneLeHT : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hHTPowLeLo : ∀ m : ℕ, m ≤ c → (h * T) ^ m ≤ lo := fun m hm =>
    le_trans (pow_le_pow_right₀ hOneLeHT hm) hlo
  have hHTPowLeLambda2 : ∀ m : ℕ, m ≤ c → (h * T) ^ m ≤ Λ := fun m hm =>
    le_trans (pow_le_pow_right₀ hOneLeHT hm) hΛ
  have hHLeY : h ≤ Y := by
    have h1 : h ≤ h * T := le_mul_of_one_le_right hhPos.le hOneLeT
    have h2 := hHTPowLeLo 1 (by omega)
    rw [pow_one] at h2
    linarith
  have hOneLeY : 1 ≤ Y := by linarith
  have hYPos : 0 < Y := by linarith
  have hLogXNonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLogYNonneg : 0 ≤ Real.log Y := Real.log_nonneg hOneLeY
  have hKc : (0 : ℝ) ≤ (K : ℝ) * windowProfileFamily2 * (c' + 1) := by positivity
  have hBAuxNonneg : 0 ≤ B' := by rw [hB']; positivity
  have hBAuxMulLogXLeX : B' * Real.log x ≤ x := by
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have hLogSqrtLeSubOne : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    have hLogXEqTwiceLogSqrt : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    have hsB : 2 * B' ≤ Real.sqrt x :=
      (Real.le_sqrt (by positivity) hx0.le).mpr (by linarith [show (2 * B') ^ 2 = 4 * B' ^ 2 by ring])
    have hl : Real.log x ≤ 2 * Real.sqrt x := by linarith
    calc B' * Real.log x ≤ B' * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hl hBAuxNonneg
      _ = (2 * B') * Real.sqrt x := by ring
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right hsB hs0
      _ = x := hss
  have hLogZLeKMulLogX : Real.log Z ≤ K * Real.log x := by
    calc Real.log Z ≤ Real.log (x ^ K) := Real.log_le_log hZPos hZLeXPowK
      _ = K * Real.log x := by rw [Real.log_pow]
  have hLogYLeAbsBMulLogX : Real.log Y ≤ |B| * Real.log x :=
    le_trans hY (mul_le_mul_of_nonneg_right (le_abs_self B) hLogXNonneg)
  have hLogHLeLogY : Real.log h ≤ Real.log Y := Real.log_le_log hhPos hHLeY
  have hZW : Z ≤ Z ^ windowProfileFamily2 := le_self_pow₀ hOneLeZ hWNeZero2
  have hOneLeZPowW : 1 ≤ Z ^ windowProfileFamily2 := le_trans hOneLeZ hZW
  have hZPowWPos : 0 < Z ^ windowProfileFamily2 := by linarith
  have hxW : x * Z ^ windowProfileFamily2 ≤ T := by
    calc x * Z ^ windowProfileFamily2 ≤ Z * Z ^ windowProfileFamily2 := mul_le_mul_of_nonneg_right hXBound hZPowWPos.le
      _ = Z ^ (windowProfileFamily2 + 1) := (pow_succ' Z windowProfileFamily2).symm
      _ ≤ T := hZT _ (by omega)
  have hXZPowMulLeT : x * Z ^ windowProfileFamily2 * Z ^ windowProfileFamily2 ≤ T := by
    calc x * Z ^ windowProfileFamily2 * Z ^ windowProfileFamily2 ≤ Z * Z ^ windowProfileFamily2 * Z ^ windowProfileFamily2 := by gcongr
      _ = Z ^ (2 * windowProfileFamily2 + 1) := by rw [pow_succ', two_mul, pow_add];       ring
      _ ≤ T := hZT _ (by omega)
  have hP : h * x * (Z ^ windowProfileFamily2) ^ (c' + 1) ≤ Real.exp ((Z ^ windowProfileFamily2) ^ 5) := by
    have hP0 : 0 < h * x * (Z ^ windowProfileFamily2) ^ (c' + 1) := by positivity
    rw [← Real.exp_log hP0, Real.exp_le_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hZLeZPowWFifth : Z ≤ (Z ^ windowProfileFamily2) ^ 5 := by
      rw [← pow_mul]; exact le_self_pow₀ hOneLeZ (Nat.mul_ne_zero hWNeZero2 (by norm_num))
    have hScaledLogZBound : ((c' + 1 : ℕ) : ℝ) * ((windowProfileFamily2 : ℝ) * Real.log Z) ≤
        (K : ℝ) * windowProfileFamily2 * (c' + 1) * Real.log x := by
      push_cast
      calc ((c' : ℝ) + 1) * ((windowProfileFamily2 : ℝ) * Real.log Z) = (((c' : ℝ) + 1) * windowProfileFamily2) * Real.log Z := by
            ring
        _ ≤ (((c' : ℝ) + 1) * windowProfileFamily2) * (K * Real.log x) :=
            mul_le_mul_of_nonneg_left hLogZLeKMulLogX (by positivity)
        _ = (K : ℝ) * windowProfileFamily2 * (c' + 1) * Real.log x := by ring
    have hS : (|B| + 1 + (K : ℝ) * windowProfileFamily2 * (c' + 1)) * Real.log x ≤ B' * Real.log x :=
      mul_le_mul_of_nonneg_right (by rw [hB']; linarith [abs_nonneg B]) hLogXNonneg
    push_cast at hScaledLogZBound ⊢
    linarith [hLogHLeLogY, hLogYLeAbsBMulLogX, hScaledLogZBound, hS, hBAuxMulLogXLeX, hXBound, hZLeZPowWFifth]
  have hceil : (⌈Z⌉₊ : ℝ) ≤ Z + 1 := (Nat.ceil_lt_add_one hZPos.le).le
  have hLogYLeHalfZ : Real.log Y ≤ Z / 2 := by
    have : |B| * Real.log x ≤ B' / 2 * Real.log x :=
      mul_le_mul_of_nonneg_right (by rw [hB']; linarith) hLogXNonneg
    linarith [hLogYLeAbsBMulLogX, hBAuxMulLogXLeX, hXBound]
  have hZSqLePow : Z ^ 2 ≤ Z ^ windowProfileFamily2 := pow_le_pow_right₀ hOneLeZ hCLogTNonneg
  have hV : ((Z ^ windowProfileFamily2) ^ 5) ^ expFactor = Z ^ ((windowProfileFamily2 : ℝ) * 5 * expFactor) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hZPos.le]
    congr 1
    push_cast
    ring
  have hTwoLeW : (2 : ℝ) ≤ windowProfileFamily2 := by exact_mod_cast hCLogTNonneg
  have hZSqLeIteratedPow : Z ^ 2 ≤ ((Z ^ windowProfileFamily2) ^ 5) ^ expFactor := by
    rw [hV, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hOneLeZ
    push_cast
    linarith [mul_le_mul hTwoLeW hExponentBound4 zero_le_one (by positivity : (0 : ℝ) ≤ windowProfileFamily2)]
  have hZMulPowLe : Z * ((Z ^ windowProfileFamily2) ^ 5) ^ expFactor ≤ Z ^ upperExponent := by
    rw [hV, ← Real.rpow_natCast Z upperExponent]
    calc Z * Z ^ ((windowProfileFamily2 : ℝ) * 5 * expFactor) = Z ^ ((windowProfileFamily2 : ℝ) * 5 * expFactor + 1) := by
          rw [Real.rpow_add_one hZne]; ring
      _ ≤ Z ^ (upperExponent : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeZ (by linarith)
  have hTenMulExponentLeZ : 10 * expFactor ≤ Z := le_trans (le_mul_of_one_le_right (by positivity)
    (le_max_right _ _)) hFinalScaleCond
  have hcM : 10 * expFactor * max supportedSet 1 ≤ (Z ^ windowProfileFamily2) ^ 4 :=
    le_trans hFinalScaleCond (le_trans hZW (le_self_pow₀ hOneLeZPowW (by norm_num)))
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hExpOneMulZPos : 0 < Real.exp 1 * Z := by positivity
  have hZPowLeBeta : ∀ β₁ : ℝ, h * x / (Real.exp 1 * Z) ≤ β₁ → (Z ^ windowProfileFamily2) ^ c' ≤ β₁ := by
    intro β₁ hBeta19
    refine le_trans ?_ hBeta19
    rw [le_div_iff₀ hExpOneMulZPos]
    calc (Z ^ windowProfileFamily2) ^ c' * (Real.exp 1 * Z) ≤ (Z ^ windowProfileFamily2) ^ c' * (Z * Z) := by
          gcongr; linarith
      _ = Z ^ (windowProfileFamily2 * c' + 2) := by rw [← pow_mul, pow_add, sq]
      _ ≤ T := hZT _ (by have := Nat.mul_le_mul_left windowProfileFamily2 (Nat.le_add_right c' 2); omega)
      _ ≤ h := hTLeH2
      _ ≤ h * x := le_mul_of_one_le_right hhPos.le hx1
  refine ⟨(hZT _ (by omega)).trans hTLeH2, by rw [← pow_mul]; exact hZT _ (by omega),
    by rw [← pow_mul]; exact hZT _ (by have := Nat.mul_le_mul_left windowProfileFamily2 (Nat.le_add_right c' 2); omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP, ?_, ?_,
    ?_, fun β₁ hBeta19 hBetaUpper => ?_⟩
  · calc (x ^ (a + 12)) ^ (cH + 1) = x ^ ((a + 12) * ((cH + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      _ ≤ x ^ (A : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hA
      _ = x ^ A := Real.rpow_natCast x A
      _ ≤ T := hXPowLeT _ (by omega)
  · exact inv_anti₀ (by positivity) (by
      rw [← pow_mul]; exact (hZT _ (by have := Nat.mul_le_mul_left windowProfileFamily2 (show bound5 + 8 + 2 ≤ c' + 2 by omega); omega)).trans hTLeTPowC)
  · exact inv_anti₀ (by positivity) (by
      rw [← pow_mul]; exact (hZT _ (by have := Nat.mul_le_mul_left windowProfileFamily2 (show bound5 + 8 ≤ c' + 2 by omega); omega)).trans hTLeTPowC)
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hCAuxLeC)
  · calc (⌈Z⌉₊ : ℝ) * Real.log Y ≤ (Z + 1) * (Z / 2) :=
          mul_le_mul hceil hLogYLeHalfZ hLogYNonneg (by linarith)
      _ ≤ Z ^ 2 := by linarith [mul_nonneg hZPos.le (sub_nonneg.mpr hOneLeZ)]
      _ ≤ Z ^ windowProfileFamily2 := hZSqLePow
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeH hx1) hOneLeZPowW
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ c') (hHTPowLeLo c' hCAuxLeC)
    calc h * x * Z ^ windowProfileFamily2 = h * (x * Z ^ windowProfileFamily2) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left hxW hhPos.le
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ c') (hHTPowLeLambda2 c' hCAuxLeC)
    calc h * x * Z ^ windowProfileFamily2 * Z ^ windowProfileFamily2 = h * (x * Z ^ windowProfileFamily2 * Z ^ windowProfileFamily2) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left hXZPowMulLeT hhPos.le
  · linarith
  · calc Z ^ 2 * Real.exp (((Z ^ windowProfileFamily2) ^ 5) ^ expFactor * expFactor)
        ≤ Real.exp (Z ^ 2) * Real.exp (((Z ^ windowProfileFamily2) ^ 5) ^ expFactor * expFactor) := by
          gcongr; linarith [Real.add_one_le_exp (Z ^ 2)]
      _ = Real.exp (Z ^ 2 + ((Z ^ windowProfileFamily2) ^ 5) ^ expFactor * expFactor) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (Z ^ upperExponent) := by
          rw [Real.exp_le_exp]
          have hV0 : 0 ≤ ((Z ^ windowProfileFamily2) ^ 5) ^ expFactor := by positivity
          linarith [mul_nonneg (show 0 ≤ Z - expFactor - 1 by linarith) hV0, hZMulPowLe, hZSqLeIteratedPow]
  · have hp0 : 0 < (Z ^ windowProfileFamily2) ^ bound5 := by positivity
    have hZPowWFourthPos : 0 < (Z ^ windowProfileFamily2) ^ 4 := by positivity
    calc expFactor * max supportedSet 1 * (Z ^ windowProfileFamily2) ^ 2 * (10 * (((Z ^ windowProfileFamily2) ^ (bound5 + 8))⁻¹ * (Z ^ windowProfileFamily2) ^ 2))
        = (10 * expFactor * max supportedSet 1) / (Z ^ windowProfileFamily2) ^ 4 * ((Z ^ windowProfileFamily2) ^ bound5)⁻¹ := by
          rw [pow_add]; field_simp
      _ ≤ 1 * ((Z ^ windowProfileFamily2) ^ bound5)⁻¹ := by
          gcongr; exact (div_le_one hZPowWFourthPos).mpr  hcM
      _ = ((Z ^ windowProfileFamily2) ^ bound5)⁻¹ := one_mul _
  · have hBetaLowerPos : 0 < h * x / (Real.exp 1 * Z) := by positivity
    have hBetaPos : 0 < β₁ := lt_of_lt_of_le hBetaLowerPos hBeta19
    have hBetaMulZPowLeHT : β₁ * Z ^ windowProfileFamily2 ≤ h * T := by
      calc β₁ * Z ^ windowProfileFamily2 ≤ h * x * Z ^ windowProfileFamily2 := by gcongr
        _ = h * (x * Z ^ windowProfileFamily2) := by ring
        _ ≤ h * T := mul_le_mul_of_nonneg_left           hxW     hhPos.le
    refine ⟨hZPowLeBeta β₁ hBeta19, le_trans (pow_le_pow_right₀ hOneLeZPowW hSqTermLe) (hZPowLeBeta β₁ hBeta19),
      le_trans (pow_le_pow_left₀ (by positivity) hBetaMulZPowLeHT _) (hHTPowLeLo _ (by omega)),
      le_trans (pow_le_pow_left₀ (by positivity) hBetaMulZPowLeHT _) (hHTPowLeLambda2 _ (by omega)), ?_, ?_⟩
    · have hxh : x ≤ h * x := le_mul_of_one_le_left    hx0.le hOneLeH
      have h1 : 1 ≤ h * x / Real.exp 1 := (one_le_div  he0).mpr (by linarith)
      calc (1 : ℝ) ≤ h * x / Real.exp 1 := h1
        _ = h * x / (Real.exp 1 * Z) * Z := by
            rw [div_mul_eq_mul_div, mul_div_mul_right  _ _ hZne]
        _ ≤ β₁ * Z := by gcongr
    · calc β₁ * Z ≤ h * x * Z := by gcongr
        _ ≤ h * x * (Z ^ windowProfileFamily2) ^ (c' + 1) := by
            gcongr
            rw [← pow_mul]
            exact le_self_pow₀ hOneLeZ (Nat.mul_ne_zero hWNeZero2 (by omega))
        _ ≤ _ := hP

end ZetaTheory.PrimeScaleAux
