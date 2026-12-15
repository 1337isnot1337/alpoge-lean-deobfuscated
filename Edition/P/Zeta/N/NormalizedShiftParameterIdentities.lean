/- Reading edition
Packages dozens of elementary identities and inequalities for chosen parameters Q = Θ^K,
u, X, Y and S, and proves such parameters exist from growth hypotheses with K = ⌈1000·C0⌉
+ 1.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging

@[expose] public section

noncomputable section

namespace ZetaTheory.DefectVanishesOn.ChartParameterBounds.ShiftGeneratorData

def normalizedShiftParams (C₀ T h Θ Λ r M L R modulus5 o S σ ϖ : ℝ) (K : ℕ) (Q u X Y : ℝ) : Prop :=
  (Q = Θ ^ K) ∧ (u = T ^ ((1 : ℝ) / 10)) ∧
  (X = 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T)) ∧ (Y = h * T ^ 6) ∧ (1000 ≤ K) ∧
  (1 ≤ Θ) ∧ (0 < T) ∧ (1 ≤ T) ∧ (0 < r) ∧ (0 ≤ C₀) ∧ (Θ ^ 2 ≤ Q) ∧ ((10 : ℝ) ^ 6 ≤ Q) ∧ (0 < Q) ∧
  (1 ≤ Q) ∧ (100 * Θ ≤ Q) ∧ (∀ n : ℕ, n ≤ 10000 → Q ^ n ≤ T) ∧ (∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b) ∧
  (∀ (k : ℕ) (c : ℝ), c ≤ 10 ^ 6 → c * Q ^ k ≤ Q ^ (k + 1)) ∧ (Q ≤ T) ∧ (T ^ 10 ≤ h) ∧ (0 < h) ∧
  (1 ≤ h) ∧ (0 < T⁻¹) ∧ (T⁻¹ ≤ 1) ∧ (0 < ϖ) ∧ (ϖ ≤ h) ∧ (T ≤ ϖ) ∧ (1 ≤ ϖ) ∧ (0 < 1 / ϖ) ∧
  (1 / ϖ ≤ T⁻¹) ∧ (ϖ * (1 / ϖ) = 1) ∧ (0 < u) ∧ (Q ^ 1000 ≤ u) ∧ (1 ≤ u) ∧ (u ≤ T) ∧ (0 < u⁻¹) ∧
  (u * u⁻¹ = 1) ∧ (u⁻¹ ≤ 1) ∧ (T⁻¹ ≤ u⁻¹) ∧ (o ≤ u⁻¹) ∧ (T ^ (-(9 / 10 : ℝ)) = u * T⁻¹) ∧
  (∀ n : ℕ, n ≤ 1000 → Q ^ n * u⁻¹ ≤ 1) ∧ (1 ≤ Real.log T) ∧ (1 ≤ h * T) ∧ (Real.log T ≤ Θ) ∧
  (Real.log S = 3 * Real.log (h * T)) ∧ (0 ≤ Real.log S) ∧ (Real.log S ≤ 3 * Q) ∧ (0 ≤ M * L) ∧
  (M * L ≤ Θ ^ 2) ∧ (0 ≤ Real.sqrt (M * L)) ∧ (Real.sqrt (M * L) ^ 2 = M * L) ∧
  (1 ≤ Real.sqrt (M * L)) ∧ (Real.sqrt (M * L) ≤ Θ) ∧ (1 ≤ σ) ∧ (σ ≤ Q) ∧ (σ ≤ T) ∧
  (Real.log (σ / T⁻¹) = Real.log σ + Real.log T) ∧ (0 ≤ Real.log σ) ∧ (Real.log σ ≤ Real.log T) ∧
  (0 ≤ Real.log (σ / T⁻¹)) ∧ (1 + Real.log (σ / T⁻¹) ≤ Q) ∧ (1 ≤ r ^ 2) ∧ (r ≤ r ^ 2) ∧
  (0 ≤ Real.sqrt (M * L) * Real.log T) ∧ (X * ϖ ≤ modulus5) ∧ (R ≤ Q) ∧ (C₀ ≤ Q) ∧ (0 < modulus5) ∧
  (modulus5 ≤ Q * ϖ) ∧ (modulus5 / ϖ ≤ Q) ∧ (0 ≤ modulus5 / ϖ) ∧ (0 ≤ Real.log (6 * modulus5)) ∧
  (Real.log (6 * modulus5) ≤ 3 * Q) ∧ (modulus5 * Real.log (6 * modulus5) / ϖ ≤ 3 * Q ^ 2) ∧
  (0 ≤ modulus5 * Real.log (6 * modulus5) / ϖ) ∧ (0 ≤ Real.sqrt r) ∧ (1 ≤ Real.sqrt r) ∧ (Real.sqrt r ≤ r) ∧
  (Real.sqrt (r ^ 3) = r * Real.sqrt r) ∧ (1 ≤ r * Real.sqrt r) ∧ (r * Real.sqrt r ≤ Q ^ 2) ∧
  ((r * Real.sqrt r) ^ 2 = r ^ 3) ∧ (0 < T ^ 6) ∧ (1 ≤ T ^ 6) ∧ (0 ≤ Y) ∧ (h * T ≤ Y) ∧
  (T ^ 6 ≤ Y) ∧ (h ≤ Y) ∧ (1 ≤ Y) ∧ (S = h ^ 3 * T ^ 3) ∧ (Q ^ 11 * Y ≤ S / 10 ^ 9) ∧ (T ≤ S) ∧
  (T ^ 8 ≤ S) ∧ ((10 : ℝ) ^ 9 ≤ T) ∧ (S ^ 140 ≤ Λ)

theorem normalized_model_identities (C₀ T h Θ Λ r M L R modulus5 o S σ ϖ : ℝ) (K : ℕ) (hKDef8 : K = ⌈1000 * C₀⌉₊ + 1) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (hThetaPowLeT12 : Θ ^ (10000 * K) ≤ T) (hTPowLeH3 : T ^ (10000 * K) ≤ h) (hΛ : (h * T) ^ (10000 * K) ≤ Λ)
    (hLogHTLe2 : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) (hMLeTheta2 : M ≤ Θ) (hOneLeL4 : 1 ≤ L) (hLogThetaBound : L ≤ Θ)
    (hEncodedGe : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ modulus5)
    (hEncodedLe2 : modulus5 ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hR : 1 ≤ R) (hOBound4 : o ≤ T ^ (-(6 / 10 : ℝ)))
    (hSd : S = (h * T) ^ 3) (hSigmaDef3 : σ = Real.sqrt (M * L) + 1) (hVarpiDef : ϖ = 2 / 5 * h) :
    ∃ Q u X Y : ℝ, normalizedShiftParams C₀ T h Θ Λ r M L R modulus5 o S σ ϖ K Q u X Y := by
  have hK1 : 1000 * C₀ ≤ (K : ℝ) := by
    have := Nat.le_ceil (1000 * C₀); rw [hKDef8]; push_cast; linarith
  have hK : 1000 ≤ K := by exact_mod_cast (show (1000 : ℝ) ≤ K by linarith)
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hTPos : 0 < T := by linarith
  have hOneLeT : 1 ≤ T := by linarith
  have hr0 : 0 < r := by linarith
  have hC0Nonneg : 0 ≤ C₀ := by linarith
  obtain ⟨Q, hQDef⟩ : ∃ Q : ℝ, Q = Θ ^ K := ⟨_, rfl⟩
  have hThetaSqLeQ : Θ ^ 2 ≤ Q := by rw [hQDef]; exact pow_le_pow_right₀ hOneLeTheta (by omega)
  have hThetaCubeLeQ : Θ ^ 3 ≤ Q := by rw [hQDef]; exact pow_le_pow_right₀ hOneLeTheta (by omega)
  have hHundredCube : (100 : ℝ) ^ 3 ≤ Θ ^ 3 := by gcongr
  have hMillionLeQ : (10 : ℝ) ^ 6 ≤ Q := by norm_num at hHundredCube ⊢; linarith
  have hQPos : 0 < Q := by linarith
  have hOneLeQ : 1 ≤ Q := by linarith
  have hHundredThetaLe : 100 * Θ ≤ Q := by
    linarith [hThetaSqLeQ, mul_le_mul_of_nonneg_right hΘ (by linarith : (0 : ℝ) ≤ Θ)]
  have hQPowLeT : Q ^ 10000 ≤ T := by rw [hQDef, ← pow_mul, Nat.mul_comm]; exact hThetaPowLeT12
  have hQp : ∀ n : ℕ, n ≤ 10000 → Q ^ n ≤ T := fun n hn => (pow_le_pow_right₀ hOneLeQ hn).trans hQPowLeT
  have hQPowMono : ∀ a b : ℕ, a ≤ b → Q ^ a ≤ Q ^ b := fun a b hab => pow_le_pow_right₀ hOneLeQ hab
  have hQs : ∀ (k : ℕ) (c : ℝ), c ≤ 10 ^ 6 → c * Q ^ k ≤ Q ^ (k + 1) := fun k c hc => by
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left (hc.trans hMillionLeQ) (pow_pos hQPos k).le]
  have hQLeT2 : Q ≤ T := by simpa using hQp 1 (by norm_num)
  have hTPowLeH : T ^ 10 ≤ h := (pow_le_pow_right₀ hOneLeT (by omega)).trans hTPowLeH3
  have hTLeH2 : T ≤ h := (le_self_pow₀ hOneLeT (by norm_num)).trans hTPowLeH
  have hHPos : 0 < h := by linarith
  have hOneLeH : 1 ≤ h := by linarith
  have hTInvPos : 0 < T⁻¹ := inv_pos.2 hTPos
  have htT : T * T⁻¹ = 1 := mul_inv_cancel₀ hTPos.ne'
  have hTInvLeOne : T⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hOneLeT hTInvPos.le]
  have hVarpiPos : 0 < ϖ := by rw [hVarpiDef]; linarith
  have hVarpiLeH : ϖ ≤ h := by rw [hVarpiDef]; linarith
  have hTLeVarpi : T ≤ ϖ := by
    rw [hVarpiDef]
    have : T ^ 2 ≤ T ^ 10 := pow_le_pow_right₀ hOneLeT (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hT hTPos.le]
  have hOneLeVarpi : 1 ≤ ϖ := by linarith
  have hInvVarpiPos : 0 < 1 / ϖ := one_div_pos.2 hVarpiPos
  have hInvVarpiLe : 1 / ϖ ≤ T⁻¹ := by rw [← one_div]; exact one_div_le_one_div_of_le hTPos hTLeVarpi
  have hVarpiMulRecip : ϖ * (1 / ϖ) = 1 := mul_one_div_cancel hVarpiPos.ne'
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = T ^ ((1 : ℝ) / 10) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hud]; exact Real.rpow_pos_of_pos hTPos _
  have hUPow : u ^ 10 = T := by
    rw [hud, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hQPowLeU : Q ^ 1000 ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) hu0.le ?_
    rw [hUPow, ← pow_mul]; exact hQp _ (by norm_num)
  have hu1 : 1 ≤ u := (one_le_pow₀ hOneLeQ).trans hQPowLeU
  have hULeT : u ≤ T := by rw [← hUPow]; exact le_self_pow₀ hu1 (by norm_num)
  have hInvUPos : 0 < u⁻¹ := inv_pos.2 hu0
  have hUInv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
  have hInvULeOne : u⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hu1 hInvUPos.le]
  have htu : T⁻¹ ≤ u⁻¹ := by
    have := one_div_le_one_div_of_le hu0 hULeT; rwa [one_div, one_div] at this
  have hOLeUInv : o ≤ u⁻¹ := by
    refine hOBound4.trans ?_
    rw [hud, ← Real.rpow_neg hTPos.le]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hTNegNineTenths2 : T ^ (-(9 / 10 : ℝ)) = u * T⁻¹ := by
    rw [hud, ← Real.rpow_neg_one, ← Real.rpow_add hTPos]; congr 1; norm_num
  have hQPowMulInvULeOne : ∀ n : ℕ, n ≤ 1000 → Q ^ n * u⁻¹ ≤ 1 := fun n hn => by
    rw [← hUInv]; exact mul_le_mul_of_nonneg_right ((hQPowMono n 1000 hn).trans hQPowLeU) hInvUPos.le
  have hOneLeLogT : 1 ≤ Real.log T := by
    have h1 : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hOneLeHT : 1 ≤ h * T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hLogTLeTheta : Real.log T ≤ Θ := (Real.log_le_log hTPos (le_mul_of_one_le_left hTPos.le hOneLeH)).trans hLogHTLe2
  have hlh : Real.log h ≤ Θ := (Real.log_le_log hHPos (le_mul_of_one_le_right hHPos.le hOneLeT)).trans hLogHTLe2
  have hLogSEq : Real.log S = 3 * Real.log (h * T) := by rw [hSd, Real.log_pow]; norm_num
  have hLogHTNonneg : 0 ≤ Real.log (h * T) := Real.log_nonneg hOneLeHT
  have hLogSNonneg : 0 ≤ Real.log S := by rw [hLogSEq]; linarith
  have hLogSLeThreeQ : Real.log S ≤ 3 * Q := by rw [hLogSEq]; linarith
  have hMLNonneg : 0 ≤ M * L := mul_nonneg (by linarith) (by linarith)
  have hOneLeML : 1 ≤ M * L := one_le_mul_of_one_le_of_one_le (by linarith) hOneLeL4
  have hMLLeThetaSq : M * L ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul hMLeTheta2 hLogThetaBound (by linarith) (by linarith)
  have hs0 : 0 ≤ Real.sqrt (M * L) := Real.sqrt_nonneg _
  have hSqrtSq : Real.sqrt (M * L) ^ 2 = M * L := Real.sq_sqrt hMLNonneg
  have hs1 : 1 ≤ Real.sqrt (M * L) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hOneLeML
  have hSqrtLeTheta : Real.sqrt (M * L) ≤ Θ := (Real.sqrt_le_sqrt hMLLeThetaSq).trans_eq (Real.sqrt_sq (by linarith))
  have hσ1 : 1 ≤ σ := by rw [hSigmaDef3]; linarith
  have hSigmaLeQ : σ ≤ Q := by rw [hSigmaDef3]; linarith
  have hSigmaLeT : σ ≤ T := by linarith
  have hLogDivEq : Real.log (σ / T⁻¹) = Real.log σ + Real.log T := by
    rw [div_inv_eq_mul, Real.log_mul (by linarith : (0 : ℝ) < σ).ne' hTPos.ne']
  have hLogSigmaNonneg : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have hLogSigmaLeLogT : Real.log σ ≤ Real.log T := Real.log_le_log (by linarith) hSigmaLeT
  have hLogDivNonneg : 0 ≤ Real.log (σ / T⁻¹) := by rw [hLogDivEq]; linarith
  have hLogRatioAddOneLeQ : 1 + Real.log (σ / T⁻¹) ≤ Q := by rw [hLogDivEq]; linarith
  have hOneLeRSq : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have hRLeRSq : r ≤ r ^ 2 := le_self_pow₀ hr (by norm_num)
  have hSqrtLogNonneg : 0 ≤ Real.sqrt (M * L) * Real.log T := mul_nonneg hs0 (by linarith)
  obtain ⟨X, hXDef⟩ : ∃ X : ℝ, X = 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) :=
    ⟨_, rfl⟩
  rw [← hXDef] at hEncodedGe
  obtain ⟨E, hEDef⟩ : ∃ E : ℝ, E = Θ ^ (1000 * C₀) := ⟨_, rfl⟩
  rw [← hEDef] at hEncodedLe2
  have hELeQ : E ≤ Q := by
    rw [hEDef, hQDef, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hOneLeTheta hK1
  have hXVarpiLower : X * ϖ ≤ modulus5 := by rw [hVarpiDef]; exact hEncodedGe
  have hVarpiEUpper : modulus5 ≤ ϖ * E := by rw [hVarpiDef]; exact hEncodedLe2
  have hXE : X ≤ E := by
    by_contra hc; push_neg at hc; have := mul_lt_mul_of_pos_right hc hVarpiPos; linarith
  have hA : 1000 ≤ 1000 * C₀ * r ^ 2 := by
    have := one_le_mul_of_one_le_of_one_le hC₀ hOneLeRSq; linarith
  have hXR : 1000 * R ≤ X := by
    rw [hXDef]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2 - 1000) (by linarith : (0 : ℝ) ≤ R),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2) hSqrtLogNonneg]
  have hXC : 1000 * C₀ ≤ X := by
    rw [hXDef]
    have h1 : 1 ≤ r ^ 2 * R := one_le_mul_of_one_le_of_one_le hOneLeRSq hR
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1000 * C₀),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1000 * C₀ * r ^ 2) hSqrtLogNonneg]
  have hRLeQ : R ≤ Q := by linarith
  have hCZeroLeQ : C₀ ≤ Q := by linarith
  have hThousandVarpiLe : 1000 * ϖ ≤ X * ϖ := mul_le_mul_of_nonneg_right (by linarith) hVarpiPos.le
  have hAuxPos : 0 < modulus5 := by linarith
  have hLeQVarpi : modulus5 ≤ Q * ϖ := by linarith [mul_le_mul_of_nonneg_left hELeQ hVarpiPos.le]
  have hDivVarpiLeQ : modulus5 / ϖ ≤ Q := (div_le_iff₀ hVarpiPos).2 hLeQVarpi
  have hDivVarpiNonneg : 0 ≤ modulus5 / ϖ := div_nonneg hAuxPos.le hVarpiPos.le
  have hLogNonneg : 0 ≤ Real.log (6 * modulus5) := Real.log_nonneg (by linarith)
  have hLogSixMulLe : Real.log (6 * modulus5) ≤ 3 * Q := by
    have h1 : 6 * modulus5 ≤ h * Q ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hVarpiLeH hQPos.le,
        mul_nonneg (mul_nonneg hHPos.le hQPos.le) (by linarith : (0 : ℝ) ≤ Q - 6)]
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_mul hHPos.ne' (pow_pos hQPos 2).ne', Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos hQPos
    push_cast at h2
    linarith
  have hMulLogDivVarpiLe : modulus5 * Real.log (6 * modulus5) / ϖ ≤ 3 * Q ^ 2 := by
    have a1 : modulus5 * Real.log (6 * modulus5) / ϖ = modulus5 / ϖ * Real.log (6 * modulus5) := by ring
    have a2 : modulus5 / ϖ * Real.log (6 * modulus5) ≤ Q * (3 * Q) := mul_le_mul hDivVarpiLeQ hLogSixMulLe hLogNonneg hQPos.le
    linarith
  have hMulLogDivVarpiNonneg : 0 ≤ modulus5 * Real.log (6 * modulus5) / ϖ := div_nonneg (mul_nonneg hAuxPos.le hLogNonneg) hVarpiPos.le
  have hSqrtRNonneg : 0 ≤ Real.sqrt r := Real.sqrt_nonneg r
  have hSqrtRSq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
  have hOneLeSqrtR : 1 ≤ Real.sqrt r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hr
  have hSqrtRLeR : Real.sqrt r ≤ r := (Real.sqrt_le_sqrt hRLeRSq).trans_eq (Real.sqrt_sq hr0.le)
  have hSqrtCube : Real.sqrt (r ^ 3) = r * Real.sqrt r := by
    rw [show r ^ 3 = r ^ 2 * r by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le]
  have hOneLeRMulSqrt : 1 ≤ r * Real.sqrt r := one_le_mul_of_one_le_of_one_le hr hOneLeSqrtR
  have hRMulSqrtLeQSq : r * Real.sqrt r ≤ Q ^ 2 := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) hSqrtRNonneg hQPos.le
  have hRMulSqrtSq : (r * Real.sqrt r) ^ 2 = r ^ 3 := by rw [mul_pow, hSqrtRSq]; ring
  obtain ⟨Y, hYDef⟩ : ∃ Y : ℝ, Y = h * T ^ 6 := ⟨_, rfl⟩
  have hTPowSixPos : 0 < T ^ 6 := pow_pos hTPos 6
  have hOneLeTPowSix : 1 ≤ T ^ 6 := one_le_pow₀ hOneLeT
  have hYNonneg : 0 ≤ Y := by rw [hYDef]; exact (mul_pos hHPos hTPowSixPos).le
  have hHTLeY : h * T ≤ Y := by
    rw [hYDef]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ hOneLeT (by norm_num)) hHPos.le
  have hTSixLeY : T ^ 6 ≤ Y := by rw [hYDef]; exact le_mul_of_one_le_left hTPowSixPos.le hOneLeH
  have hHLeY : h ≤ Y := by rw [hYDef]; exact le_mul_of_one_le_right hHPos.le hOneLeTPowSix
  have hOneLeY : 1 ≤ Y := by linarith
  have hS : S = h ^ 3 * T ^ 3 := by rw [hSd, mul_pow]
  have hQYBound : Q ^ 11 * Y ≤ S / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num), hS, hYDef]
    have e0 : (10 : ℝ) ^ 9 ≤ Q ^ 2 := by linarith [mul_le_mul hMillionLeQ hMillionLeQ (by norm_num) hQPos.le]
    have e1 : Q ^ 11 * 10 ^ 9 ≤ T :=
      calc Q ^ 11 * 10 ^ 9 ≤ Q ^ 11 * Q ^ 2 := mul_le_mul_of_nonneg_left e0 (pow_pos hQPos 11).le
        _ = Q ^ 13 := by ring
        _ ≤ T := hQp 13 (by norm_num)
    have e2 : T ^ 4 ≤ h ^ 2 :=
      ((pow_le_pow_right₀ hOneLeT (by norm_num : 4 ≤ 10)).trans hTPowLeH).trans
        (le_self_pow₀ hOneLeH (by norm_num))
    calc Q ^ 11 * (h * T ^ 6) * 10 ^ 9 = (Q ^ 11 * 10 ^ 9) * (h * T ^ 6) := by ring
      _ ≤ T * (h * T ^ 6) := mul_le_mul_of_nonneg_right e1 (mul_pos hHPos hTPowSixPos).le
      _ = h * T ^ 3 * T ^ 4 := by ring
      _ ≤ h * T ^ 3 * h ^ 2 := mul_le_mul_of_nonneg_left e2 (mul_pos hHPos (pow_pos hTPos 3)).le
      _ = h ^ 3 * T ^ 3 := by ring
  have hTS : T ≤ S := by
    rw [hS]
    have hTLeCube : T ≤ T ^ 3 := le_self_pow₀ hOneLeT (by norm_num)
    linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) hOneLeH) (pow_pos hTPos 3).le]
  have hTEightLeS : T ^ 8 ≤ S := by
    rw [hS]
    calc T ^ 8 ≤ T ^ 10 := pow_le_pow_right₀ hOneLeT (by norm_num)
      _ ≤ h := hTPowLeH
      _ ≤ h ^ 3 := le_self_pow₀ hOneLeH (by norm_num)
      _ ≤ h ^ 3 * T ^ 3 := le_mul_of_one_le_right (pow_pos hHPos 3).le (one_le_pow₀ hOneLeT)
  have hTenPowNineLeT : (10 : ℝ) ^ 9 ≤ T := by
    have := hQp 2 (by norm_num); linarith [mul_le_mul hMillionLeQ hMillionLeQ (by norm_num) hQPos.le]
  have hSPowLeLambda : S ^ 140 ≤ Λ := by
    rw [hSd, ← pow_mul]; exact (pow_le_pow_right₀ hOneLeHT (by omega)).trans hΛ
  refine ⟨Q, u, X, Y, ?_⟩
  unfold normalizedShiftParams
  exact ⟨hQDef, hud, hXDef, hYDef, hK, hOneLeTheta, hTPos, hOneLeT, hr0, hC0Nonneg, hThetaSqLeQ, hMillionLeQ, hQPos, hOneLeQ, hHundredThetaLe, hQp,
    hQPowMono, hQs, hQLeT2, hTPowLeH, hHPos, hOneLeH, hTInvPos, hTInvLeOne, hVarpiPos, hVarpiLeH, hTLeVarpi, hOneLeVarpi, hInvVarpiPos, hInvVarpiLe, hVarpiMulRecip,
    hu0, hQPowLeU, hu1, hULeT, hInvUPos, hUInv, hInvULeOne, htu, hOLeUInv, hTNegNineTenths2, hQPowMulInvULeOne, hOneLeLogT, hOneLeHT, hLogTLeTheta, hLogSEq,
    hLogSNonneg, hLogSLeThreeQ, hMLNonneg, hMLLeThetaSq, hs0, hSqrtSq, hs1, hSqrtLeTheta, hσ1, hSigmaLeQ, hSigmaLeT, hLogDivEq, hLogSigmaNonneg, hLogSigmaLeLogT, hLogDivNonneg,
    hLogRatioAddOneLeQ, hOneLeRSq, hRLeRSq, hSqrtLogNonneg, hXVarpiLower, hRLeQ, hCZeroLeQ, hAuxPos, hLeQVarpi, hDivVarpiLeQ, hDivVarpiNonneg, hLogNonneg, hLogSixMulLe, hMulLogDivVarpiLe,
    hMulLogDivVarpiNonneg, hSqrtRNonneg, hOneLeSqrtR, hSqrtRLeR, hSqrtCube, hOneLeRMulSqrt, hRMulSqrtLeQSq, hRMulSqrtSq, hTPowSixPos, hOneLeTPowSix, hYNonneg, hHTLeY, hTSixLeY, hHLeY,
    hOneLeY, hS, hQYBound, hTS, hTEightLeS, hTenPowNineLeT, hSPowLeLambda⟩

end ZetaTheory.DefectVanishesOn.ChartParameterBounds.ShiftGeneratorData
