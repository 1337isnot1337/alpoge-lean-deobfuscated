/- Reading edition
Proves a triangle inequality for norms and explicit polynomial bounds in σ′, G and T,
including signed divisor size bounds and an error term dominated by a main term.
-/

module

public import P.Zeta.R.ReweightedShearedBoxFamily

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.SizeEstimates2

open ZeroEstimates AuxiliaryTheory MetricCone

theorem norm_le_dist_add_norm2 {w : ZeroEstimates.Setup2} (x y : w.A.M.F) : norm2 x ≤ dist x y + norm2 y := by
  have h1 := dist_sq_eq_norm_sq_sub_inner x y
  have h2 := (abs_le.mp (abs_inner_le_norm_mul_norm x y)).2
  have h3 := dist_nonneg (x := x) (y := y)
  have h4 := normOf_nonneg x
  have h5 := normOf_nonneg y
  nlinarith [sq_nonneg (norm2 x - norm2 y - dist x y), sq_nonneg (norm2 x - norm2 y + dist x y)]

theorem le_of_sq_le_sq_of_nonneg6 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

theorem mul_le_two_pow_eight {T G σ' R k : ℝ} (hOneLeT5 : 1 ≤ T) (hTLeG : T ≤ G) (hσ : 1 ≤ σ') (hk : k ≤ T) (hSizePos2 : 0 ≤ R)
    (hR : R ≤ G ^ 7) : (k + 1) * R ≤ 2 * (σ' * G * T) ^ 8 := by
  have hLower19 : 1 ≤ G := hOneLeT5.trans hTLeG
  have h2 : k + 1 ≤ 2 * T := by linarith
  have e1 : G ^ 7 ≤ G ^ 8 := pow_le_pow_right₀ hLower19 (by norm_num)
  have e2 : T ≤ T ^ 8 := le_self_pow₀ hOneLeT5 (by norm_num)
  have hOneLePow16 : (1 : ℝ) ≤ σ' ^ 8 := one_le_pow₀ hσ
  have hGSeventhTLe : G ^ 7 * T ≤ σ' ^ 8 * G ^ 8 * T ^ 8 := by
    have a := mul_le_mul e1 e2 (by linarith) (pow_nonneg (by linarith) _)
    have b := mul_le_mul_of_nonneg_right hOneLePow16
      (mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ G) 8) (pow_nonneg (by linarith : (0 : ℝ) ≤ T) 8))
    have hEighthPowAssoc : σ' ^ 8 * G ^ 8 * T ^ 8 = σ' ^ 8 * (G ^ 8 * T ^ 8) := by ring
    linarith
  calc (k + 1) * R ≤ (2 * T) * G ^ 7 := mul_le_mul h2 hR hSizePos2 (by linarith)
    _ = 2 * (G ^ 7 * T) := by ring
    _ ≤ 2 * (σ' ^ 8 * G ^ 8 * T ^ 8) := by linarith
    _ = 2 * (σ' * G * T) ^ 8 := by ring

theorem signed_divisor_le_pow {T G σ' hi k totalDegree3 : ℝ} (hOneLeT5 : 1 ≤ T) (hTLeG : T ≤ G) (hσ : 1 ≤ σ') (hk : k ≤ T) (hCardNe2 : 0 ≤ k)
    (hShiftLift2 : σ' + hi ≤ k * σ') (hhSign : 0 ≤ σ' + hi) (h : totalDegree3 ≤ (k + 1) * ((σ' + hi) * G ^ 20)) :
    totalDegree3 ≤ 4 * (σ' * G * T) ^ 23 := by
  have hLower19 : 1 ≤ G := hOneLeT5.trans hTLeG
  have hSigmaNonneg : 0 ≤ σ' := by linarith
  have h2 : k + 1 ≤ 2 * T := by linarith
  have h3 : σ' + hi ≤ σ' * T := hShiftLift2.trans (by nlinarith)
  have e1 : σ' ≤ σ' ^ 23 := le_self_pow₀ hσ (by norm_num)
  have hOneLePow16 : G ^ 20 * T ^ 2 ≤ G ^ 23 * T ^ 23 :=
    mul_le_mul (pow_le_pow_right₀ hLower19 (by norm_num)) (pow_le_pow_right₀ hOneLeT5 (by norm_num))
      (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have h4 : σ' * G ^ 20 * T ^ 2 ≤ (σ' * G * T) ^ 23 := by
    calc σ' * G ^ 20 * T ^ 2 = σ' * (G ^ 20 * T ^ 2) := by ring
      _ ≤ σ' ^ 23 * (G ^ 23 * T ^ 23) :=
          mul_le_mul e1 hOneLePow16 (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) (pow_nonneg hSigmaNonneg _)
      _ = (σ' * G * T) ^ 23 := by ring
  have h5 : 0 ≤ (σ' * G * T) ^ 23 := pow_nonneg (mul_nonneg (mul_nonneg hSigmaNonneg (by linarith)) (by linarith)) _
  calc totalDegree3 ≤ (k + 1) * ((σ' + hi) * G ^ 20) := h
    _ ≤ (2 * T) * ((σ' * T) * G ^ 20) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith) _))
          (mul_nonneg hhSign (pow_nonneg (by linarith) _)) (by linarith)
    _ = 2 * (σ' * G ^ 20 * T ^ 2) := by ring
    _ ≤ 4 * (σ' * G * T) ^ 23 := by linarith

theorem error_le_main_term {k c cs cp : ℕ} {m Θ hi denominator3 hSymm : ℝ} (hThreeLeK2 : 3 ≤ k) (hc : 1000 ≤ c) (hPl : 2 * cp ≤ cs)
    (hhi : 0 ≤ hi) (hInvVolNonneg : 0 ≤ hSymm) (hmLeTheta : m ≤ Θ) (hm0 : 0 ≤ m) (hOneLeTheta5 : 0 < cs → 1 ≤ Θ)
    (hInvVolSq : hSymm ^ 2 ≤ 4 * (cs : ℝ) * (m + Θ + 1)) :
    14 * ((k : ℝ) + 1) * hSymm + 2 * (cp : ℝ) ≤ c * Θ ^ 2 * ((cs : ℝ) * (hi * √(10 * Real.log denominator3 / denominator3) + k)) / 2 := by
  have hThreeLeK : (3 : ℝ) ≤ k := by exact_mod_cast hThreeLeK2
  have hTwiceCpLeCs : (2 : ℝ) * cp ≤ cs := by exact_mod_cast hPl
  have hErrNonneg : 0 ≤ hi * √(10 * Real.log denominator3 / denominator3) := mul_nonneg hhi (Real.sqrt_nonneg _)
  have hThousandLeC : (1000 : ℝ) ≤ c := by exact_mod_cast hc
  rcases Nat.eq_zero_or_pos cs with h0 | hpos
  · have hV : hSymm ^ 2 ≤ 0 := by
      have := hInvVolSq
      rw [h0, Nat.cast_zero, mul_zero, zero_mul] at this
      exact this
    have hValueZero : hSymm = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp (le_antisymm hV (sq_nonneg _))
    have hcp : cp = 0 := by omega
    rw [hValueZero, hcp, h0]; simp
  · have hΘ : 1 ≤ Θ := hOneLeTheta5 hpos
    have hOneLeCs : (1 : ℝ) ≤ cs := by exact_mod_cast hpos
    set V : ℝ := 4 * (cs : ℝ) * (m + Θ + 1) with hVDef
    have hV1 : 1 ≤ V := by
      have := one_le_mul_of_one_le_of_one_le hOneLeCs (by linarith : (1 : ℝ) ≤ m + Θ + 1)
      rw [hVDef]; linarith
    have hVLeSq : V ≤ V ^ 2 := by
      have := mul_le_mul_of_nonneg_left hV1 (by linarith : (0 : ℝ) ≤ V)
      rw [sq]; linarith
    have hLeV : hSymm ≤ V := le_of_sq_le_sq_of_nonneg6 hInvVolNonneg (by linarith) (hInvVolSq.trans hVLeSq)
    have hThetaLeSq : Θ ≤ Θ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hΘ (by linarith : (0 : ℝ) ≤ Θ)
      rw [sq]; linarith
    have hVAuxiliary : V ≤ 12 * (cs : ℝ) * Θ ^ 2 := by
      have a := mul_le_mul_of_nonneg_left (by linarith : m + Θ + 1 ≤ 3 * Θ) (by positivity : (0 : ℝ) ≤ 4 * cs)
      have b := mul_le_mul_of_nonneg_left hThetaLeSq (by positivity : (0 : ℝ) ≤ 12 * cs)
      rw [hVDef]; linarith
    have hFourteenMulBound : 14 * ((k : ℝ) + 1) * hSymm ≤ 14 * (2 * k) * (12 * (cs : ℝ) * Θ ^ 2) :=
      mul_le_mul (by linarith) (hLeV.trans hVAuxiliary) hInvVolNonneg (by positivity)
    have hTwiceCpLeScaledCs : (2 : ℝ) * cp ≤ 2 * k * cs * Θ ^ 2 := by
      have h1 : (1 : ℝ) ≤ k * Θ ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hΘ)
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cs)
      linarith
    have hKCsThetaSqNonneg : (0 : ℝ) ≤ k * cs * Θ ^ 2 := by positivity
    have hScaledErrNonneg : (0 : ℝ) ≤ c * Θ ^ 2 * cs * (hi * √(10 * Real.log denominator3 / denominator3)) := mul_nonneg (by positivity) hErrNonneg
    have hScaledCoeffLe := mul_le_mul_of_nonneg_right (by linarith : (676 : ℝ) ≤ c) hKCsThetaSqNonneg
    linarith

end ZetaTheory.IsAdmissibleZeta.SizeEstimates2
