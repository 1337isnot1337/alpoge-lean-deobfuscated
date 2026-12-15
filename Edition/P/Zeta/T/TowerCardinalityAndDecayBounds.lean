/- Reading edition
Bounds finite index counts and logarithmic factors by powers of x and derives decay
estimates for two errors involving a dyadic scale.
-/

module
public import P.Zeta.S.SelectedThresholdProfileConcentration
public import P.Zeta.D.DyadicThresholdInitialSegments

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound.PowerEstimates4

theorem card_and_log_terms_le_rpow {x growthExponent4 C' a' b : ℝ} {n κ N : ℕ} (hx : 2 ≤ x) (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ x) (hExponentNonneg3 : 0 ≤ growthExponent4)
    (hκ : (κ : ℝ) ≤ 2 * (n : ℝ) ^ (2 * growthExponent4)) (hN : (N : ℝ) ≤ x ^ a') (hC' : 0 < C') (hCPrimeLeX : C' ≤ x)
    (hb : 2 * growthExponent4 + |a'| + 14 ≤ b) :
    (Fintype.card ((Fin κ × Fin N) × Fin (n + 1)) : ℝ) ≤ x ^ b ∧
      (n : ℝ) ^ 2 * Real.sqrt (Fintype.card ((Fin κ × Fin N) × Fin (n + 1))) ≤ x ^ b ∧
      C' * (Fintype.card ((Fin κ × Fin N) × Fin (n + 1)) : ℝ) * n ^ 2 * Real.log n ≤ x ^ b ∧
      C' * n * Real.log n ≤ x ^ b := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have scale2 : ∀ e f : ℝ, x ^ e * x ^ f = x ^ (e + f) := fun e f => (Real.rpow_add hx0 e f).symm
  have mono : ∀ e f : ℝ, e ≤ f → x ^ e ≤ x ^ f := fun e f h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hOneLeNReal2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL : Real.log n ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLNonneg5 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hOneLeNReal2
  have hKappaX : (κ : ℝ) ≤ x ^ (2 * growthExponent4 + 1) := by
    rw [← scale2, Real.rpow_one]
    calc (κ : ℝ) ≤ 2 * (n : ℝ) ^ (2 * growthExponent4) := hκ
      _ ≤ x * x ^ (2 * growthExponent4) := mul_le_mul hx (Real.rpow_le_rpow hnNonneg hn (by linarith)) (by positivity) hx0.le
      _ = x ^ (2 * growthExponent4) * x := mul_comm _ _
  have hNLePowAbs : (N : ℝ) ≤ x ^ |a'| := hN.trans (mono _ _ (le_abs_self a'))
  have hn2 : (n : ℝ) + 1 ≤ x ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  have hM : (Fintype.card ((Fin κ × Fin N) × Fin (n + 1)) : ℝ) ≤ x ^ (2 * growthExponent4 + |a'| + 3) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast
    calc (κ : ℝ) * N * (n + 1) ≤ x ^ (2 * growthExponent4 + 1) * x ^ |a'| * x ^ (2 : ℝ) := by gcongr
      _ = x ^ (2 * growthExponent4 + |a'| + 3) := by rw [scale2, scale2]; congr 1; ring
  have hM1 : (1 : ℝ) ≤ x ^ (2 * growthExponent4 + |a'| + 3) := Real.one_le_rpow hx1 (by positivity)
  refine ⟨hM.trans (mono _ _ (by linarith)), ?_, ?_, ?_⟩
  · have hs : Real.sqrt (Fintype.card ((Fin κ × Fin N) × Fin (n + 1))) ≤ x ^ (2 * growthExponent4 + |a'| + 3) := by
      calc _ ≤ Real.sqrt ((x ^ (2 * growthExponent4 + |a'| + 3)) ^ 2) := Real.sqrt_le_sqrt (hM.trans (by nlinarith))
        _ = x ^ (2 * growthExponent4 + |a'| + 3) := Real.sqrt_sq (by positivity)
    calc (n : ℝ) ^ 2 * Real.sqrt (Fintype.card ((Fin κ × Fin N) × Fin (n + 1)))
          ≤ x ^ (2 : ℝ) * x ^ (2 * growthExponent4 + |a'| + 3) := by rw [Real.rpow_two]; gcongr
      _ = x ^ (2 * growthExponent4 + |a'| + 5) := by rw [scale2]; congr 1; ring
      _ ≤ x ^ b := mono _ _ (by linarith)
  · calc C' * (Fintype.card ((Fin κ × Fin N) × Fin (n + 1)) : ℝ) * n ^ 2 * Real.log n
          ≤ x ^ (1 : ℝ) * x ^ (2 * growthExponent4 + |a'| + 3) * x ^ (2 : ℝ) * x ^ (1 : ℝ) := by
          rw [Real.rpow_one, Real.rpow_two]; gcongr
      _ = x ^ (2 * growthExponent4 + |a'| + 7) := by rw [scale2, scale2, scale2]; congr 1; ring
      _ ≤ x ^ b := mono _ _ (by linarith)
  · calc C' * n * Real.log n ≤ x ^ (1 : ℝ) * x ^ (1 : ℝ) * x ^ (1 : ℝ) := by
          rw [Real.rpow_one]; gcongr
      _ = x ^ (3 : ℝ) := by rw [scale2, scale2]; norm_num
      _ ≤ x ^ b := mono _ _ (by linarith [abs_nonneg a'])

theorem log_dyadic_and_exp_le_rpow {x growthExponent4 C C₁ b₀ : ℝ} {n P h₀ : ℕ} (hx : 3 ≤ x) (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ x) (hExponentNonneg3 : 0 ≤ growthExponent4)
    (hC : 0 ≤ C) (hCLeX2 : C ≤ x) (hP : (P : ℝ) ≤ 2 * |C₁| + 4) (h2 : (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P)
    (hb₀ : growthExponent4 + 2 * |C₁| + 8 ≤ b₀) :
    C * n * Real.log n ≤ x ^ b₀ ∧ (2 : ℝ) ^ h₀ ≤ x ^ b₀ ∧ Real.exp 1 * (n : ℝ) ^ growthExponent4 ≤ x ^ b₀ := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have scale2 : ∀ e f : ℝ, x ^ e * x ^ f = x ^ (e + f) := fun e f => (Real.rpow_add hx0 e f).symm
  have mono : ∀ e f : ℝ, e ≤ f → x ^ e ≤ x ^ f := fun e f h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hOneLeNReal2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL : Real.log n ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLNonneg5 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hOneLeNReal2
  refine ⟨?_, ?_, ?_⟩
  · calc C * n * Real.log n ≤ x ^ (1 : ℝ) * x ^ (1 : ℝ) * x ^ (1 : ℝ) := by
          rw [Real.rpow_one]; gcongr
      _ = x ^ (3 : ℝ) := by rw [scale2, scale2]; norm_num
      _ ≤ x ^ b₀ := mono _ _ (by linarith [abs_nonneg C₁])
  · have hNPowLeXPow : (n : ℝ) ^ P ≤ x ^ (P : ℝ) := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hnNonneg hn P
    calc (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P := h2
      _ ≤ x ^ (1 : ℝ) * x ^ (P : ℝ) := by
          rw [Real.rpow_one]; exact mul_le_mul (by linarith) hNPowLeXPow (by positivity) hx0.le
      _ = x ^ ((P : ℝ) + 1) := by rw [scale2]; congr 1; ring
      _ ≤ x ^ b₀ := mono _ _ (by linarith)
  · calc Real.exp 1 * (n : ℝ) ^ growthExponent4 ≤ x ^ (1 : ℝ) * x ^ growthExponent4 := by
          rw [Real.rpow_one]
          exact mul_le_mul (by linarith [Real.exp_one_lt_d9]) (Real.rpow_le_rpow hnNonneg hn hExponentNonneg3) (by positivity) hx0.le
      _ = x ^ (growthExponent4 + 1) := by rw [scale2]; congr 1; ring
      _ ≤ x ^ b₀ := mono _ _ (by linarith [abs_nonneg C₁])

theorem card_le_pow_two_of_fixed_squares {x growthExponent4 a' b C₁ : ℝ} {n κ dimension5 P h₀ N : ℕ} (hx : 2 ≤ x) (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ x)
    (hExponentNonneg3 : 0 ≤ growthExponent4) (hb : 0 ≤ b) (hκ : (κ : ℝ) ≤ 2 * (n : ℝ) ^ (2 * growthExponent4)) (hDimensionLePow : (dimension5 : ℝ) ≤ x ^ a')
    (hP : (P : ℝ) ≤ 2 * |C₁| + 4) (h2 : (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P) (hN : (N : ℝ) ≤ (x ^ b) ^ 1000 + 1) :
    (Fintype.card (Fin N × TaggedSmallIndex (Fin κ × Fin dimension5) (1 / 20) n h₀) : ℝ) ≤
      x ^ (1000 * b + 2 * growthExponent4 + |a'| + 2 * |C₁| + 20) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have scale2 : ∀ e f : ℝ, x ^ e * x ^ f = x ^ (e + f) := fun e f => (Real.rpow_add hx0 e f).symm
  have mono : ∀ e f : ℝ, e ≤ f → x ^ e ≤ x ^ f := fun e f h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := card_selected_indices_le (Fin κ × Fin dimension5) (1 / 20) n h₀
  rw [width_one_twentieth_eq] at h
  have h' : (Fintype.card (TaggedSmallIndex (Fin κ × Fin dimension5) (1 / 20) n h₀) : ℝ) ≤
      (κ : ℝ) * dimension5 * ((1200 * n + 1) * 2 ^ h₀) := by
    have := (Nat.cast_le (α := ℝ)).mpr h
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  have hR : (Fintype.card (Fin N × TaggedSmallIndex (Fin κ × Fin dimension5) (1 / 20) n h₀) : ℝ) ≤
      (N : ℝ) * ((κ : ℝ) * dimension5 * ((1200 * n + 1) * 2 ^ h₀)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast
    exact mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg N)
  have hxb : (x ^ b) ^ 1000 = x ^ (1000 * b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have hN2 : (N : ℝ) ≤ x ^ (1000 * b + 1) := by
    have h1 : (1 : ℝ) ≤ x ^ (1000 * b) := Real.one_le_rpow hx1 (by positivity)
    rw [← scale2, Real.rpow_one]; rw [hxb] at hN; nlinarith
  have hKappaX : (κ : ℝ) ≤ x ^ (2 * growthExponent4 + 1) := by
    rw [← scale2, Real.rpow_one]
    calc (κ : ℝ) ≤ 2 * (n : ℝ) ^ (2 * growthExponent4) := hκ
      _ ≤ x * x ^ (2 * growthExponent4) := mul_le_mul hx (Real.rpow_le_rpow hnNonneg hn (by linarith)) (by positivity) hx0.le
      _ = x ^ (2 * growthExponent4) * x := mul_comm _ _
  have hLeAbsPow : (dimension5 : ℝ) ≤ x ^ |a'| := hDimensionLePow.trans (mono _ _ (le_abs_self a'))
  have hLinearLePow : 1200 * (n : ℝ) + 1 ≤ x ^ (12 : ℝ) := by
    have e : x ^ (12 : ℝ) = x ^ 11 * x := by
      rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hTwoPowLeXPow : (2 : ℝ) ^ 11 ≤ x ^ 11 := pow_le_pow_left₀ (by norm_num) hx 11
    rw [e]; nlinarith [mul_le_mul_of_nonneg_right hTwoPowLeXPow hx0.le]
  have hTwoPowLe10 : (2 : ℝ) ^ h₀ ≤ x ^ ((P : ℝ) + 1) := by
    have hNPowLeXPow : (n : ℝ) ^ P ≤ x ^ (P : ℝ) := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hnNonneg hn P
    rw [← scale2, Real.rpow_one]
    calc (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P := h2
      _ ≤ x ^ (P : ℝ) * x := by nlinarith [Real.rpow_nonneg hx0.le (P : ℝ)]
  calc _ ≤ (N : ℝ) * ((κ : ℝ) * dimension5 * ((1200 * n + 1) * 2 ^ h₀)) := hR
    _ ≤ x ^ (1000 * b + 1) * (x ^ (2 * growthExponent4 + 1) * x ^ |a'| * (x ^ (12 : ℝ) * x ^ ((P : ℝ) + 1))) := by
        gcongr
    _ = x ^ (1000 * b + 1 + (2 * growthExponent4 + 1 + |a'| + (12 + ((P : ℝ) + 1)))) := by
        rw [scale2 (12 : ℝ), scale2 (2 * growthExponent4 + 1), scale2 (2 * growthExponent4 + 1 + |a'|), scale2 (1000 * b + 1)]
    _ ≤ _ := mono _ _ (by linarith)

theorem error_le_neg_pow {x K C₁ C₀ Ab η : ℝ} {n P h₀ : ℕ} (hx : 1 ≤ x) (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ x) (hK : 1 ≤ K)
    (hTenKLeN : 10 * K ≤ n) (hP : 2 * |C₁| + 3 ≤ (P : ℝ)) (hP' : (P : ℝ) ≤ 2 * |C₁| + 4)
    (h1 : (n : ℝ) ^ P ≤ 2 ^ h₀) (h2 : (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P) (hC₀ : 8 * |C₁| + 28 ≤ C₀) (hAbLower2 : C₀ ≤ Ab)
    (hη : 0 < η) (hEtaLeNegPow : η ≤ x ^ (-(2 * Ab))) :
    K * (2 ^ h₀ * Real.sqrt (n * (x ^ (-Ab) + (n : ℝ) ^ (-C₀) + Real.sqrt η)) + Real.sqrt (n / 2 ^ h₀)) ≤
      (n : ℝ) ^ (-|C₁|) := by
  have hOneLeNReal2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnNonneg : (0 : ℝ) < n := by linarith
  have hx0 : 0 < x := by linarith
  have scale2 : ∀ e f : ℝ, (n : ℝ) ^ e * (n : ℝ) ^ f = (n : ℝ) ^ (e + f) := fun e f => (Real.rpow_add hnNonneg e f).symm
  have mono : ∀ e f : ℝ, e ≤ f → (n : ℝ) ^ e ≤ (n : ℝ) ^ f := fun e f h => Real.rpow_le_rpow_of_exponent_le hOneLeNReal2 h
  have hδ : x ^ (-Ab) ≤ (n : ℝ) ^ (-C₀) :=
    (Real.rpow_le_rpow_of_nonpos hnNonneg hn (by linarith [abs_nonneg C₁])).trans (mono _ _ (by linarith))
  have hSqrtEtaLe : Real.sqrt η ≤ (n : ℝ) ^ (-C₀) := by
    have : Real.sqrt η ≤ x ^ (-Ab) := by
      calc Real.sqrt η ≤ Real.sqrt (x ^ (-(2 * Ab))) := Real.sqrt_le_sqrt hEtaLeNegPow
        _ = x ^ (-Ab) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; congr 1; ring
    exact this.trans hδ
  have e0 : (n : ℝ) * (n : ℝ) ^ (-C₀) = (n : ℝ) ^ (1 + -C₀) := by rw [← scale2, Real.rpow_one]
  have hp : 0 ≤ (n : ℝ) ^ (1 + -C₀) := Real.rpow_nonneg hnNonneg.le _
  have hS : (n : ℝ) * (x ^ (-Ab) + (n : ℝ) ^ (-C₀) + Real.sqrt η) ≤ 4 * (n : ℝ) ^ (1 + -C₀) := by
    have : (n : ℝ) * (x ^ (-Ab) + (n : ℝ) ^ (-C₀) + Real.sqrt η) ≤ (n : ℝ) * (3 * (n : ℝ) ^ (-C₀)) :=
      mul_le_mul_of_nonneg_left (by linarith) hnNonneg.le
    nlinarith
  have hsq : Real.sqrt ((n : ℝ) * (x ^ (-Ab) + (n : ℝ) ^ (-C₀) + Real.sqrt η)) ≤
      2 * (n : ℝ) ^ ((1 + -C₀) / 2) := by
    calc _ ≤ Real.sqrt (4 * (n : ℝ) ^ (1 + -C₀)) := Real.sqrt_le_sqrt hS
      _ = 2 * (n : ℝ) ^ ((1 + -C₀) / 2) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
          Real.sqrt_eq_rpow, ← Real.rpow_mul hnNonneg.le]
        congr 2; ring
  have hNPowLeXPow : (n : ℝ) ^ P = (n : ℝ) ^ (P : ℝ) := (Real.rpow_natCast _ _).symm
  have hA : (2 : ℝ) ^ h₀ * Real.sqrt ((n : ℝ) * (x ^ (-Ab) + (n : ℝ) ^ (-C₀) + Real.sqrt η)) ≤
      4 * (n : ℝ) ^ (-|C₁| - 1) := by
    calc _ ≤ (2 * (n : ℝ) ^ (P : ℝ)) * (2 * (n : ℝ) ^ ((1 + -C₀) / 2)) := by
          rw [← hNPowLeXPow]; exact mul_le_mul h2 hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * (n : ℝ) ^ ((P : ℝ) + (1 + -C₀) / 2) := by rw [← scale2]; ring
      _ ≤ 4 * (n : ℝ) ^ (-|C₁| - 1) :=
          mul_le_mul_of_nonneg_left (mono _ _ (by linarith [abs_nonneg C₁])) (by norm_num)
  have hB : Real.sqrt ((n : ℝ) / 2 ^ h₀) ≤ (n : ℝ) ^ (-|C₁| - 1) := by
    calc _ ≤ Real.sqrt ((n : ℝ) ^ (1 - (P : ℝ))) := by
          apply Real.sqrt_le_sqrt
          rw [Real.rpow_sub hnNonneg, Real.rpow_one, ← hNPowLeXPow]
          exact div_le_div_of_nonneg_left hnNonneg.le (pow_pos hnNonneg P) h1
      _ = (n : ℝ) ^ ((1 - (P : ℝ)) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnNonneg.le]; congr 1; ring
      _ ≤ _ := mono _ _ (by linarith [abs_nonneg C₁])
  have e1 : (n : ℝ) ^ (-|C₁| - 1) = (n : ℝ) ^ (-|C₁|) / n := by
    rw [Real.rpow_sub hnNonneg, Real.rpow_one]
  have hq : 0 ≤ (n : ℝ) ^ (-|C₁|) := Real.rpow_nonneg hnNonneg.le _
  calc K * (_ + _) ≤ K * (4 * (n : ℝ) ^ (-|C₁| - 1) + (n : ℝ) ^ (-|C₁| - 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) (by linarith)
    _ = (5 * K / n) * (n : ℝ) ^ (-|C₁|) := by rw [e1]; ring
    _ ≤ 1 * (n : ℝ) ^ (-|C₁|) := by
        apply mul_le_mul_of_nonneg_right _ hq
        rw [div_le_one hnNonneg]; linarith
    _ = _ := one_mul _

theorem dyadic_scaled_error_le_neg_rpow {x K C₁ A Ab η : ℝ} {n P h₀ : ℕ} (hx : 1 ≤ x) (hK : 0 ≤ K) (hKx : 4 * K ≤ x) (hn : (n : ℝ) ≤ x)
    (h2 : (2 : ℝ) ^ h₀ ≤ 2 * (n : ℝ) ^ P) (hP' : (P : ℝ) ≤ 2 * |C₁| + 4) (hAbLower2 : |A| + 8 * |C₁| + 28 ≤ Ab)
    (hη : 0 < η) (hEtaLeNegPow : η ≤ x ^ (-(2 * Ab))) :
    K * 2 ^ h₀ * (x ^ (-Ab) + Real.sqrt η) ≤ x ^ (-|A|) := by
  have hx0 : 0 < x := by linarith
  have mono : ∀ e f : ℝ, e ≤ f → x ^ e ≤ x ^ f := fun e f h => Real.rpow_le_rpow_of_exponent_le hx h
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hSqrtEtaLe : Real.sqrt η ≤ x ^ (-Ab) := by
    calc Real.sqrt η ≤ Real.sqrt (x ^ (-(2 * Ab))) := Real.sqrt_le_sqrt hEtaLeNegPow
      _ = x ^ (-Ab) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; congr 1; ring
  have hTwoPowLe10 : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (P : ℝ) := by
    have hNPowLeXPow : (n : ℝ) ^ P ≤ x ^ (P : ℝ) := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hnNonneg hn P
    linarith
  have hxA : 0 ≤ x ^ (-Ab) := Real.rpow_nonneg hx0.le _
  have hxP : 0 ≤ x ^ (P : ℝ) := Real.rpow_nonneg hx0.le _
  calc K * 2 ^ h₀ * (x ^ (-Ab) + Real.sqrt η) ≤ K * (2 * x ^ (P : ℝ)) * (2 * x ^ (-Ab)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTwoPowLe10 hK) (by linarith) (by positivity) (by positivity)
    _ = (4 * K) * (x ^ (P : ℝ) * x ^ (-Ab)) := by ring
    _ = (4 * K) * x ^ ((P : ℝ) + -Ab) := by rw [Real.rpow_add hx0]
    _ ≤ x * x ^ ((P : ℝ) + -Ab) := mul_le_mul_of_nonneg_right hKx (Real.rpow_nonneg hx0.le _)
    _ = x ^ (1 + ((P : ℝ) + -Ab)) := by rw [Real.rpow_add hx0 1, Real.rpow_one]
    _ ≤ x ^ (-|A|) := mono _ _ (by linarith [abs_nonneg C₁])

end ZetaTheory.SieveParams.towerOutputBound.PowerEstimates4
