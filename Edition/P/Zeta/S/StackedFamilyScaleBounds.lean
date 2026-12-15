/- Reading edition
Proves an approximation estimate for stacked graded families from vanishing-weight data
and establishes explicit polynomial, logarithmic, and fractional-power inequalities for
large scaling parameters.
-/

module
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.ApproximationAdditivityAndConeReduction
public import P.Zeta.B.BalancedStackFilteredShift
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.PrimeCoordinates.R.RepresentsWithOppositeAlgebra

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PartitionPath

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem stacked_vanishing_approx_bound {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) (st α)) {S K : ℝ}
    (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ sc.ω.Λ) (hK0 : 0 ≤ K)
    (hRS : (Fintype.card σ : ℝ) * (sc.G + 1) ≤ S) (hBS : (Fintype.card σ : ℝ) * (sc.G + K) ≤ S)
    (hK : 10 ^ 4 * ((Fintype.card σ : ℝ) * (sc.G + 1) + 1) * Real.log S ≤ K) :
    HasUniformPathApproximation (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (Fintype.card σ * (sc.G + 1))
      (Fintype.card σ * (sc.G + K)) (Fintype.card σ * (sc.e + 1 / S)) := by
  intro X hX
  have hColNondeg : ∀ α, Uniform2 fun o => X o α := ZeroEstimates.nondegenerate_component3 (X := fun α o => X o α) hX
  have hS0 : 0 < S := by linarith
  have hGPos12 : 0 ≤ sc.G := by linarith [sc.hundred_le_T, sc.threshold_le_half]
  have he0 : 0 ≤ sc.e := sc.tPowInvPos.le
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hinv : ∀ n : ℝ, 0 ≤ n → n / S ≤ n := fun n hn => div_le_self hn (by linarith)
  let N := Fintype.card σ
  let rel : w.A.M.F → ℕ → Prop := fun x n => (n = 0 → x = 0) ∧ (1 ≤ n → n ≤ N →
    w.PathApproximation x (n * sc.G + ((n : ℝ) - 1) / S) (n * sc.G + ((n : ℝ) - 1) * K) (n * sc.e + ((n : ℝ) - 1) / S))
  have hbase : rel 0 0 := ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  have hRelBox : ∀ (x : w.A.M.F) (a : ℕ) (y : w.A.M.F) (b : ℕ), rel x a → rel y b → rel (box x y) (a + b) := by
    intro x a y b hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨fun hab => ?_, fun h1 hN => ?_⟩
    · rw [hx0 (by omega), hy0 (by omega), zero_box]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [hx0 rfl, zero_box]
      simpa using hy1 (by omega) (by omega)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [hy0 rfl, box_zero]
      simpa using hx1 ha (by omega)
    have hxa := hx1 ha (by omega)
    have hyb := hy1 hb (by omega)
    have hA1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hABLeN : (a : ℝ) + b ≤ N := by exact_mod_cast hN
    have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hra := hinv ((a : ℝ) - 1) (by linarith)
    have hInvB := hinv ((b : ℝ) - 1) (by linarith)
    have hADivNonneg : 0 ≤ ((a : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have hBDivNonneg : 0 ≤ ((b : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have hABound : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S ≤ S := by nlinarith
    have hRb : (b : ℝ) * sc.G + ((b : ℝ) - 1) / S ≤ S := by nlinarith
    have hAKBound : (a : ℝ) * sc.G + ((a : ℝ) - 1) * K ≤ S := by nlinarith
    have hBKBound : (b : ℝ) * sc.G + ((b : ℝ) - 1) * K ≤ S := by nlinarith
    have hA := ZetaTheory.WeightedStepFiberCompatibility.Approximation15.pathApprox_add (w := w) sc.ω hS hABound hRb hAKBound hBKBound hΛ hxa hyb
    refine ZeroEstimates.Setup2.PathApproximation.mono _ hA (le_of_eq ?_) ?_ (le_of_eq ?_)
    · push_cast; ring
    · have hsum : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1 ≤
          (N : ℝ) * (sc.G + 1) + 1 := by nlinarith
      have hProdBound : 10 ^ 4 * ((a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1) *
          Real.log S ≤ K := le_trans (by gcongr) hK
      push_cast
      nlinarith
    · push_cast; ring
  have hrel := relation_finset_box_sum (r := rel) hbase hRelBox (s := Finset.univ) (u := fun α => (J α).Y fun o => X o α)
    (c := fun _ => 1) (fun α _ => ⟨by simp, fun _ _ => by
      have := (J α).toRationalApproximantFamily.approx _ (hColNondeg α)
      simpa using this⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrel
  show w.PathApproximation (coneSum Finset.univ fun α => (J α).Y fun o => X o α) _ _ _
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hrel.1 hN]
    have hN' : (Fintype.card σ : ℝ) = 0 := by exact_mod_cast hN
    rw [hN']
    exact ⟨0, by simpa using IsRat.topPath w.additionLawsExistIff, by simp⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := hinv ((N : ℝ) - 1) (by linarith)
    refine ZeroEstimates.Setup2.PathApproximation.mono _ (hrel.2 hN le_rfl) ?_ ?_ ?_
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) / S ≤ N * (sc.G + 1)
      nlinarith
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) * K ≤ N * (sc.G + K)
      nlinarith
    · show (N : ℝ) * sc.e + ((N : ℝ) - 1) / S ≤ N * (sc.e + 1 / S)
      have : ((N : ℝ) - 1) / S ≤ N * (1 / S) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hS0.le
      linarith

theorem lower_bounds_of_growth_hypotheses {T G h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hHLower3 : T ^ 4000 ≤ h)
    (hG : (h * T) ^ 4000 ≤ G) : (10 : ℝ) ^ 9 ≤ T ∧ T ^ 2 ≤ h ∧ T ≤ h ∧ 10 ^ 6 * T ^ 3 ≤ G := by
  have hTLower : (10 : ℝ) ^ 9 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  clear hT
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (by norm_num) hTLower
  have hTPos4 : (0 : ℝ) < T := by linarith only [hOneLeT5]
  refine ⟨hTLower, le_trans (pow_le_pow_right₀ hOneLeT5 (by norm_num)) hHLower3,
    le_trans (le_self_pow₀ hOneLeT5 (by norm_num)) hHLower3, ?_⟩
  have h1 : T ^ 10 ≤ h * T :=
    calc T ^ 10 ≤ T ^ 4000 * T := by rw [← pow_succ]; exact pow_le_pow_right₀ hOneLeT5 (by norm_num)
      _ ≤ h * T := mul_le_mul_of_nonneg_right hHLower3 hTPos4.le
  have h2 : (1 : ℝ) ≤ h * T := le_trans (one_le_pow₀ hOneLeT5) h1
  have hT10LeG : T ^ 10 ≤ G := le_trans h1 (le_trans (le_self_pow₀ h2 (by norm_num)) hG)
  have h7 : (10 : ℝ) ^ 6 ≤ T ^ 7 :=
    le_trans (by norm_num) (le_trans hTLower (le_self_pow₀ hOneLeT5 (by norm_num)))
  calc 10 ^ 6 * T ^ 3 ≤ T ^ 7 * T ^ 3 := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = T ^ 10 := by ring
    _ ≤ G := hT10LeG

theorem scale_rpow_thousandth_bounds {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    0 ≤ T ^ (1 / 1000 : ℝ) ∧ T ^ (1 / 100 : ℝ) = (T ^ (1 / 1000 : ℝ)) ^ 10 ∧ T ^ (1 / 1000 : ℝ) ≤ T ∧
      2 * (T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ)) ≤ (T ^ (1 / 1000 : ℝ)) ^ 10 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hTPos4 : (0 : ℝ) < T := by linarith only [hOneLeT5]
  have hu0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos4.le _
  have hu2 : (2 : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hRootPow : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]; norm_num
    have h1 : (T ^ (1 / 1000 : ℝ)) ^ 1000 < (2 : ℝ) ^ 1000 := pow_lt_pow_left₀ hlt hu0 (by norm_num)
    have h2 : (2 : ℝ) ^ 1000 ≤ 10 ^ 5000 :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h3 : T < 2 ^ 1000 := hRootPow ▸ h1
    exact absurd (h2.trans hT) (not_le.mpr h3)
  refine ⟨hu0, ?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]; norm_num
  · calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = T := Real.rpow_one _
  · set u := T ^ (1 / 1000 : ℝ)
    have hU8Lower : (2 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) hu2 8
    have hU10Eq : u ^ 10 = (u * u) * u ^ 8 := by ring
    have h0 : 0 ≤ u * u := mul_nonneg hu0 hu0
    rw [hU10Eq]
    nlinarith only [hU8Lower, h0]


theorem scale_linear_combination_bounds {T G M ρ L : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (hTLeG : T ≤ G) (hSizeNonneg3 : 0 ≤ M) (hMLeT4 : M ≤ T) (hRhoInvLe2 : 1 ≤ ρ) (hRhoLeT : ρ ≤ T) (hLNonneg5 : 0 ≤ L)
    (hL : L ≤ 3 * G) :
    M * (G + 1) ≤ G ^ 2 ∧ M * (G + 1) ≤ G ^ 3 ∧
    ρ * (M * (G + 1)) + 20 * (ρ + 1) * T * (1 + L) + ρ + 3 ≤ G ^ 2 ∧
    M * (G + 1) + 40 * T * (1 + L) + 4 ≤ G ^ 2 ∧ 20 * T * (1 + L) + 1 ≤ G ^ 2 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hOneLeG10 : (1 : ℝ) ≤ G := by linarith
  have hGPos12 : (0 : ℝ) < G := by linarith
  have hTLeCube4 : T ≤ T ^ 3 := le_self_pow₀ hOneLeT5 (by norm_num)
  have hSqLeCube4 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hTPowLower4 : T ≤ T ^ 2 := le_self_pow₀ hOneLeT5 (by norm_num)
  have hScaledTCubeLeG : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have hCoeffTSqLeG : 163 * T ^ 2 ≤ G := by linarith
  have hTwoTLeG : 2 * T ≤ G := by linarith
  have hGLeSq : G ≤ G ^ 2 := le_self_pow₀ hOneLeG10 (by norm_num)
  have hEstimate231 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ hOneLeG10 (by norm_num)
  have hTLeTG : T ≤ T * G := le_mul_of_one_le_right hTPos4.le hOneLeG10
  have hMGAddOneLe : M * (G + 1) ≤ 2 * T * G := by
    have := mul_le_mul_of_nonneg_right hMLeT4 (show (0 : ℝ) ≤ G + 1 by linarith)
    linarith
  have hM2 : M * (G + 1) ≤ G ^ 2 := by
    have := mul_le_mul_of_nonneg_right hTwoTLeG hGPos12.le
    linarith
  have hT2GLe : 163 * T ^ 2 * G ≤ G ^ 2 := by
    have := mul_le_mul_of_nonneg_right hCoeffTSqLeG hGPos12.le
    linarith
  have hTGLe : T * G ≤ T ^ 2 * G := mul_le_mul_of_nonneg_right hTPowLower4 hGPos12.le
  have hLeGrowth : T ≤ T * G := le_mul_of_one_le_right hTPos4.le hOneLeG10
  have a3 : 4 * T ≤ T ^ 2 * G := by
    have : 4 ≤ T := by linarith
    have h4 := mul_le_mul_of_nonneg_right this hTPos4.le
    have h5 : T * T = T ^ 2 := by ring
    have hT2Le : T ^ 2 ≤ T ^ 2 * G := le_mul_of_one_le_right (by positivity) hOneLeG10
    linarith
  refine ⟨hM2, hM2.trans hEstimate231, ?_, ?_, ?_⟩
  · have a1 : ρ * (M * (G + 1)) ≤ T * (2 * T * G) :=
      mul_le_mul hRhoLeT hMGAddOneLe (by positivity) hTPos4.le
    have a2 : 20 * (ρ + 1) * T * (1 + L) ≤ 20 * (2 * T) * T * (4 * G) := by
      apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
      apply mul_le_mul_of_nonneg_right _ hTPos4.le
      linarith
    have e1 : T * (2 * T * G) = 2 * (T ^ 2 * G) := by ring
    have e2 : 20 * (2 * T) * T * (4 * G) = 160 * (T ^ 2 * G) := by ring
    linarith
  · have a2 : 40 * T * (1 + L) ≤ 40 * T * (4 * G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 40 * T * (4 * G) = 160 * (T * G) := by ring
    linarith
  · have a2 : 20 * T * (1 + L) ≤ 20 * T * (4 * G) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : 20 * T * (4 * G) = 80 * (T * G) := by ring
    linarith

theorem log_shift_parameter_bounds {T G M ρ K : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (hTLeG : T ≤ G) (hSizeNonneg3 : 0 ≤ M) (hMLeT4 : M ≤ T) (hRhoInvLe2 : 1 ≤ ρ) (hRhoLeT : ρ ≤ T)
    (hK : K = 10 ^ 4 * (M * (G + 1) + 1) * Real.log (G ^ 3)) :
    0 ≤ K ∧ M * (G + K) ≤ G ^ 3 ∧
    ρ * (M * (G + K)) + (ρ + 3) * (G ^ 2) ^ 6 * Real.log (G ^ 20) ≤ G ^ 20 / 10 ^ 9 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hOneLeG10 : (1 : ℝ) ≤ G := by linarith
  have hGPos12 : (0 : ℝ) < G := by linarith
  have hTLeCube4 : T ≤ T ^ 3 := le_self_pow₀ hOneLeT5 (by norm_num)
  have hSqLeCube4 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hTPowLower4 : T ≤ T ^ 2 := le_self_pow₀ hOneLeT5 (by norm_num)
  have hScaledTCubeLeG : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have hCoeffTSqLeG : 163 * T ^ 2 ≤ G := by linarith
  have hTwoTLeG : 2 * T ≤ G := by linarith
  have hGLeSq : G ≤ G ^ 2 := le_self_pow₀ hOneLeG10 (by norm_num)
  have hEstimate231 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ hOneLeG10 (by norm_num)
  have hLogGLe : Real.log G ≤ G := (Real.log_le_sub_one_of_pos hGPos12).trans (by linarith)
  have hLogG3 : Real.log (G ^ 3) ≤ 3 * G := by rw [Real.log_pow]; push_cast; linarith
  have hLogGCubeNonneg : 0 ≤ Real.log (G ^ 3) := Real.log_nonneg (one_le_pow₀ hOneLeG10)
  have hLeGrowth : T ≤ T * G := le_mul_of_one_le_right hTPos4.le hOneLeG10
  have hMGAddOneLe : M * (G + 1) ≤ 2 * T * G := by
    have := mul_le_mul_of_nonneg_right hMLeT4 (show (0 : ℝ) ≤ G + 1 by linarith)
    linarith
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hLogGCubeNonneg
  have hKLe : K ≤ 9 * 10 ^ 4 * T * G ^ 2 := by
    have h1 : M * (G + 1) + 1 ≤ 3 * T * G := by linarith
    rw [hK]
    calc 10 ^ 4 * (M * (G + 1) + 1) * Real.log (G ^ 3) ≤ 10 ^ 4 * (3 * T * G) * (3 * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hLogG3 hLogGCubeNonneg (by positivity)
      _ = 9 * 10 ^ 4 * T * G ^ 2 := by ring
  have hTGLeSq : T * G ≤ T ^ 2 * G ^ 2 := by
    have := mul_le_mul hTPowLower4 hGLeSq (by positivity) (by positivity)
    have e : T ^ 2 * G ^ 2 = T ^ 2 * G ^ 2 := rfl
    linarith
  have hMGAddKLe : M * (G + K) ≤ 10 ^ 5 * T ^ 2 * G ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hMLeT4 (show (0 : ℝ) ≤ G + K by linarith)
    have h2 : T * K ≤ T * (9 * 10 ^ 4 * T * G ^ 2) := mul_le_mul_of_nonneg_left hKLe hTPos4.le
    have e1 : T * (G + K) = T * G + T * K := by ring
    have e2 : T * (9 * 10 ^ 4 * T * G ^ 2) = 9 * 10 ^ 4 * (T ^ 2 * G ^ 2) := by ring
    have hRingEq : 10 ^ 5 * T ^ 2 * G ^ 2 = 10 ^ 5 * (T ^ 2 * G ^ 2) := by ring
    linarith
  have hScaledTSqLeG : 10 ^ 5 * T ^ 2 ≤ G := by linarith
  refine ⟨hK0, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hScaledTSqLeG (show (0 : ℝ) ≤ G ^ 2 by positivity)
    have h3 : G * G ^ 2 = G ^ 3 := by ring
    linarith
  · have hRhoMLe : ρ * (M * (G + K)) ≤ G ^ 3 := by
      have h1 := mul_le_mul hRhoLeT hMGAddKLe (by positivity) hTPos4.le
      have h2 := mul_le_mul_of_nonneg_right hScaledTCubeLeG (show (0 : ℝ) ≤ G ^ 2 by positivity)
      have h3 : T * (10 ^ 5 * T ^ 2 * G ^ 2) = 10 ^ 5 * T ^ 3 * G ^ 2 := by ring
      have h4 : G * G ^ 2 = G ^ 3 := by ring
      linarith
    have hLogG20 : Real.log (G ^ 20) ≤ 20 * G := by rw [Real.log_pow]; push_cast; linarith
    have hLogGPowNonneg2 : 0 ≤ Real.log (G ^ 20) := Real.log_nonneg (one_le_pow₀ hOneLeG10)
    have hProdLe : (ρ + 3) * (G ^ 2) ^ 6 * Real.log (G ^ 20) ≤ (4 * G) * G ^ 12 * (20 * G) := by
      rw [← pow_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hLogG20 hLogGPowNonneg2
        (by positivity)
    have hProdEq : (4 * G) * G ^ 12 * (20 * G) = 80 * G ^ 14 := by ring
    have hG3LeG14 : G ^ 3 ≤ G ^ 14 := pow_le_pow_right₀ hOneLeG10 (by norm_num)
    have hG6Lower : 81 * 10 ^ 9 ≤ G ^ 6 := by
      have hGLower : (10 : ℝ) ^ 15 ≤ G := by linarith
      have := le_self_pow₀ hOneLeG10 (show 6 ≠ 0 by norm_num)
      linarith
    have hG20Lower : 81 * 10 ^ 9 * G ^ 14 ≤ G ^ 20 := by
      have hG20Split : G ^ 20 = G ^ 6 * G ^ 14 := by ring
      rw [hG20Split]
      exact mul_le_mul_of_nonneg_right hG6Lower (by positivity)
    rw [le_div_iff₀ (by norm_num)]
    linarith

theorem scale_error_term_bounds {T G M e : ℝ} (hT : (10 : ℝ) ^ 9 ≤ T) (hG : 10 ^ 6 * T ^ 3 ≤ G)
    (hTLeG : T ≤ G) (hMLeT4 : M ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 2)⁻¹) :
    M * (e + 1 / G ^ 3) + 6 * (1 / G ^ 2) ≤ 3 * (1 / T) ∧ 3 * (1 / G ^ 2) ≤ 3 * (1 / T) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hOneLeG10 : (1 : ℝ) ≤ G := by linarith
  have hGPos12 : (0 : ℝ) < G := by linarith
  have hTLeCube4 : T ≤ T ^ 3 := le_self_pow₀ hOneLeT5 (by norm_num)
  have hSqLeCube4 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hTPowLower4 : T ≤ T ^ 2 := le_self_pow₀ hOneLeT5 (by norm_num)
  have hScaledTCubeLeG : 10 ^ 5 * T ^ 3 ≤ G := by linarith
  have hCoeffTSqLeG : 163 * T ^ 2 ≤ G := by linarith
  have hTwoTLeG : 2 * T ≤ G := by linarith
  have hGLeSq : G ≤ G ^ 2 := le_self_pow₀ hOneLeG10 (by norm_num)
  have hEstimate231 : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ hOneLeG10 (by norm_num)
  have d1 : M * e ≤ 1 / T := by
    have h2 : T * (T ^ 2)⁻¹ = 1 / T := by field_simp
    calc M * e ≤ T * e := mul_le_mul_of_nonneg_right hMLeT4 he0
      _ ≤ T * (T ^ 2)⁻¹ := mul_le_mul_of_nonneg_left he hTPos4.le
      _ = 1 / T := h2
  have d2 : M * (1 / G ^ 3) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hTPos4]
    have h1 := mul_le_mul_of_nonneg_right hMLeT4 hTPos4.le
    have h2 : T * T = T ^ 2 := by ring
    have h3 : G ≤ G ^ 3 := le_self_pow₀ hOneLeG10 (by norm_num)
    linarith
  have d3 : 6 * (1 / G ^ 2) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hTPos4]
    linarith
  have hInvLe : 1 / G ^ 2 ≤ 1 / T := one_div_le_one_div_of_le hTPos4 (hTLeG.trans hGLeSq)
  have e1 : M * (e + 1 / G ^ 3) = M * e + M * (1 / G ^ 3) := by ring
  constructor <;> linarith

end ZetaTheory.PartitionPath
