/- Reading edition
Derives frame value context bounds from Frobenius height estimates by expressing several
fractional powers of J as integer powers of its twentieth root.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm NumberField HeightElimination

namespace FrameValueContextBounds

private theorem rpow_one_div_twenty_pow2 {J : ℝ} (hIndexJ : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hIndexJ]
  congr 1
  ring

private theorem exists_twentieth_root_power_system {J : ℝ} (hIndexJ : 0 ≤ J) :
    ∃ v : ℝ, 0 ≤ v ∧ J = v ^ 20 ∧ J ^ (1 / 10 : ℝ) = v ^ 2 ∧ J ^ (1 / 5 : ℝ) = v ^ 4 ∧
      J ^ (3 / 5 : ℝ) = v ^ 12 ∧ J ^ (5 / 4 : ℝ) = v ^ 25 := by
  refine ⟨J ^ (1 / 20 : ℝ), Real.rpow_nonneg hIndexJ _, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [rpow_one_div_twenty_pow2 hIndexJ] <;> norm_num

end FrameValueContextBounds

set_option maxHeartbeats 400000 in
theorem frobenius_height_reduction : houseReduction := by
  intro hf pb A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨hLe3, hlt, -, ⟨hBaseCondition2, -, hInnerSpec⟩, hProductBound3, hDim5, hKParam, hStepError, hcard, hSize, -, hnt⟩ := pb hP
  obtain ⟨hQSize, hnNonneg, hnLeQ2, hVGe8, hUt⟩ := hP.par.Q_lower_bound
  obtain ⟨hc₀, hBound2, hLogP2, hLamBound, hκ, -, hUpperBound2, hη⟩ := hP.above.eq
  obtain ⟨-, -, -, hTotalBound2⟩ := hP.par.size
  have hJLower : (20 : ℝ) ≤ J := hP.hundred_le_lam.powerBound3
  have hJNonneg : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨v, hNz2, hPosVal, hAux2, h5, hCoeffLe5, hArith3⟩ := FrameValueContextBounds.exists_twentieth_root_power_system hJNonneg
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hQSize
  have hqLower : (1 : ℝ) ≤ Q := by linarith
  have hqPos2 : (0 : ℝ) < Q := by linarith
  have hQLower2 : (Q : ℝ) ^ 100 ≤ U := by
    have hLogQUpper : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans hBaseCondition2
    exact_mod_cast hLogQUpper
  have hu : (100 : ℝ) ≤ U := hq.trans ((le_self_pow₀ hqLower (by norm_num)).trans hQLower2)
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hut : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have htLower : 1 ≤ t := (one_le_pow₀ hu1).trans hUt
  have hPos12 : 0 ≤ t := by linarith
  have hqt : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ t := fun k hk =>
    calc (Q : ℝ) ^ k ≤ (Q : ℝ) ^ 300 := pow_le_pow_right₀ hqLower hk
      _ = ((Q : ℝ) ^ 100) ^ 3 := by ring
      _ ≤ (U : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hQLower2 3
      _ ≤ t := hut 3 (by norm_num)
  rw [hAux2] at hlt
  have hLamNonneg : (0 : ℝ) ≤ S.lam := S.lam.2
  have hOneLeLam : (1 : ℝ) ≤ S.lam := (one_le_pow₀ htLower).trans hLe3
  have hPowLeV : ∀ k ≤ 49, t ^ k ≤ v ^ 2 := fun k hk =>
    calc t ^ k ≤ t ^ 49 := pow_le_pow_right₀ htLower hk
      _ = t ^ 20 * t ^ 29 := by ring
      _ ≤ S.lam * t ^ 29 := by gcongr
      _ ≤ v ^ 2 := hlt
  have hLamAux2 : (S.lam : ℝ) ≤ v ^ 2 := (le_mul_of_one_le_right hLamNonneg (one_le_pow₀ htLower)).trans hlt
  have htv : t ≤ v := by
    have h2 : t ^ 2 ≤ v ^ 2 := hPowLeV 2 (by norm_num)
    exact (pow_le_pow_iff_left₀ hPos12 hNz2 (by norm_num)).1 h2
  have hv1 : 1 ≤ v := htLower.trans htv
  have hVEq : ∀ {a c : ℕ}, a ≤ c → v ^ a ≤ v ^ c := fun h => pow_le_pow_right₀ hv1 h
  have hqv : ∀ k ≤ 300, ∀ m ≠ 0, (Q : ℝ) ^ k ≤ v ^ m := fun k hk m hm =>
    ((hqt k hk).trans htv).trans (le_self_pow₀ hv1 hm)
  have hTLeV : t ≤ v ^ 2 := by simpa using hPowLeV 1 (by norm_num)
  have hVLeJ : v ^ 2 ≤ J := hPosVal ▸ hVEq (by norm_num)
  have htJ : t ≤ J := hTLeV.trans hVLeJ
  have hLamJ2 : (S.lam : ℝ) ≤ J := hLamAux2.trans hVLeJ
  have hQBound4 : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ J := fun k hk => (hqt k hk).trans htJ
  have hρ : (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 := Nat.floor_le (by positivity)
  have hRhoPos : (0 : ℝ) ≤ ⌊v ^ 2⌋₊ := Nat.cast_nonneg _
  have hOneLeULam : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hOneLeLam
  have hRhoLe8 : ((liftContext S V U J t).ρ : ℝ) ≤ 2 * (U : ℝ) ^ 9 * S.lam := by
    have := Nat.ceil_lt_add_one (R := ℝ) (a := (U : ℝ) ^ 9 * S.lam) (by linarith)
    change ((⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hOneLeRho3 : 1 ≤ (liftContext S V U J t).ρ := Nat.ceil_pos.2 (lt_of_lt_of_le one_pos hOneLeULam)
  have hKBound : (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((liftContext S V U J t).ρ : ℝ)) ≤ v ^ 2 :=
    calc (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((liftContext S V U J t).ρ : ℝ))
          ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam)) := by gcongr
      _ = S.lam * ((Q : ℝ) ^ 167 * (2 * (U : ℝ) ^ 9)) := by ring
      _ ≤ S.lam * (t * t) := by
          gcongr
          · exact hqt 167 (by norm_num)
          · calc 2 * (U : ℝ) ^ 9 ≤ U * (U : ℝ) ^ 9 := by gcongr; linarith
              _ = (U : ℝ) ^ 10 := by ring
              _ ≤ t := hut 10 (by norm_num)
      _ ≤ S.lam * t ^ 29 := by
          rw [← sq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ htLower (by norm_num)) hLamNonneg
      _ ≤ v ^ 2 := hlt
  have hOmegaPos : (Ω.r : ℝ) ≤ U := by exact_mod_cast hInnerSpec
  obtain ⟨-, -, -, -, -, -, -, hLowerAux2, -⟩ := hf (0 : 𝓞 A.F) 0
  have hNonnegF : 0 ≤ presentationLiftBound A.F n := by unfold presentationLiftBound; positivity
  have hFactorAux6 : 0 ≤ logApproximationScale A.F := hP.par.size.2.1
  have hQMulLe2 : (Q : ℝ) * degreeErrorConstant A.F ≤ J :=
    calc (Q : ℝ) * degreeErrorConstant A.F ≤ (Q : ℝ) ^ 100 * degreeErrorConstant A.F := by
          gcongr; exact le_self_pow₀ hqLower (by norm_num)
      _ ≤ (Q : ℝ) ^ 100 * (logApproximationScale A.F + degreeErrorConstant A.F + presentationLiftBound A.F n) := by
          gcongr; linarith
      _ ≤ J := hTotalBound2
  have hLeJDivQ : degreeErrorConstant A.F ≤ J / Q := by
    rw [le_div_iff₀ hqPos2, mul_comm]; exact hQMulLe2
  refine
    { Q_lower_bound := hQSize
      hNPos5 := hnNonneg
      scaled_linear_term_le_fourth_pow := hnLeQ2
      powerBound3 := hQBound4 60 (by norm_num)
      logEventually := ?_
      ackermannBound2 := ?_
      tr := ?_
      sizeLogCost := ?_
      low := ?_
      levelBounds3 := ?_
      width_params_exist := ?_
      hProb2 := ?_
      xs2 := ?_
      joinShiftedUnit := ?_
      nodes := ?_
      hCardBound4 := ?_
      field := ?_
      depth := hP.par.depth.2.2 }
  ·
    change (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    exact (hqt 60 (by norm_num)).trans ((le_self_pow₀ htLower (by norm_num)).trans hLe3)
  ·
    change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [hκ, hLamBound]
    obtain ⟨k1_2, k2, -, hFirstTerm⟩ := hP.num.ackermannBound2
    exact ⟨k1_2.trans k2, hFirstTerm⟩
  ·
    change S.translateWitt ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨hStepError.trans (one_div_le_one_div_of_le (by positivity) (hqt 60 (by norm_num))), ?_⟩
    rw [hη, hP.num.η, inv_pow, one_div]
    exact inv_anti₀ (by positivity) ((hQBound4 60 (by norm_num)).trans (le_self_pow₀ hJ1 (by norm_num)))
  ·
    change S.sizeLogCost ≤ J / (Q : ℝ) ^ 60
    rw [hCoeffLe5] at hProductBound3
    rw [le_div_iff₀ (by positivity)]
    have hAuxBound : (Q : ℝ) ^ 60 ≤ v ^ 8 := hqv 60 (by norm_num) 8 (by norm_num)
    calc S.sizeLogCost * (Q : ℝ) ^ 60 ≤ v ^ 12 * v ^ 8 := mul_le_mul hProductBound3 hAuxBound (by positivity) (by positivity)
      _ = J := by rw [hPosVal]; ring
  ·
    change Q ^ 200 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.depth5 ∧
      (Q : ℝ) ^ 200 * ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2 ≤ S.Db ∧ J ≤ J ^ 2 ∧
        (S.lam : ℝ) ≤ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)
    rw [hAux2]
    have hQ200LeV : (Q : ℝ) ^ 200 ≤ v ^ 2 := (hqt 200 (by norm_num)).trans hTLeV
    have h4 : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 4 :=
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 * v ^ 2 := mul_le_mul hQ200LeV hρ hRhoPos (by positivity)
        _ = v ^ 4 := by ring
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · have : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ S.depth5 := h4.trans (h5 ▸ hSize)
      exact_mod_cast this
    · rw [hUpperBound2, hP.num.Db]
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) * J ^ 2 ≤ v ^ 4 * J ^ 2 := by gcongr
        _ ≤ J * J ^ 2 := by gcongr; exact hPosVal ▸ hVEq (by norm_num)
        _ = J ^ 3 := by ring
    · have hN : (S.lam : ℝ) = ((⌈t ^ b⌉₊ : ℕ) : ℝ) := by rw [hLamBound]; exact hP.num.lam
      rw [hN]
      exact_mod_cast Nat.le_floor (hN ▸ hLamAux2)
  ·
    change 0 ≤ S.levelBounds3 ∧ (Q : ℝ) ^ 20 * S.levelBounds3 ≤ J ^ 6 ∧
      (Q : ℝ) ^ 20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2) ≤ S.η * J ^ 6
    rw [hAux2, hη, hP.num.η]
    have h21 : 24 * (Q : ℝ) ^ 20 ≤ J :=
      calc 24 * (Q : ℝ) ^ 20 ≤ Q * (Q : ℝ) ^ 20 := by gcongr; linarith
        _ = (Q : ℝ) ^ 21 := by ring
        _ ≤ J := hQBound4 21 (by norm_num)
    have hPow20 : (Q : ℝ) ^ 20 ≤ v ^ 2 :=
      (hqt 20 (by norm_num)).trans hTLeV
    refine ⟨hDim5, ?_, ?_⟩
    · calc (Q : ℝ) ^ 20 * S.levelBounds3 ≤ (Q : ℝ) ^ 20 * (24 * J ^ 5) := by gcongr
        _ = (24 * (Q : ℝ) ^ 20) * J ^ 5 := by ring
        _ ≤ J * J ^ 5 := by gcongr
        _ = J ^ 6 := by ring
    · have hFourAux : J⁻¹ ^ 2 * J ^ 6 = J ^ 4 := by
        have : J ≠ 0 := by linarith
        field_simp
      rw [hFourAux]
      calc (Q : ℝ) ^ 20 * ((⌊v ^ 2⌋₊ : ℝ) * J ^ 2) ≤ v ^ 2 * (v ^ 2 * J ^ 2) := by gcongr
        _ = v ^ 4 * J ^ 2 := by ring
        _ ≤ J ^ 2 * J ^ 2 := by
            gcongr; rw [hPosVal, ← pow_mul]; exact hVEq (by norm_num)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.card
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr; exact hQBound4 60 (by norm_num)
      _ = J ^ 7 := by ring
      _ < J ^ 8 := pow_lt_pow_right₀ (by linarith) (by norm_num)
      _ ≤ S.card := hcard
  ·
    change 0 < Real.exp (-10 * t) ∧
      (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * S.linearTerm - t ^ 2) ≤ Real.exp (-10 * t)
    rw [hLogP2, hP.num.linearTerm]
    refine ⟨Real.exp_pos _, ?_⟩
    have hrNeTop : (Ω.r : ℝ) ≤ t := by linarith [hut 1 (by norm_num), pow_one (U : ℝ)]
    have hTwoPos : (2 : ℝ) ^ Ω.r ≤ Real.exp t :=
      calc (2 : ℝ) ^ Ω.r ≤ Real.exp 1 ^ Ω.r :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
        _ = Real.exp (Ω.r * 1) := (Real.exp_nat_mul 1 Ω.r).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
    have hQ80LeExp : (Q : ℝ) ^ 80 ≤ Real.exp t :=
      (hqt 80 (by norm_num)).trans (by linarith [Real.add_one_le_exp t])
    have hLin2 : (n : ℝ) * (11 * t) - t ^ 2 ≤ -20 * t :=
      calc (n : ℝ) * (11 * t) - t ^ 2 = t * (11 * n - t) := by ring
        _ ≤ t * (-20) := mul_le_mul_of_nonneg_left (by linarith) hPos12
        _ = -20 * t := by ring
    calc (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * (11 * t) - t ^ 2)
          ≤ Real.exp t * Real.exp t * Real.exp (-20 * t) := by
          gcongr
      _ = Real.exp (-18 * t) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-10 * t) := Real.exp_le_exp.2 (by linarith)
  ·
    change 1 ≤ t ^ 2 ∧ 0 ≤ S.linearTerm ∧ t ^ 2 + S.linearTerm ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * 0 * (Ω.r : ℝ) ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ∧
        J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ≤ 2 * (J / (Q : ℝ) ^ 12) ∧ (0 : ℝ) ≤ 0
    rw [hLogP2, hP.num.linearTerm]
    refine ⟨one_le_pow₀ htLower, by linarith, ?_, by simp, ?_, le_rfl⟩
    · rw [le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ (12 * t ^ 2) * (Q : ℝ) ^ 60 := by
            gcongr; linarith [le_self_pow₀ htLower two_ne_zero]
        _ = t ^ 2 * (12 * (Q : ℝ) ^ 60) := by ring
        _ ≤ t ^ 2 * t := by
            gcongr
            calc 12 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := by gcongr; linarith
              _ = (Q : ℝ) ^ 61 := by ring
              _ ≤ t := hqt 61 (by norm_num)
        _ = t ^ 3 := by ring
        _ ≤ J := (hPowLeV 3 (by norm_num)).trans hVLeJ
    · have hAux : 3 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 3 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (3 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * (Q * (Q : ℝ) ^ 12) := by gcongr; linarith
          _ = t ^ 2 * (Q : ℝ) ^ 13 := by ring
          _ ≤ t ^ 2 * t := by gcongr; exact hqt 13 (by norm_num)
          _ = t ^ 3 := by ring
          _ ≤ J := (hPowLeV 3 (by norm_num)).trans hVLeJ
      linarith
  ·
    intro P hPBound2
    obtain ⟨p1, p2⟩ := hP.num.joinShiftedUnit P.1 (hP.above.mem P hPBound2)
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P.1 : ℕ) : ℝ)
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ hLamNonneg hLamJ2 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change Q ^ 122 ≤ Q ^ 122 ∧ Q ^ 122 * (Q ^ 45 * (liftContext S V U J t).ρ) ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2 ∧ 2 * Q ^ 122 < S.pmin ∧
      ((Q ^ 122 : ℕ) : ℝ) ≤ Real.exp (t ^ 2) ∧
      boxErrorTerm S.c₀ (Q ^ 122) (Q ^ 45 * (liftContext S V U J t).ρ) (Q ^ 122) ≤ J ∧
      20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)) ^ 2 * J ≤ J ^ 2 ∧ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤ J
    rw [hAux2, hArith3]
    have hRhoLe4 : (⌊v ^ 2⌋₊ : ℝ) ≤ J := hρ.trans hVLeJ
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, hRhoLe4⟩
    · apply Nat.le_floor
      push_cast
      exact hKBound
    · push_cast
      have hPowLe2 : (Q : ℝ) ^ 122 ≤ v ^ 15 := hqv 122 (by norm_num) 15 (by norm_num)
      calc (Q : ℝ) ^ 122 * v ^ 25 ≤ v ^ 15 * v ^ 25 := by gcongr
        _ = J ^ 2 := by rw [hPosVal]; ring
    · rw [hBound2]
      have hp : (2 * (Q : ℝ) ^ 122) < S₀.pmin :=
        calc 2 * (Q : ℝ) ^ 122 < Q * (Q : ℝ) ^ 122 := by gcongr; linarith
          _ = (Q : ℝ) ^ 123 := by ring
          _ ≤ J := hQBound4 123 (by norm_num)
          _ ≤ J ^ 10 := le_self_pow₀ hJ1 (by norm_num)
          _ ≤ S₀.pmin := hP.num.pmin
      exact_mod_cast hp
    · push_cast
      calc (Q : ℝ) ^ 122 ≤ t := hqt 122 (by norm_num)
        _ ≤ t ^ 2 := le_self_pow₀ htLower (by norm_num)
        _ ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
    · rw [hc₀]
      unfold boxErrorTerm
      push_cast
      have hXZero : (0 : ℝ) ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((liftContext S V U J t).ρ : ℝ)) := by
        positivity
      generalize (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((liftContext S V U J t).ρ : ℝ)) = X at hXZero hKBound ⊢
      have hc : 4000 * (Q : ℝ) ^ 122 ≤ v ^ 14 :=
        calc 4000 * (Q : ℝ) ^ 122 ≤ Q * Q * (Q : ℝ) ^ 122 := by gcongr; nlinarith
          _ = (Q : ℝ) ^ 124 := by ring
          _ ≤ v ^ 14 := hqv 124 (by norm_num) 14 (by norm_num)
      calc (2000 : ℝ) * X ^ 2 * Real.log (2 * (Q : ℝ) ^ 122 * X)
            ≤ 2000 * X ^ 2 * (2 * (Q : ℝ) ^ 122 * X) :=
            mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
        _ = (4000 * (Q : ℝ) ^ 122) * X ^ 3 := by ring
        _ ≤ v ^ 14 * (v ^ 2) ^ 3 := by gcongr
        _ = J := by rw [hPosVal]; ring
    · calc 20 * (⌊v ^ 2⌋₊ : ℝ) ^ 2 * J ≤ 20 * (v ^ 2) ^ 2 * J := by gcongr
        _ ≤ v ^ 20 * J := by
            gcongr
            calc 20 * (v ^ 2) ^ 2 ≤ v * v ^ 4 := by rw [← pow_mul]; gcongr; linarith
              _ = v ^ 5 := by ring
              _ ≤ v ^ 20 := hVEq (by norm_num)
        _ = J ^ 2 := by rw [← hPosVal]; ring
  ·
    change Q ^ 45 * (liftContext S V U J t).ρ ≤ Q ^ 45 * (liftContext S V U J t).ρ ∧
      1 ≤ (liftContext S V U J t).ρ ∧ (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ J ^ (5 / 4 : ℝ) ∧
      6 * √(((Q ^ 45 * (liftContext S V U J t).ρ : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    refine ⟨le_rfl, hOneLeRho3, ?_, ?_⟩
    · rw [hArith3]
      have h4 : (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ v ^ 4 :=
        calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ t ^ 58 * (S.lam : ℝ) ^ 2 := by
              gcongr; exact (hqt 30 (by norm_num)).trans (le_self_pow₀ htLower (by norm_num))
          _ = ((S.lam : ℝ) * t ^ 29) ^ 2 := by ring
          _ ≤ (v ^ 2) ^ 2 := by gcongr
          _ = v ^ 4 := by ring
      calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ v ^ 4 * v ^ 20 := by rw [hPosVal]; gcongr
        _ = v ^ 24 := by ring
        _ ≤ v ^ 25 := hVEq (by norm_num)
    · push_cast
      have hSixth4 : (0 : ℝ) < 6 * (Q : ℝ) ^ 60 := by positivity
      have hs : √((Q : ℝ) ^ 45 * ((liftContext S V U J t).ρ : ℝ)) ≤
          (S.lam : ℝ) / (6 * (Q : ℝ) ^ 60) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, le_div_iff₀ (by positivity)]
        have hPowerLower : 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ S.lam :=
          calc 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ Q * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 := by
                gcongr; linarith
            _ = (Q : ℝ) ^ 166 * (U : ℝ) ^ 9 := by ring
            _ ≤ t * t := by gcongr; exacts [hqt 166 (by norm_num), hut 9 (by norm_num)]
            _ = t ^ 2 := by ring
            _ ≤ t ^ 20 := pow_le_pow_right₀ htLower (by norm_num)
            _ ≤ S.lam := hLe3
        calc (Q : ℝ) ^ 45 * ((liftContext S V U J t).ρ : ℝ) * (6 * (Q : ℝ) ^ 60) ^ 2
              ≤ (Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam) * (6 * (Q : ℝ) ^ 60) ^ 2 := by gcongr
          _ = S.lam * (72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9) := by ring
          _ ≤ S.lam * S.lam := by gcongr
          _ = (S.lam : ℝ) ^ 2 := by ring
      calc 6 * √((Q : ℝ) ^ 45 * ((liftContext S V U J t).ρ : ℝ))
            ≤ 6 * ((S.lam : ℝ) / (6 * (Q : ℝ) ^ 60)) := by gcongr
        _ = (S.lam : ℝ) / (Q : ℝ) ^ 60 := by field_simp
  ·
    change degreeErrorConstant A.F ≤ J ∧ (Ω.r : ℝ) ≤ J / (Q : ℝ) ∧ ∀ I, logHouse (Ω.mon I) ≤ J / (Q : ℝ)
    refine ⟨hLeJDivQ.trans (div_le_self hJNonneg hqLower), ?_, fun I => (Ω.le I).trans hLeJDivQ⟩
    rw [le_div_iff₀ hqPos2]
    calc (Ω.r : ℝ) * Q ≤ U * U := by
          gcongr; exact_mod_cast (le_self_pow₀ hqLower (by norm_num)).trans hQLower2
      _ = (U : ℝ) ^ 2 := by ring
      _ ≤ J := (hut 2 (by norm_num)).trans htJ
end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
