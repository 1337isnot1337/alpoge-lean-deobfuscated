/- Reading edition
Constructs Witt polynomial inputs for a transfer certificate from a family of vanishing
weight systems, using rational approximation of iterated sums and prime weightings with
arbitrarily large parameter.
-/

module

public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.ZeroEstimates.R.RationalBoxSumApproximation
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.ZeroEstimates.I.IntegerStepRationalApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WittInputTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

theorem exists_weighting_large_level (L : ℝ) : ∃ ω : PrimeWeights2, L ≤ ω.Λ := by
  set Λ : ℝ := max L 1 with hΛ
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (⌈Real.exp Λ⌉₊ + 7)
  have hSevenLeP : 7 ≤ p := by omega
  have hpe : Real.exp Λ ≤ p := by
    have h1 : Real.exp Λ ≤ (⌈Real.exp Λ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp Λ⌉₊ : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : ⌈Real.exp Λ⌉₊ ≤ p)
    linarith
  have hLogBound28 : Λ ≤ Real.log p := by
    rw [← Real.log_exp Λ]; exact Real.log_le_log (Real.exp_pos _) hpe
  let P : Nat.Primes := ⟨p, hpp⟩
  refine ⟨PrimeWeights2.mk {P} (fun Q => if Q = P then 1 else 0) Λ hLambdaPos ?_ ?_ ?_ ?_ ?_, le_max_left _ _⟩
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    exact hSevenLeP
  · intro Q
    split_ifs <;> norm_num
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    simp [hQ]
  · simp
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    simp only [↓reduceIte]
    rw [le_div_iff₀ hLambdaPos, one_mul]
    exact hLogBound28

private theorem exists_bounded_approx_foldr_box (ω : PrimeWeights2) {S R₀ B₀ : ℝ} {N : ℕ} (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ ω.Λ)
    (hR₀ : 0 ≤ R₀) (hB₀ : 0 ≤ B₀) (hRS : R₀ ≤ S) (hBS : B₀ ≤ S) (hScaledSumLeS : (N : ℝ) * (R₀ + 1 / S) ≤ S)
    (hLogEstimate8 : (N : ℝ) * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) ≤ S)
    {σ : Type} (u : σ → w.A.M.F) :
    ∀ l : List σ, l.length ≤ N → (∀ i ∈ l, IsRat w.d (u i) R₀ B₀) →
      ∃ z, IsRat w.d z (l.length * (R₀ + 1 / S))
          (l.length * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S)) ∧
        dist z ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (1 / S) := by
  have hS0 : 0 < S := by linarith
  have hDeltaLower3 : 0 ≤ 1 / S := by positivity
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have hLogBound28 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hRAddInvSNonneg : 0 ≤ R₀ + 1 / S := by linarith
  have hLogBoundNonneg : 0 ≤ B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S := by positivity
  intro l
  induction l with
  | nil =>
    intro _ _
    exact ⟨0, by simpa using IsRat.topPath w.additionLawsExistIff, by simp⟩
  | cons a l ih =>
    intro hlen hl
    simp only [List.length_cons, List.map_cons, List.foldr_cons] at hlen ⊢
    have hl' : ∀ i ∈ l, IsRat w.d (u i) R₀ B₀ := fun i hi => hl i (List.mem_cons_of_mem a hi)
    obtain ⟨z, hz, hd⟩ := ih (by omega) hl'
    have hLengthAddOneLeN : (l.length : ℝ) + 1 ≤ N := by exact_mod_cast hlen
    have hLengthMulRadiusLe : (l.length : ℝ) * (R₀ + 1 / S) ≤ N * (R₀ + 1 / S) :=
      mul_le_mul_of_nonneg_right (by linarith) hRAddInvSNonneg
    have hLengthMulLogBoundLe : (l.length : ℝ) * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) ≤
        N * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) :=
      mul_le_mul_of_nonneg_right (by linarith) hLogBoundNonneg
    obtain ⟨z', hz', hd', -⟩ := exists_rat_box_sum_approx w.additionLawsExistIff ω hS le_rfl hδ1 hRS (hLengthMulRadiusLe.trans hScaledSumLeS) hBS
      (hLengthMulLogBoundLe.trans hLogEstimate8) hΛ (hl a List.mem_cons_self) hz
    refine ⟨z', hz'.mono ?_ ?_, ?_⟩
    · push_cast; linarith
    · have key : 10 ^ 4 * (R₀ + l.length * (R₀ + 1 / S) + 1) * Real.log S ≤
          10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S := by
        apply mul_le_mul_of_nonneg_right _ hLogBound28; linarith
      push_cast; linarith
    · calc dist z' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist z' (u a ⊞₂ z) + dist (u a ⊞₂ z) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ 1 / S + (dist (u a) (u a) + dist z ((l.map u).foldr (· ⊞₂ ·) 0)) :=
          add_le_add hd' (dist_box_eq_of_compatible _ _ _ _)
        _ ≤ ((l.length + 1 : ℕ) : ℝ) * (1 / S) := by push_cast; simp only [dist_self]; linarith

private theorem dist_foldr_box_le_length_mul_of_mem {σ : Type} (u v : σ → w.A.M.F) {e : ℝ} :
    ∀ l : List σ, (∀ i ∈ l, dist (u i) (v i) ≤ e) →
      dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ l.length * e := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro hl
    simp only [List.length_cons, List.map_cons, List.foldr_cons]
    have h1 := hl a List.mem_cons_self
    have h2 := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    calc _ ≤ dist (u a) (v a) + dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) :=
          dist_box_eq_of_compatible _ _ _ _
      _ ≤ ((l.length + 1 : ℕ) : ℝ) * e := by push_cast; linarith

private theorem finset_box_sum_eq_foldr {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    coneSum s u = (s.toList.map u).foldr (· ⊞₂ ·) 0 := rfl

theorem transfer_witt_inputs_of_weights {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ))
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (Q α) (g α))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    TransferCertificate.HasUniformPathApproximation (ZetaTheory.GradedFlag.weightedStackFamily ρ₀ J) (sc.T ^ (1 / 100 : ℝ) * sc.G) (sc.T ^ (1 / 100 : ℝ) * sc.G ^ 2) (2 / sc.T ^ 2) := by
  intro X hX
  obtain ⟨hTenPowLeT, -, hELeInvTPow⟩ := hScaled8
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  set G : ℝ := sc.G with hGEq2
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hNEq3
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_T
  have hkNonneg : 0 ≤ k := Real.rpow_nonneg hTPos.le _
  have hTEqKPowThousand : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hTRootEqKPowTen : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hTenPowFiveLeK : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) hTenPowLeT (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear hTenPowLeT
  have hOneLeK : 1 ≤ k := le_trans (by norm_num) hTenPowFiveLeK
  have hkLeT : k ≤ sc.T := by rw [hTEqKPowThousand]; exact le_self_pow₀ hOneLeK (by norm_num)
  have hTLeG : sc.T ≤ G := sc.threshold_le_half
  have hkLeG : k ≤ G := hkLeT.trans hTLeG
  have hOneLeG : 1 ≤ G := hOneLeK.trans hkLeG
  have hGPos : 0 < G := by linarith
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hCoordNondegenerate : ∀ α, Uniform2 fun o => X o α := fun α => ZeroEstimates.nondegenerate_component3 (X := fun α o => X o α) hX α
  choose y hy hyStep using fun α => (J α).approx _ (hCoordNondegenerate α)
  set c : Φ × Fin (r + 1) → ℝ≥0 := fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) with hc
  have hCLeK : ∀ α, (c α : ℝ) ≤ k := fun α => by
    have : (((r - (α.2 : ℕ) : ℕ) : ℝ)) ≤ r := by exact_mod_cast Nat.sub_le _ _
    simp only [hc, NNReal.coe_add, NNReal.coe_natCast]
    linarith
  have hu : ∀ α, IsRat w.d (c α • y α) (k * G) (k * G) := fun α =>
    (IsRat.smul4 (hy α) (c α)).mono (mul_le_mul_of_nonneg_right (hCLeK α) hGPos.le)
      (mul_le_mul_of_nonneg_right (hCLeK α) hGPos.le)
  have huv : ∀ α, dist (c α • y α) (c α • (J α).Y (fun o => X o α)) ≤ k * sc.e := fun α => by
    rw [AuxiliaryTheory.MetricCone.dist_smul_smul2]
    exact mul_le_mul (hCLeK α) (hyStep α) dist_nonneg hkNonneg
  set S : ℝ := k ^ 10 * G ^ 2 with hS
  have hTenPowFiftyLeKPowTen : (10 : ℝ) ^ 50 ≤ k ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num) hTenPowFiveLeK 10
    rw [← pow_mul] at this; exact this
  have hGLeGSq : G ≤ G ^ 2 := le_self_pow₀ hOneLeG two_ne_zero
  have hS1 : k ^ 10 ≤ S := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ hOneLeG : (1 : ℝ) ≤ G ^ 2) (pow_nonneg hkNonneg 10)
    rw [hS]; linarith
  have hHundredLeS : 100 ≤ S := le_trans (by norm_num) (hTenPowFiftyLeKPowTen.trans hS1)
  have hS0 : 0 < S := by linarith
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have hDeltaLower3 : 0 ≤ 1 / S := by positivity
  have he0 := sc.tPowInvPos
  have hEMulTLeOne : sc.e * sc.T ≤ 1 := (le_div_iff₀ hTPos).1 sc.power_bound
  have hkSqLeKPowTen : k ^ 2 ≤ k ^ 10 := pow_le_pow_right₀ hOneLeK (by norm_num)
  have hTenPowFortyLeKPowEight : (10 : ℝ) ^ 40 ≤ k ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) hTenPowFiveLeK 8
    rw [← pow_mul] at this; exact this
  have hTwoKSqLeKPowTen : 2 * k ^ 2 ≤ k ^ 10 := by
    have e1 : k ^ 10 = k ^ 8 * k ^ 2 := by ring
    have := mul_le_mul_of_nonneg_right hTenPowFortyLeKPowEight (pow_nonneg hkNonneg 2)
    rw [e1]; linarith [pow_nonneg hkNonneg 2]
  have hScaledKCubeLeKPowTen : 5 * 10 ^ 5 * k ^ 3 ≤ k ^ 10 := by
    have hTenPowThirtyFiveLeKPowSeven : (10 : ℝ) ^ 35 ≤ k ^ 7 := by
      have := pow_le_pow_left₀ (by norm_num) hTenPowFiveLeK 7
      rw [← pow_mul] at this; exact this
    have e1 : k ^ 10 = k ^ 7 * k ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right hTenPowThirtyFiveLeKPowSeven (pow_nonneg hkNonneg 3)
    rw [e1]; linarith [pow_nonneg hkNonneg 3]
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have hkPowFiveLeT : k ^ 5 ≤ sc.T := by rw [hTEqKPowThousand]; exact pow_le_pow_right₀ hOneLeK (by norm_num)
    have hkPowFiveMulELeOne : k ^ 5 * sc.e ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hkPowFiveLeT he0.le
      rw [mul_comm sc.T] at this; linarith
    have hGMulKPowFiveLeGDivE : G * k ^ 5 ≤ G / sc.e := by
      rw [le_div_iff₀ he0]
      calc G * k ^ 5 * sc.e = G * (k ^ 5 * sc.e) := by ring
        _ ≤ G * 1 := mul_le_mul_of_nonneg_left hkPowFiveMulELeOne hGPos.le
        _ = G := mul_one G
    calc S ^ 10 = (G * k ^ 5) ^ 20 := by rw [hS]; ring
      _ ≤ (G / sc.e) ^ 20 := pow_le_pow_left₀ (by positivity) hGMulKPowFiveLeGDivE 20
      _ ≤ sc.ω.Λ := sc.lambdaLe
  have hkGNonneg : 0 ≤ k * G := by positivity
  have hRS : k * G ≤ S := by
    rw [hS]; exact mul_le_mul (le_self_pow₀ hOneLeK (by norm_num)) hGLeGSq hGPos.le (pow_nonneg hkNonneg 10)
  have hinner : (N : ℝ) * (k * G + 1 / S) ≤ 2 * k ^ 2 * G := by
    have h1 : k * G + 1 / S ≤ 2 * (k * G) := by
      have := one_le_mul_of_one_le_of_one_le hOneLeK hOneLeG
      linarith
    calc (N : ℝ) * (k * G + 1 / S) ≤ k * (2 * (k * G)) := mul_le_mul hnm h1 (by positivity) hkNonneg
      _ = 2 * k ^ 2 * G := by ring
  have hNMulRadiusLeKPowTenG : (N : ℝ) * (k * G + 1 / S) ≤ k ^ 10 * G :=
    hinner.trans (mul_le_mul_of_nonneg_right hTwoKSqLeKPowTen hGPos.le)
  have hScaledSumLeS : (N : ℝ) * (k * G + 1 / S) ≤ S :=
    hNMulRadiusLeKPowTenG.trans (by rw [hS]; exact mul_le_mul_of_nonneg_left hGLeGSq (pow_nonneg hkNonneg 10))
  have hLogSLeTwelveG : Real.log S ≤ 12 * G := by
    have hSLeGPowTwelve : S ≤ G ^ 12 := by
      have := pow_le_pow_left₀ hkNonneg hkLeG 10
      calc S = k ^ 10 * G ^ 2 := hS
        _ ≤ G ^ 10 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = G ^ 12 := by ring
    calc Real.log S ≤ Real.log (G ^ 12) := Real.log_le_log hS0 hSLeGPowTwelve
      _ = 12 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * G := by linarith [Real.log_le_sub_one_of_pos hGPos]
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hRadiusSumLeFourKSqG : (N : ℝ) * (k * G + 1 / S) + k * G + 1 ≤ 4 * k ^ 2 * G := by
    have h1 : k * G ≤ k ^ 2 * G := mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeK two_ne_zero) hGPos.le
    have h2 : 1 ≤ k ^ 2 * G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeK) hOneLeG
    linarith
  have hLogTermSumLe : k * G + 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S ≤
      5 * 10 ^ 5 * k ^ 2 * G ^ 2 := by
    have h1 : 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S ≤
        10 ^ 4 * (4 * k ^ 2 * G) * (12 * G) :=
      mul_le_mul (by linarith) hLogSLeTwelveG hLogSNonneg (by positivity)
    have h2 : k * G ≤ k ^ 2 * G ^ 2 :=
      mul_le_mul (le_self_pow₀ hOneLeK two_ne_zero) hGLeGSq hGPos.le (pow_nonneg hkNonneg 2)
    have e1 : (10 : ℝ) ^ 4 * (4 * k ^ 2 * G) * (12 * G) = 480000 * (k ^ 2 * G ^ 2) := by ring
    have e2 : (5 : ℝ) * 10 ^ 5 * k ^ 2 * G ^ 2 = 500000 * (k ^ 2 * G ^ 2) := by ring
    rw [e2]; linarith
  have hLogEstimate8 : (N : ℝ) * (k * G + 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S) ≤
      k ^ 10 * G ^ 2 := by
    calc _ ≤ k * (5 * 10 ^ 5 * k ^ 2 * G ^ 2) := mul_le_mul hnm hLogTermSumLe (by positivity) hkNonneg
      _ = 5 * 10 ^ 5 * k ^ 3 * G ^ 2 := by ring
      _ ≤ k ^ 10 * G ^ 2 := mul_le_mul_of_nonneg_right hScaledKCubeLeKPowTen (by positivity)
  have hlen : (Finset.univ : Finset (Φ × Fin (r + 1))).toList.length = N := by
    rw [Finset.length_toList, Finset.card_univ]
  obtain ⟨z, hz, hzBound⟩ := exists_bounded_approx_foldr_box sc.ω hHundredLeS hΛ hkGNonneg hkGNonneg hRS hRS hScaledSumLeS hLogEstimate8 (fun α => c α • y α)
    (Finset.univ : Finset (Φ × Fin (r + 1))).toList hlen.le (fun i _ => hu i)
  have hScaledFamilies := dist_foldr_box_le_length_mul_of_mem (fun α => c α • y α) (fun α => c α • (J α).Y (fun o => X o α))
    (Finset.univ : Finset (Φ × Fin (r + 1))).toList (fun i _ => huv i)
  rw [hlen] at hz hzBound hScaledFamilies
  have hY : (ZetaTheory.GradedFlag.weightedStackFamily ρ₀ J).Y X =
      ((Finset.univ : Finset (Φ × Fin (r + 1))).toList.map
        (fun α => c α • (J α).Y (fun o => X o α))).foldr (· ⊞₂ ·) 0 := rfl
  refine ⟨z, hz.mono ?_ ?_, ?_⟩
  · rw [hTRootEqKPowTen]; exact hNMulRadiusLeKPowTenG
  · rw [hTRootEqKPowTen]; exact hLogEstimate8
  · rw [hY]
    refine (dist_triangle _ _ _).trans ((add_le_add hzBound hScaledFamilies).trans ?_)
    have hEMulTPowTwentyLeOne : sc.e * sc.T ^ 20 ≤ 1 := by
      have h := hELeInvTPow
      rw [Real.rpow_neg hTPos.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      have hTPowTwentyPos : 0 < sc.T ^ 20 := by positivity
      calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h hTPowTwentyPos.le
        _ = 1 := inv_mul_cancel₀ hTPowTwentyPos.ne'
    have hOneLeT : 1 ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
    have hA : (N : ℝ) * (1 / S) * sc.T ^ 2 ≤ 1 := by
      have hTSqLeGSq : sc.T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hTPos.le hTLeG 2
      have hNTSqLeKGSq : (N : ℝ) * sc.T ^ 2 ≤ k * G ^ 2 := mul_le_mul hnm hTSqLeGSq (by positivity) hkNonneg
      have hKGSqLeS : k * G ^ 2 ≤ S := by
        rw [hS]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeK (by norm_num)) (by positivity)
      calc (N : ℝ) * (1 / S) * sc.T ^ 2 = (N * sc.T ^ 2) / S := by ring
        _ ≤ S / S := div_le_div_of_nonneg_right (hNTSqLeKGSq.trans hKGSqLeS) hS0.le
        _ = 1 := div_self hS0.ne'
    have hB : (N : ℝ) * (k * sc.e) * sc.T ^ 2 ≤ 1 := by
      have hkSqLeT : k ^ 2 ≤ sc.T := by rw [hTEqKPowThousand]; exact pow_le_pow_right₀ hOneLeK (by norm_num)
      have h1 : (N : ℝ) * (k * sc.e) * sc.T ^ 2 ≤ k ^ 2 * sc.e * sc.T ^ 2 := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnm (by positivity : (0 : ℝ) ≤ k * sc.e))
          (by positivity : (0 : ℝ) ≤ sc.T ^ 2)
        calc _ ≤ k * (k * sc.e) * sc.T ^ 2 := this
          _ = _ := by ring
      have h2 : k ^ 2 * sc.e * sc.T ^ 2 ≤ sc.e * sc.T ^ 3 := by
        have := mul_le_mul_of_nonneg_right hkSqLeT (by positivity : (0 : ℝ) ≤ sc.e * sc.T ^ 2)
        calc k ^ 2 * sc.e * sc.T ^ 2 = k ^ 2 * (sc.e * sc.T ^ 2) := by ring
          _ ≤ sc.T * (sc.e * sc.T ^ 2) := this
          _ = _ := by ring
      have h3 : sc.e * sc.T ^ 3 ≤ sc.e * sc.T ^ 20 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by norm_num)) he0.le
      linarith
    rw [le_div_iff₀ (by positivity), add_mul]
    linarith

end ZetaTheory.WittInputTransfer
