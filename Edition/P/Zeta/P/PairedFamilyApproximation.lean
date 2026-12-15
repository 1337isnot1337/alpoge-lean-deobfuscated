/- Reading edition
Folds close rational approximants along a list into one approximant of the box sum, shows
the shear map is balanced, and transfers approximation bounds from a family to its paired
family.
-/

module

public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.P.PathApproximationStability
import P.ZeroEstimates.R.RationalApproximationOfLatticeVectors
import P.ZeroEstimates.R.RationalBoxSumApproximation
import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.PrimeCoordinates.F.ForwardGridAndOrbitApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.PairedFamilyApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag

variable {w : ZeroEstimates.Setup2}

private theorem foldr_box_rat_approx_of_close {S ε upperThreshold baseSubmodule δ K : ℝ} (ω : PrimeWeights2) (hS : 100 ≤ S) (hε : 1 / S ≤ ε)
    (hε₁ : ε ≤ 1) (hΛ : S ^ 10 ≤ ω.Λ) (hThresholdNonneg : 0 ≤ upperThreshold) (hIndexNonneg : 0 ≤ baseSubmodule) (hK0 : 0 ≤ K) (hRs : upperThreshold ≤ S)
    (hBs : baseSubmodule ≤ S) (l : List w.A.M.F) (hl : ∀ x ∈ l, ∃ s, IsRat w.d s upperThreshold baseSubmodule ∧ dist s x ≤ δ)
    (hLenThreshold : (l.length : ℝ) * (upperThreshold + ε) ≤ S) (hLenIndex : (l.length : ℝ) * (baseSubmodule + K) ≤ S)
    (hK : 10 ^ 4 * ((l.length : ℝ) * (upperThreshold + ε) + 1) * Real.log S ≤ K) :
    ∃ u, IsRat w.d u (l.length * (upperThreshold + ε)) (l.length * (baseSubmodule + K)) ∧
      dist u (l.foldr (· ⊞₂ ·) 0) ≤ l.length * (δ + ε) := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  induction l with
  | nil => exact ⟨0, by simpa using IsRat.topPath w.additionLawsExistIff, by simp⟩
  | cons x t ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hLenThreshold hLenIndex hK ⊢
    have hLengthNonneg : (0 : ℝ) ≤ t.length := Nat.cast_nonneg _
    obtain ⟨s, hs, hDistLe28⟩ := hl x (by simp)
    have hLogTermLeK : 10 ^ 4 * ((t.length : ℝ) * (upperThreshold + ε) + 1) * Real.log S ≤ K :=
      le_trans (by gcongr; nlinarith) hK
    obtain ⟨u', hu', hud⟩ := ih (fun y hy => hl y (by simp [hy])) (by nlinarith) (by nlinarith) hLogTermLeK
    obtain ⟨u, hu, hd, -⟩ := exists_rat_box_sum_approx w.additionLawsExistIff ω hS hε hε₁ hRs (by nlinarith) hBs (by nlinarith) hΛ
      hs hu'
    refine ⟨u, hu.mono (by nlinarith) ?_, ?_⟩
    · have : 10 ^ 4 * (upperThreshold + (t.length : ℝ) * (upperThreshold + ε) + 1) * Real.log S ≤ K :=
        le_trans (by gcongr; nlinarith) hK
      nlinarith
    · simp only [List.foldr_cons]
      have h1 := MetricCone.dist_box_eq_of_compatible s u' x (t.foldr (· ⊞₂ ·) 0)
      have h2 := dist_triangle u (s ⊞₂ u') (x ⊞₂ t.foldr (· ⊞₂ ·) 0)
      nlinarith

private theorem is_balanced_map_add_transformed_lift {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}
    {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (v : IntegralProjectivePoint) :
    isBalancedMap fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => addLift a.2 (transformRows v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // addLift a.2 (transformRows v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((transformRows v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [addLift]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [addLift] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem paired_family_approx_bounds {S S₁ δ : ℝ} (hr : ApproxRegime S S₁ δ) (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ S₁)
    {σ : ℝ} (hσ : 1 ≤ σ) (hSigmaLeSOne : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {Y : StructuralData w (∀ α, ZMod (q α))} {R D o : ℝ}
    (hR : R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 1 ≤ S₁)
    (hD : D + (r + 1) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : HasUniformPathApproximation Y R D o) :
    HasUniformPathApproximation (pairedFamily (q' := q') v ρ₀ Y) (R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 1)
      (D + (r + 1) * S₁ ^ 6 * Real.log S) (o + (2 * (r + ρ₀) + r + 1) * δ) := by
  intro X hX
  show w.PathApproximation (pushedEval v ρ₀ Y X) _ _ _
  obtain ⟨ω, hΛ⟩ := hr.output
  have hS := hr.hHundredLe7
  have hS₁ := hr.hBase3
  have hRegBound := hr.hScaleLe10
  have hPowMulBound2 := hr.hPowMulLe2
  have hDeltaPos : 0 < δ := lt_of_lt_of_le (by positivity) hr.lo_le2
  have hδ1 := hr.hInvLeOne
  have hRhoZeroNonneg : (0 : ℝ) ≤ ρ₀ := NNReal.coe_nonneg ρ₀
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hSOneNonneg : (0 : ℝ) ≤ S₁ := by linarith
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hSOneSqLeS : S₁ ^ 2 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hPowMulBound2
  have hSOneLeSq : S₁ ≤ S₁ ^ 2 := by nlinarith
  have hSLeSq : S ≤ S ^ 2 := by nlinarith
  have hMillionLeSCube : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢; linarith
  have hMillionLeSOnePowFour : (10 : ℝ) ^ 6 ≤ S₁ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hS₁ 4
    norm_num at this ⊢; linarith
  have hMillionSOneSqLePowSix : 10 ^ 6 * S₁ ^ 2 ≤ S₁ ^ 6 := by
    have := mul_le_mul_of_nonneg_right hMillionLeSOnePowFour (pow_nonneg hSOneNonneg 2)
    calc 10 ^ 6 * S₁ ^ 2 ≤ S₁ ^ 4 * S₁ ^ 2 := this
      _ = S₁ ^ 6 := by ring
  have hOneLeLogS : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLogSNonneg : 0 ≤ Real.log S := by linarith
  have hLogSLeS : Real.log S ≤ S := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hSigmaDivDeltaLeSq : σ / δ ≤ S₁ ^ 2 := by
    rw [div_le_iff₀ hDeltaPos]
    have : 1 ≤ S₁ * δ := by
      have hDeltaLower := hr.lo_le2
      rw [div_le_iff₀ (by linarith)] at hDeltaLower
      linarith
    have h2 := mul_le_mul_of_nonneg_left this hSOneNonneg
    calc σ ≤ S₁ * 1 := by linarith
      _ ≤ S₁ * (S₁ * δ) := h2
      _ = S₁ ^ 2 * δ := by ring
  have hLogRatioNonneg : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hDeltaPos]; linarith)
  set upperThreshold := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  set baseSubmodule := 2000 * (σ + 1) with hBs
  have hThresholdNonneg : 0 ≤ upperThreshold := by rw [hRs]; positivity
  have hIndexNonneg : 0 ≤ baseSubmodule := by rw [hBs]; linarith
  have hBsLe : baseSubmodule ≤ 4000 * S₁ := by rw [hBs]; linarith
  set T := S ^ 5 with hT
  set ε := 1 / T with hε
  have hMillionSSqLeT : 10 ^ 6 * S ^ 2 ≤ T := by
    have := mul_le_mul_of_nonneg_right hMillionLeSCube (pow_nonneg hS0 2)
    calc 10 ^ 6 * S ^ 2 ≤ S ^ 3 * S ^ 2 := this
      _ = T := by rw [hT]; ring
  have hHundredLeT : 100 ≤ T := by linarith
  have hTPowTenLeLambda : T ^ 10 ≤ ω.Λ := by
    rw [hT, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεδ : 2 * ε ≤ δ := by
    have h1 : 2 * ε ≤ 1 / S := by
      rw [hε, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    exact h1.trans ((one_div_le_one_div_of_le (by linarith) hRegBound).trans hr.lo_le2)
  have hEpsLeOne : ε ≤ 1 := by linarith
  have hLogTEqFiveLogS : Real.log T = 5 * Real.log S := by rw [hT, Real.log_pow]; norm_num
  set K := 10 ^ 4 * (S₁ + 1) * Real.log T with hK
  have hSOneLogLeSqLog : S₁ * Real.log S ≤ S₁ ^ 2 * Real.log S := mul_le_mul_of_nonneg_right hSOneLeSq hLogSNonneg
  have hK0 : 0 ≤ K := by rw [hK, hLogTEqFiveLogS]; positivity
  have hKLeLog : K ≤ 10 ^ 5 * (S₁ * Real.log S) := by
    have h1 : Real.log S ≤ S₁ * Real.log S := le_mul_of_one_le_left hLogSNonneg (by linarith)
    rw [hK, hLogTEqFiveLogS]; linarith
  have hKLeScaledSSq : K ≤ 10 ^ 5 * S ^ 2 := by
    have h1 : S₁ * Real.log S ≤ S * S := mul_le_mul (by linarith) hLogSLeS hLogSNonneg hS0
    have h2 : S * S = S ^ 2 := by ring
    linarith
  have hu : Uniform2 fun o => addLift (X o).2 (transformRows v (lift (X o).1)) := hX.comp (is_balanced_map_add_transformed_lift v)
  obtain ⟨y₀, hy₀, hd₀⟩ := h _ hu
  have hRNonneg : 0 ≤ R := ForwardStep.IsRat.radius_nonneg3 hy₀
  have hrR : (0 : ℝ) ≤ r * upperThreshold := mul_nonneg hr0 hThresholdNonneg
  have hRhoZeroThresholdNonneg : (0 : ℝ) ≤ ρ₀ * upperThreshold := mul_nonneg hRhoZeroNonneg hThresholdNonneg
  have hTotalLeSOne : R + (r * upperThreshold + ρ₀ * upperThreshold + upperThreshold) + r + 1 ≤ S₁ := by
    have : 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) = r * upperThreshold + ρ₀ * upperThreshold + upperThreshold := by rw [hRs]; ring
    linarith
  have hrε : r * ε ≤ r := mul_le_of_le_one_right hr0 hEpsLeOne
  have hRMulAdd : (r : ℝ) * (upperThreshold + ε) = r * upperThreshold + r * ε := by ring
  have hRLeSOne : (r : ℝ) ≤ S₁ := by linarith
  have hRhoLeSOne : (ρ₀ : ℝ) ≤ S₁ := by linarith
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have hHSndLeSigmaSq : H (fun o => (X o).2) ≤ σ ^ 2 := by
    refine (ZeroEstimates.entropy_le_log_card hL2).trans (le_trans (le_of_eq ?_) hH)
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rfl
  have hHCoordLeSigmaSq : ∀ i, H (fun o => prefixRestrict i (X o).2) ≤ σ ^ 2 := fun i =>
    (entropy_le_of_measurable hL2 (fun a b hab => by simp only [hab])).trans hHSndLeSigmaSq
  obtain ⟨s₀, hs₀, hSZeroSpec2, -⟩ := exists_rat_near_partition w.additionLawsExistIff hL2 hσ hDeltaPos hδ1 hHSndLeSigmaSq
  have hRMulSumBound : (r : ℝ) * (baseSubmodule + K) ≤ 2 * 10 ^ 5 * S ^ 2 := by
    have h1 : baseSubmodule + K ≤ 2 * 10 ^ 5 * (S₁ * S) := by
      have h2 : S₁ * Real.log S ≤ S₁ * S := mul_le_mul_of_nonneg_left hLogSLeS hSOneNonneg
      have h3 : S₁ ≤ S₁ * S := le_mul_of_one_le_right hSOneNonneg (by linarith)
      linarith
    calc (r : ℝ) * (baseSubmodule + K) ≤ S₁ * (2 * 10 ^ 5 * (S₁ * S)) :=
          mul_le_mul hRLeSOne h1 (by positivity) hSOneNonneg
      _ = 2 * 10 ^ 5 * (S₁ ^ 2 * S) := by ring
      _ ≤ 2 * 10 ^ 5 * (S * S) := by gcongr
      _ = 2 * 10 ^ 5 * S ^ 2 := by ring
  have hLenIndex : (r : ℝ) * (baseSubmodule + K) ≤ T := by linarith
  have hlen : ((((Finset.range r).toList.map
      (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (X o).2)).length : ℕ) : ℝ) = r := by
    rw [List.length_map, Finset.length_toList, Finset.card_range]
  have hDeltaKEstimate := foldr_box_rat_approx_of_close (w := w) (δ := δ) (K := K) ω hHundredLeT (le_of_eq hε.symm) hEpsLeOne hTPowTenLeLambda
    hThresholdNonneg hIndexNonneg hK0 (by linarith) (by linarith)
    ((Finset.range r).toList.map (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (X o).2))
    (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      obtain ⟨s, hs, hDistLe28, -⟩ := exists_rat_near_partition w.additionLawsExistIff (hX.1.comp fun a => prefixRestrict i a.2) hσ hDeltaPos hδ1 (hHCoordLeSigmaSq i)
      exact ⟨s, hs, hDistLe28⟩)
    (by rw [hlen]; linarith) (by rw [hlen]; exact hLenIndex)
    (by rw [hlen, hK]; gcongr; all_goals linarith)
  rw [hlen] at hDeltaKEstimate
  obtain ⟨u₁, hu₁, hUOneSpec⟩ := hDeltaKEstimate
  have hSmulRat := IsRat.smul w.additionLawsExistIff hs₀ ρ₀
  have hRhoZeroMulBound : (ρ₀ : ℝ) * baseSubmodule ≤ 4000 * S := by
    have h1 := mul_le_mul hRhoLeSOne hBsLe hIndexNonneg hSOneNonneg
    have h2 : S₁ * (4000 * S₁) = 4000 * S₁ ^ 2 := by ring
    linarith
  obtain ⟨uTwo, hu₂, hUTwoSpec, -⟩ := exists_rat_box_sum_approx w.additionLawsExistIff ω hHundredLeT (le_of_eq hε.symm) hEpsLeOne (by linarith)
    (by linarith) hLenIndex (by linarith) hTPowTenLeLambda hu₁ hSmulRat
  have hb1 : 10 ^ 4 * (r * (upperThreshold + ε) + ρ₀ * upperThreshold + 1) * Real.log T ≤ K := by
    rw [hK]; gcongr; all_goals linarith
  have hb2 : 10 ^ 4 * (R + (r * (upperThreshold + ε) + ρ₀ * upperThreshold + ε) + 1) * Real.log T ≤ K := by
    rw [hK]; gcongr; all_goals linarith
  have hTotalLeT : r * (baseSubmodule + K) + ρ₀ * baseSubmodule + K ≤ T := by linarith
  have hDLeT : D ≤ T := by
    have : 0 ≤ (r + 1) * S₁ ^ 6 * Real.log S := by positivity
    linarith
  obtain ⟨u₃, hu₃, hUThreeSpec, -⟩ := exists_rat_box_sum_approx w.additionLawsExistIff ω hHundredLeT (le_of_eq hε.symm) hEpsLeOne (by linarith)
    (by linarith) hDLeT (by linarith) hTPowTenLeLambda hy₀ hu₂
  refine ⟨u₃, hu₃.mono ?_ ?_, ?_⟩
  · have : 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) = r * upperThreshold + ρ₀ * upperThreshold + upperThreshold := by rw [hRs]; ring
    rw [this]
    linarith
  · have hA1 : baseSubmodule + K ≤ S₁ ^ 6 * Real.log S := by
      have h1 : S₁ ≤ S₁ * Real.log S := le_mul_of_one_le_right hSOneNonneg hOneLeLogS
      have h2 := mul_le_mul_of_nonneg_right hMillionSOneSqLePowSix hLogSNonneg
      linarith
    have hA2 : ρ₀ * baseSubmodule + 2 * K ≤ S₁ ^ 6 * Real.log S := by
      have h1 := mul_le_mul hRhoLeSOne hBsLe hIndexNonneg hSOneNonneg
      have h3 : S₁ ^ 2 ≤ S₁ ^ 2 * Real.log S := le_mul_of_one_le_right (by positivity) hOneLeLogS
      have h2 := mul_le_mul_of_nonneg_right hMillionSOneSqLePowSix hLogSNonneg
      have h4 : S₁ * (4000 * S₁) = 4000 * S₁ ^ 2 := by ring
      have h5 : 0 ≤ S₁ ^ 2 * Real.log S := by positivity
      linarith
    have hScaledABound := mul_le_mul_of_nonneg_left hA1 hr0
    linarith
  · have h1 := MetricCone.dist_box_eq_of_compatible y₀ uTwo (Y.Y fun o => addLift (X o).2 (transformRows v (lift (X o).1)))
      (coneSum (Finset.range r) (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (X o).2) ⊞₂
        ρ₀ • partitionValue w.A.toEquivariantModel fun o => (X o).2)
    have h2 := MetricCone.dist_box_eq_of_compatible u₁ (ρ₀ • s₀)
      (coneSum (Finset.range r) (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (X o).2))
      (ρ₀ • partitionValue w.A.toEquivariantModel fun o => (X o).2)
    rw [MetricCone.dist_smul_smul] at h2
    have h3 := mul_le_mul_of_nonneg_left hSZeroSpec2 hRhoZeroNonneg
    have h4 := dist_triangle u₃ (y₀ ⊞₂ uTwo) ((Y.Y fun o => addLift (X o).2 (transformRows v (lift (X o).1))) ⊞₂
      (coneSum (Finset.range r) (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (X o).2) ⊞₂
        ρ₀ • partitionValue w.A.toEquivariantModel fun o => (X o).2))
    have h5 := dist_triangle uTwo (u₁ ⊞₂ ρ₀ • s₀)
      (coneSum (Finset.range r) (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (X o).2) ⊞₂
        ρ₀ • partitionValue w.A.toEquivariantModel fun o => (X o).2)
    have hbF : coneSum (Finset.range r) (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (X o).2) =
        ((Finset.range r).toList.map (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (X o).2)).foldr
          (· ⊞₂ ·) 0 := rfl
    rw [← hbF] at hUOneSpec
    have hScaledEpsDelta := mul_le_mul_of_nonneg_left hεδ hr0
    have h7 : 0 ≤ (r : ℝ) * δ := mul_nonneg hr0 hDeltaPos.le
    have hRhoZeroDeltaNonneg : 0 ≤ (ρ₀ : ℝ) * δ := mul_nonneg hRhoZeroNonneg hDeltaPos.le
    show dist u₃ ((Y.Y fun o => addLift (X o).2 (transformRows v (lift (X o).1))) ⊞₂
      (coneSum (Finset.range r) (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (X o).2) ⊞₂
        ρ₀ • partitionValue w.A.toEquivariantModel fun o => (X o).2)) ≤ _
    linarith

end ZetaTheory.GradedFlag.PairedFamilyApproximation
