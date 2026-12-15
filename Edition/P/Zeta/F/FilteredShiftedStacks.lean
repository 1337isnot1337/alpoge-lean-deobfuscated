/- Reading edition
Bounds distances of box sums termwise in CAT(0) cone spaces, shows Witt input bounds stack
with additive logarithmic losses, and assembles a filtered shifted Witt property for
coordinate setoid families.
-/

module

public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.W.WittInputsUnderCoordinateSetoid
public import P.Zeta.S.ShearCarryApproximationEstimates
public import P.ZeroEstimates.R.RationalApproximationOfBoxSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ModulusBounds3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate
open AuxiliaryTheory.PrimeCoordinates.Locality

private theorem dist_boxSum_le_sum {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

private theorem witt_inputs_stack {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (hInvSLeDelta : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : PrimeWeights2)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, StructuralData w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (hDLeS2 : D ≤ S) (h : ∀ α, HasUniformPathApproximation (F α) R D o) :
    HasUniformPathApproximation (StructuralData.stack F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have hColNondeg : ∀ α, Uniform2 fun o => X o α := fun α =>
    ((nondegenerate_family_iff (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (hColNondeg α)
  choose u hu hdu using h'
  obtain ⟨v, hVSpec, hVDist, -⟩ := exists_rational_finset_sum w.additionLawsExistIff ω hS hInvSLeDelta hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => hDLeS2) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hVSpec hVDist
  refine ⟨v, hVSpec, ?_⟩
  have hsum : dist (coneSum Finset.univ u) (coneSum Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (dist_boxSum_le_sum _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have hTriangle := dist_triangle v (coneSum Finset.univ u) (coneSum Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (coneSum Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

theorem exists_filtered_shifted : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ}
    {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 → Real.log Q ≤ US →
    Real.log Q' ≤ US → ∀ J : ∀ α, w.VanishingWeights sc Q (st α), ∀ i : Fin 3,
    HasUniformBoundedApproximation (coordinateSetoid (β := β) (some (threePoints i)) Q' (stackScaledComap (β := β) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)))
      (sc.G ^ 2) (PrimePowerApproximation.lowDigitSum sc 6) := by
  obtain ⟨C, hCPos, hC⟩ := exists_const_witt_inputs
  refine ⟨3000 + ⌈C⌉₊, ?_⟩
  intro w sc Φ _ _ h η β r k₀ Θ z lo U radius3 US zc Q Q' _ _ st hSumMul hSize hQ hQ' J i
  have env := hSize.env
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hBetaPos := hSumMul.betaPos
  have hBetaUpper := hSumMul.beta_le_one_twentieth
  have hThetaTwenty : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hBetaPos]; linarith
    linarith [hSize.hInvBetaLeTheta]
  have hThetaLeT : Θ ≤ sc.T := by
    have h1 : Θ ≤ Θ ^ (3000 + ⌈C⌉₊) := le_self_pow₀ (by linarith) (by omega)
    linarith [env.powerBound2]
  have hPc : (10 : ℝ) ^ 18 * (C + 1) * sc.T ^ 5 ≤ sc.T ^ (3000 + ⌈C⌉₊) := by
    have hN1 : C + 1 ≤ (100 : ℝ) ^ ⌈C⌉₊ := by
      have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) ⌈C⌉₊
      norm_num at h2
      linarith
    have hHundredPowLeTPow : (100 : ℝ) ^ (9 + ⌈C⌉₊) ≤ sc.T ^ (2995 + ⌈C⌉₊) :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans (pow_le_pow_left₀ (by norm_num) hHundredLeT _)
    have hHundredPowEq : (100 : ℝ) ^ (9 + ⌈C⌉₊) = 10 ^ 18 * 100 ^ ⌈C⌉₊ := by rw [pow_add]; norm_num
    have hsplit : sc.T ^ (3000 + ⌈C⌉₊) = sc.T ^ 5 * sc.T ^ (2995 + ⌈C⌉₊) := by
      rw [← pow_add]; congr 1; omega
    have hTFifthLower : (0 : ℝ) ≤ sc.T ^ 5 := by positivity
    rw [hsplit]
    have : (10 : ℝ) ^ 18 * (C + 1) ≤ sc.T ^ (2995 + ⌈C⌉₊) := by linarith only [hHundredPowLeTPow, hHundredPowEq, hN1]
    have h' := mul_le_mul_of_nonneg_left this hTFifthLower
    linarith only [h']
  have hP1 : (1 : ℝ) ≤ sc.T ^ (3000 + ⌈C⌉₊) := one_le_pow₀ hOneLeT
  have hOneLeH : 1 ≤ h := le_trans hP1 env.threshold_le_half
  have hTPowLeG : sc.T ^ (3000 + ⌈C⌉₊) ≤ sc.G :=
    (pow_le_pow_left₀ hTPos.le (le_mul_of_one_le_left hTPos.le hOneLeH) _).trans env.scaleCondition
  have hOneLeG : (1 : ℝ) ≤ sc.G := by linarith
  have hGPos : (0 : ℝ) < sc.G := by linarith
  have hCNonneg2 : (0 : ℝ) ≤ C := hCPos.le
  have hTFifthLower : (1 : ℝ) ≤ sc.T ^ 5 := one_le_pow₀ hOneLeT
  have hTenPowLeG : (10 : ℝ) ^ 18 ≤ sc.G := by
    have : 1 ≤ (C + 1) * sc.T ^ 5 := one_le_mul_of_one_le_of_one_le (by linarith) hTFifthLower
    linarith only [this, hPc, hTPowLeG]
  have hTRootLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hCardProdLeT : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T := by
    have h1 : Fintype.card (Φ × Fin (r + 1)) ≤ Fintype.card (GridParameters Φ β r) := by
      simp only [GridParameters, Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : ((Fintype.card (Φ × Fin (r + 1)) : ℕ) : ℝ) ≤ (Fintype.card (GridParameters Φ β r) : ℝ) := by
      exact_mod_cast h1
    linarith [env.hMLePow]
  have hm0 : (0 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := Nat.cast_nonneg _
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hSumMul.one_le_r
  have hTwoRLeRho : 2 * (r : ℝ) ≤ segmentDegree β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (segmentDegree β r : ℝ) := by unfold segmentDegree; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ hBetaPos]; nlinarith
    linarith
  have hρ : (shiftedLevelCount β r : ℝ) = segmentDegree β r + 2 * r := by simp [shiftedLevelCount]
  have hOneLeRho : (1 : ℝ) ≤ shiftedLevelCount β r := by rw [hρ]; linarith
  have hRhoLeTwoT : (shiftedLevelCount β r : ℝ) ≤ 2 * sc.T := by rw [hρ]; linarith [hSize.hSizeLeTheta]
  have hWeightSuccLeTwoT : (segmentDegree β r : ℝ) + 1 ≤ 2 * sc.T := by linarith [hSize.hSizeLeTheta]
  have hOneLeWeightSucc : (1 : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (segmentDegree β r) : (0 : ℝ) ≤ _)]
  have hOneLeMaxUS : (1 : ℝ) ≤ max US 1 := le_max_right _ _
  have hQz : Real.log Q ≤ max US 1 := hQ.trans (le_max_left _ _)
  have hMaxUSLeT : max US 1 ≤ sc.T := max_le (hSize.hUSLe.trans hTRootLeT) hOneLeT
  have hGLeSq : sc.G ≤ sc.G ^ 2 := le_self_pow₀ hOneLeG (by norm_num)
  have hGLePowSixteen : sc.G ≤ sc.G ^ 16 := le_self_pow₀ hOneLeG (by norm_num)
  have hGPowLeLambda : sc.G ^ (3000 + ⌈C⌉₊) ≤ sc.ω.Λ := env.lambdaLower2
  have hGPowParams : ApproxRegime (sc.G ^ 16) (sc.G ^ 2) (sc.G ^ 2)⁻¹ :=
    { hHundredLe7 := by linarith
      hBase3 := by  linarith only [hTenPowLeG, hGLeSq]
      hScaleLe10 := pow_le_pow_right₀ hOneLeG (by norm_num)
      hPowMulLe2 := le_of_eq (by rw [← pow_mul])
      lo_le2 := by rw [one_div]
      hInvLeOne := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeG)
      output := ⟨sc.ω, by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ hOneLeG (by omega)).trans hGPowLeLambda⟩ }
  have hJApprox : ∀ α, HasUniformPathApproximation ((J α).toRationalApproximantFamily.toStructuralData) sc.G sc.G sc.e := fun α X hX => (J α).approx X hX
  have hpi := witt_inputs_stack (S := sc.G ^ 16) (δ := (sc.G ^ 2)⁻¹) (by linarith)
    (by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeG (by norm_num)))
    hGPowParams.hInvLeOne sc.ω (by rw [← pow_mul]; exact (pow_le_pow_right₀ hOneLeG (by omega)).trans hGPowLeLambda)
    (by linarith) hGLePowSixteen hGLePowSixteen hJApprox
  have hLogGSqLe : Real.log (sc.G ^ 2) ≤ 2 * sc.G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hGPos]
  have hLogGSqNonneg : 0 ≤ Real.log (sc.G ^ 2) := Real.log_nonneg (one_le_pow₀ hOneLeG)
  have hLogGPowSixteenLe : Real.log (sc.G ^ 16) ≤ 16 * sc.G := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hGPos]
  have hLogGNonneg3 : 0 ≤ Real.log (sc.G ^ 16) := Real.log_nonneg (one_le_pow₀ hOneLeG)
  have hsq : Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) ≤ 2 * sc.T := by
    have h1 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * max US 1 ≤ sc.T ^ 2 := by
      rw [pow_two]; exact mul_le_mul hCardProdLeT hMaxUSLeT (by linarith) hTPos.le
    have h2 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) * max US 1 + 1 ≤ (2 * sc.T) ^ 2 := by
      nlinarith only [h1, hOneLeT]
    calc Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) ≤ Real.sqrt ((2 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt h2
      _ = 2 * sc.T := Real.sqrt_sq (by linarith)
  have hSqrtCardMaxNonneg : 0 ≤ Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * max US 1 + 1) := Real.sqrt_nonneg _
  have hsr : Real.sqrt ((segmentDegree β r : ℝ) + 1) ≤ (segmentDegree β r : ℝ) + 1 := by
    have h1 : (segmentDegree β r : ℝ) + 1 ≤ ((segmentDegree β r : ℝ) + 1) ^ 2 := by nlinarith only [hOneLeWeightSucc]
    calc Real.sqrt ((segmentDegree β r : ℝ) + 1) ≤ Real.sqrt (((segmentDegree β r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (segmentDegree β r : ℝ) + 1 := Real.sqrt_sq (by linarith)
  have hSqrtWeightSuccNonneg : 0 ≤ Real.sqrt ((segmentDegree β r : ℝ) + 1) := Real.sqrt_nonneg _
  have hInvGSqNonneg : (0 : ℝ) ≤ (sc.G ^ 2)⁻¹ := by positivity
  have hδ1 : (sc.G ^ 2)⁻¹ ≤ 1 := hGPowParams.hInvLeOne
  set m : ℝ := (Fintype.card (Φ × Fin (r + 1)) : ℝ) with hm
  set δ : ℝ := (sc.G ^ 2)⁻¹ with hδ
  have hTwoLeTG : 2 ≤ sc.T * sc.G := by nlinarith only [hHundredLeT, hOneLeG]
  have hTGLeTSqGSq : sc.T * sc.G ≤ sc.T ^ 2 * sc.G ^ 2 := by nlinarith only [hTwoLeTG]
  have hCT5Nonneg : 0 ≤ C * sc.T ^ 5 := mul_nonneg hCNonneg2 (by positivity)
  have hSumLeSixTG : m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) ≤ 6 * sc.T * sc.G := by
    have h1 : m * sc.G ≤ sc.T * sc.G := mul_le_mul_of_nonneg_right hCardProdLeT hGPos.le
    have h2 : Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) ≤ (2 * sc.T) * (2 * sc.G) :=
      mul_le_mul hsq hLogGSqLe hLogGSqNonneg (by linarith)
    linarith only [h1, h2, hδ1, hTwoLeTG]
  have hSumNonneg : 0 ≤ m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2) := by positivity
  have hMulCTCubeLeG : 24 * C * sc.T ^ 3 ≤ sc.G := by
    have : sc.T ^ 3 ≤ sc.T ^ 5 := pow_le_pow_right₀ hOneLeT (by norm_num)
    linarith only [hPc, hTPowLeG, mul_le_mul_of_nonneg_left this hCNonneg2, hCT5Nonneg, hTFifthLower]
  have hCRhoProductBound : C * shiftedLevelCount β r * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) *
      (segmentDegree β r + 1) ≤ sc.G ^ 2 := by
    calc C * shiftedLevelCount β r * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (segmentDegree β r + 1)
        ≤ C * (2 * sc.T) * (6 * sc.T * sc.G) * (2 * sc.T) := by gcongr
      _ = (24 * C * sc.T ^ 3) * sc.G := by ring
      _ ≤ sc.G * sc.G := by gcongr
      _ = sc.G ^ 2 := by ring
  have hRhoWeightSqProductBound : (shiftedLevelCount β r : ℝ) * (segmentDegree β r + 1) ^ 2 *
      (m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16)) ≤ sc.G ^ 16 / 10 ^ 10 := by
    have hD : m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) ≤
        65 * 10 ^ 5 * sc.T ^ 2 * sc.G ^ 2 := by
      have h1 : m * sc.G ≤ sc.T * sc.G := mul_le_mul_of_nonneg_right hCardProdLeT hGPos.le
      have h2 : m * sc.G + 1 ≤ 2 * sc.T * sc.G := by linarith only [h1, hTwoLeTG]
      have h3 : 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) ≤
          2 * 10 ^ 5 * sc.T * (2 * sc.T * sc.G) * (16 * sc.G) := by gcongr
      have h4 : 0 ≤ sc.T ^ 2 * sc.G ^ 2 := by positivity
      linarith only [h1, h3, hTGLeTSqGSq, h4]
    have hD0 : 0 ≤ m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16) := by positivity
    have hGLePowFourteen : sc.G ≤ sc.G ^ 14 := le_self_pow₀ hOneLeG (by norm_num)
    calc (shiftedLevelCount β r : ℝ) * (segmentDegree β r + 1) ^ 2 * (m * sc.G + 2 * 10 ^ 5 * m * (m * sc.G + 1) * Real.log (sc.G ^ 16))
        ≤ (2 * sc.T) * (2 * sc.T) ^ 2 * (65 * 10 ^ 5 * sc.T ^ 2 * sc.G ^ 2) := by gcongr
      _ = (52 * 10 ^ 6 * sc.T ^ 5) * sc.G ^ 2 := by ring
      _ ≤ (sc.G ^ 14 / 10 ^ 10) * sc.G ^ 2 := by
          gcongr
          rw [le_div_iff₀ (by norm_num)]
          linarith only [hPc, hTPowLeG, hGLePowFourteen, hCT5Nonneg, hTFifthLower]
      _ = sc.G ^ 16 / 10 ^ 10 := by ring
  have hStackEstimate := hC (q := Q) (q' := Q') (y := StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (S₁ := sc.G ^ 2)
    (z := max US 1) hSumMul hGPowParams hpi hQz hOneLeMaxUS hCRhoProductBound hRhoWeightSqProductBound i
  have hErrorLeLowDigitSum : C * (Real.sqrt ((segmentDegree β r : ℝ) + 1) * (m * sc.e + δ) + δ) ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
    set P : ℝ := sc.T ^ (3000 + ⌈C⌉₊) with hP
    have hP0 : 0 < P := by linarith
    have he : sc.e ≤ P⁻¹ := env.power_bound
    have he0 : 0 ≤ sc.e := sc.tPowInvPos.le
    have hInvPNonneg : 0 ≤ P⁻¹ := by positivity
    have hPMulInvEqOne : P * P⁻¹ = 1 := mul_inv_cancel₀ hP0.ne'
    have hDeltaLeInvP : δ ≤ P⁻¹ := inv_anti₀ hP0 (hTPowLeG.trans hGLeSq)
    have h1 : m * sc.e ≤ sc.T * P⁻¹ := mul_le_mul hCardProdLeT he he0 hTPos.le
    have h2 : Real.sqrt ((segmentDegree β r : ℝ) + 1) * (m * sc.e + δ) ≤ (2 * sc.T) * (2 * sc.T * P⁻¹) := by
      apply mul_le_mul (hsr.trans hWeightSuccLeTwoT)
        (by linarith only [h1, hDeltaLeInvP, le_mul_of_one_le_left hInvPNonneg hOneLeT]) (by positivity) (by linarith)
    have h3 : C * (Real.sqrt ((segmentDegree β r : ℝ) + 1) * (m * sc.e + δ) + δ) ≤ 5 * C * sc.T ^ 2 * P⁻¹ := by
      have hOneLeTSq : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ hOneLeT
      have : Real.sqrt ((segmentDegree β r : ℝ) + 1) * (m * sc.e + δ) + δ ≤ 5 * sc.T ^ 2 * P⁻¹ := by
        linarith only [h2, hDeltaLeInvP, le_mul_of_one_le_left hInvPNonneg hOneLeTSq]
      have h' := mul_le_mul_of_nonneg_left this hCNonneg2
      linarith only [h']
    have h4 : 5 * C * sc.T ^ 2 * P⁻¹ ≤ 1 / sc.T := by
      rw [le_div_iff₀ hTPos]
      have h5 : 5 * C * sc.T ^ 3 ≤ P := by
        have : sc.T ^ 3 ≤ sc.T ^ 5 := pow_le_pow_right₀ hOneLeT (by norm_num)
        linarith only [hPc, mul_le_mul_of_nonneg_left this hCNonneg2, hCT5Nonneg, hTFifthLower]
      linarith only [mul_le_mul_of_nonneg_right h5 hInvPNonneg, hPMulInvEqOne]
    have hInvTLeLowDigitSum : 1 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
      unfold PrimePowerApproximation.lowDigitSum
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    linarith
  have hR' : C * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (segmentDegree β r + 1) ≤
      sc.G ^ 2 := by
    refine le_trans ?_ hCRhoProductBound
    have : 0 ≤ C * (m * sc.G + δ + 1 + Real.sqrt (m * max US 1 + 1) * Real.log (sc.G ^ 2)) * (segmentDegree β r + 1) := by
      positivity
    linarith only [mul_le_mul_of_nonneg_left hOneLeRho this]
  exact ZetaTheory.WeightedStepFiberCompatibility.filtered_shifted_of_witt_inputs (pathApprox_mono hStackEstimate hR' le_rfl hErrorLeLowDigitSum)

end ZetaTheory.SieveParams.ModulusBounds3
