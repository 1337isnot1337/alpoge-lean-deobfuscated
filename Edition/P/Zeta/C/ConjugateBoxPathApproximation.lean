/- Reading edition
Combines scaled profile approximation with normalization and growth hypotheses to obtain
path approximation for the combined conjugate box sum with explicit bounds.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.ZeroEstimates.L.LayeredProfileConeMetricsAndSteps
public import P.Zeta.C.ConjugateBoxRationalApproximation
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.ZeroEstimates.R.RationalBoxSumPrimeApproximation
public import P.ZeroEstimates.J.JointResidueApproximationAndConeDistance
public import P.ZeroEstimates.R.ResidueConeCombinationLaws
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem HasUniformApprox.exit {w : Setup2 L} {sc : InfiniteDepthScaling} {S G : ℝ} (hreg : w.GrowthScale sc.ω S G) (hc : w.supportedSet ≤ sc.T)
    (hST : S ≤ sc.T) (hELeSPow : sc.e ≤ S⁻¹ ^ 14) (hTauLe15 : sc.τ ≤ tau2 S) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.SizeParams sc.ω S sc.n q) {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeightsFamily sc (q α) (a α))
    {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (hCZeroLe3 : c₀ ≤ 1) (hShiftedEstimate : (c₀ : ℝ)⁻¹ ≤ S)
    (hCardLeS3 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {s : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : HasUniformProfileBounds sc.ω S sc.n s) {B e ρ : ℝ} (hB : B ≤ G) (he : 0 ≤ e) (hρ : 0 ≤ ρ)
    (hd : ∀ P ∈ sc.ω.S, ∑ i : σ × (L ≃ₐ[ℚ] L), ZeroEstimates.Cone.logDistanceSq (P : ℕ) sc.n (s P i) (a i.1 i.2) ≤ ρ ^ 2)
    (h : HasUniformApprox w sc.ω S sc.n (fun P i => c₀ • s P i) q B e) :
    ∀ X : ∀ α, SampleDomain → ResidueVector w.D (q α), Uniform2 (fun o α => X α o) →
      w.PathApproximation (w.combinedConjugateBoxSum J X) (S ^ 3 / c₀) (B / c₀) (3 * e / c₀ + ρ + 1) := by
  classical
  intro X hX
  have hHundredLeS : (100 : ℝ) ≤ S := hreg.1.1
  have hSFiftyLeG : S ^ 50 ≤ G := hreg.1.2.1
  have hGThousandLeLambda : G ^ 1000 ≤ sc.ω.Λ := hreg.1.2.2.2
  have hIn : w.Support2 sc.ω := hreg.2.1
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hSLePow : S ≤ S ^ 50 := le_self_pow₀ hS1 (by norm_num)
  have hOneLeG : 1 ≤ G := by linarith
  have hGLeSq : G ≤ G ^ 2 := le_self_pow₀ hOneLeG (by norm_num)
  have hInvSLeHundredth : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hHundredLeS
  have hInvNonneg3 : 0 ≤ S⁻¹ := inv_nonneg.2 hS0.le
  have hCZeroCastPos : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hTauPos : 0 < sc.τ := sc.tauPos
  have hTauSLeOne : tau2 S ≤ 1 := by
    show S⁻¹ ^ 20 ≤ 1
    exact pow_le_one₀ hInvNonneg3 (by linarith)
  have hτ1 : sc.τ ≤ 1 := hTauLe15.trans hTauSLeOne
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  obtain ⟨y, f, hy, hFNonneg, hfm, hfy⟩ := h X (by convert hX)
  have hy' : w.IsRat (c₀⁻¹ • y) (S ^ 3 / c₀) (B / c₀) := by
    have h1 := hy.smul c₀⁻¹
    rw [NNReal.coe_inv] at h1
    rwa [div_eq_inv_mul, div_eq_inv_mul]
  obtain ⟨x', hx', hXPrimeBound, hXPrimeMost⟩ := ConjugateBoxEstimates.exists_rat_conjugate_box_approx hreg hc hST hELeSPow hTauLe15 J hCardLeS3 X hX
  set scaleMax : ℝ := max (sc.G ^ 2 * S ^ 20) (G ^ 2) with hSLeB
  have hGSqLe2 : G ^ 2 ≤ scaleMax := le_max_right _ _
  have hHundredLeScaleMax : (100 : ℝ) ≤ scaleMax := by linarith
  have hGLe5 : sc.G ≤ sc.G ^ 2 * S ^ 20 := by
    have h1 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have h2 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ (by linarith [sc.hundred_le_T, sc.threshold_le_half]) (by norm_num)
    nlinarith [sc.hundred_le_T, sc.threshold_le_half]
  have hWLe4 : w.supportedSet ≤ scaleMax := by
    have := le_max_left (sc.G ^ 2 * S ^ 20) (G ^ 2)
    linarith [sc.threshold_le_half]
  have hInvLe6 : 1 / scaleMax ≤ S⁻¹ ^ 6 := by
    have hSSixthLeScaleMax : S ^ 6 ≤ scaleMax := by
      have : S ^ 6 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
      linarith
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hSSixthLeScaleMax
  have hInvSixthLeInvS : S⁻¹ ^ 6 ≤ S⁻¹ := pow_le_of_le_one hInvNonneg3 (by linarith) (by norm_num)
  have hInvSixthNonneg : 0 ≤ S⁻¹ ^ 6 := by positivity
  have hCubeDivCLeScaleMax : S ^ 3 / c₀ ≤ scaleMax := by
    have h1 : S ^ 3 / c₀ ≤ S ^ 4 := by
      rw [div_eq_mul_inv]
      calc S ^ 3 * (c₀ : ℝ)⁻¹ ≤ S ^ 3 * S := mul_le_mul_of_nonneg_left hShiftedEstimate (by positivity)
        _ = S ^ 4 := by ring
    have h2 : S ^ 4 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hBDivCLeScaleMax : B / c₀ ≤ scaleMax := by
    rcases le_total 0 B with hB0 | hB0
    · have h1 : B / c₀ ≤ G * S := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hB hShiftedEstimate (by positivity) (by linarith)
      have h2 : G * S ≤ G ^ 2 := by nlinarith
      linarith
    · have : B / c₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hB0 hCZeroCastPos.le
      linarith
  have hScaledGSqLeScaleMax : sc.G ^ 2 * S ^ 20 ≤ scaleMax := le_max_left _ _
  have hΛ : scaleMax ^ 10 ≤ sc.ω.Λ := by
    have hGSqTenthLeLambda : (G ^ 2) ^ 10 ≤ sc.ω.Λ := by
      rw [← pow_mul]
      exact le_trans (pow_le_pow_right₀ hOneLeG (by norm_num)) hGThousandLeLambda
    have hinv : S ^ 14 ≤ 1 / sc.e := by
      rw [le_div_iff₀ he0]
      calc S ^ 14 * sc.e ≤ S ^ 14 * S⁻¹ ^ 14 := mul_le_mul_of_nonneg_left hELeSPow (by positivity)
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hS0.ne', one_pow]
    have hScaledGSqTenthLeLambda : (sc.G ^ 2 * S ^ 20) ^ 10 ≤ sc.ω.Λ := by
      refine le_trans ?_ sc.lambdaLe
      have hGNonneg : 0 ≤ sc.G := by linarith [sc.hundred_le_T, sc.threshold_le_half]
      rw [div_eq_mul_one_div, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      refine mul_le_mul (le_of_eq (by norm_num)) ?_ (by positivity) (by positivity)
      calc S ^ (20 * 10) ≤ S ^ 280 := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 14) ^ 20 := by rw [← pow_mul]
        _ ≤ (1 / sc.e) ^ 20 := pow_le_pow_left₀ (by positivity) hinv 20
    rcases max_choice (sc.G ^ 2 * S ^ 20) (G ^ 2) with hm | hm <;> rw [hSLeB, hm] <;> assumption
  obtain ⟨v, -, -, hMb⟩ := exists_rat_box_sum_approx w sc.ω hIn hHundredLeScaleMax hWLe4 hInvLe6 (by linarith) hCubeDivCLeScaleMax hScaledGSqLeScaleMax hBDivCLeScaleMax hScaledGSqLeScaleMax hΛ hy' hx'
  have hK : 0 < 3 * e + c₀ / 8 := by linarith
  have hMf := PrimeWeights2.for_most_le_of_weighted_sum_le sc.ω hFNonneg (K := 3 * e + c₀ / 8) hK hfm
  have hRatioLeThird : e / (3 * e + c₀ / 8) ≤ 1 / 3 := by rw [div_le_iff₀ hK]; linarith
  obtain ⟨P, hP, ⟨hfP, hBP⟩, hxP⟩ :=
    PrimeWeights2.ForMostGoodPrimes.exists sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hMf hMb) hXPrimeMost) (by linarith)
  have hSp : P ∈ w.SubFamily := hIn (Finset.mem_coe.mpr hP)
  have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hYNonneg : (0 : ℝ) ≤ sc.Y := le_trans (by positivity) hPLeY
  set Q : ℕ := (P : ℕ) ^ sc.n * ⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ with hQ
  have hCardDivTauPos : 0 < (Fintype.card w.D : ℝ) / sc.τ := div_pos (by linarith) hTauPos
  have hPQ : (P : ℕ) ^ sc.n ≤ Q := by
    rw [hQ]; exact Nat.le_mul_of_pos_right _ (Nat.ceil_pos.2 hCardDivTauPos)
  have hQLeEach : ∀ α, Q ≤ q α := fun α => by
    have h1 := (J α 1).hat
    have hceil : (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) ≤ (Fintype.card w.D : ℝ) / sc.τ + 1 :=
      (Nat.ceil_lt_add_one hCardDivTauPos.le).le
    have hPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
    have hOneLeNineCardDivTau : 1 ≤ 9 * (Fintype.card w.D : ℝ) / sc.τ := by rw [le_div_iff₀ hTauPos]; linarith
    have hCardDivTauAddOneLe : (Fintype.card w.D : ℝ) / sc.τ + 1 ≤ 10 * (Fintype.card w.D : ℝ) / sc.τ := by
      have : 10 * (Fintype.card w.D : ℝ) / sc.τ = (Fintype.card w.D : ℝ) / sc.τ + 9 * (Fintype.card w.D : ℝ) / sc.τ := by
        ring
      linarith
    have hYPowMulLeQ : sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ) / sc.τ) ≤ q α := by
      rw [← mul_div_assoc, div_le_iff₀ hTauPos]
      have : sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ)) = 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by ring
      linarith
    have key : ((P : ℕ) : ℝ) ^ sc.n * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) ≤ q α :=
      calc ((P : ℕ) : ℝ) ^ sc.n * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ)
          ≤ sc.Y ^ sc.n * ((Fintype.card w.D : ℝ) / sc.τ + 1) :=
            mul_le_mul hPowLeYPow hceil (by positivity) (pow_nonneg hYNonneg _)
        _ ≤ sc.Y ^ sc.n * (10 * (Fintype.card w.D : ℝ) / sc.τ) :=
            mul_le_mul_of_nonneg_left hCardDivTauAddOneLe (pow_nonneg hYNonneg _)
        _ ≤ q α := hYPowMulLeQ
    rw [hQ]
    exact_mod_cast key
  obtain ⟨E, hESpec⟩ := w.exists_conjugates_near_residues hSp sc.n Q hPQ hQLeEach X hX
  have hCardMulPPowDivQLeTau : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Q : ℝ) ≤ sc.τ := by
    rw [hQ]
    push_cast
    have hPPowPos : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.prop.pos) _
    have hc : (Fintype.card w.D : ℝ) / sc.τ ≤ (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := Nat.le_ceil _
    have hc0 : (0 : ℝ) < (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := lt_of_lt_of_le hCardDivTauPos hc
    rw [div_le_iff₀ (by positivity)]
    have hdc : (Fintype.card w.D : ℝ) ≤ sc.τ * (⌈(Fintype.card w.D : ℝ) / sc.τ⌉₊ : ℝ) := by
      rw [div_le_iff₀ hTauPos] at hc; linarith
    nlinarith
  have hETauSpec : w.conjugatesNearResidues P sc.n sc.τ E (fun α => w.galoisIntegerLift 1 (X α)) :=
    ⟨hESpec.1, fun α τ' => (hESpec.2 α τ').trans hCardMulPPowDivQLeTau⟩
  have hETauBounds : w.Bounds5 P sc.n (tau2 S) E (scaledComponent w X) := ⟨by convert hESpec.1, fun i => (hETauSpec.2 i.1 i.2).trans hTauLe15⟩
  have h1 : dist (w.reduce2 P y) (w.toBase5.coneSum2 P sc.n (fun i => c₀ • s P i) E) ≤ f P := hfy P hP E (by convert hETauBounds)
  have hEvalSmul : w.toBase5.coneSum2 P sc.n (fun i => c₀ • s P i) E = c₀ • w.toBase5.coneSum2 P sc.n (s P) E :=
    ZeroEstimates.Setup2.cone_sum_smul w.toBase5 P h7 (hs.1 P hP).1 c₀ (by convert hESpec.1)
  have h5 : dist (w.reduce2 P (c₀⁻¹ • y)) (w.toBase5.coneSum2 P sc.n (s P) E) ≤ (3 * e + c₀ / 8) / c₀ := by
    have e1 : w.toBase5.coneSum2 P sc.n (s P) E = c₀⁻¹ • (c₀ • w.toBase5.coneSum2 P sc.n (s P) E) :=
      (inv_smul_smul₀ hc₀.ne' _).symm
    have e2 : @dist ((w.A.res P).M.F) _ (w.reduce2 P (c₀⁻¹ • y)) (w.toBase5.coneSum2 P sc.n (s P) E) =
        ((c₀⁻¹ : ℝ≥0) : ℝ) * dist (w.reduce2 P y) (w.toBase5.coneSum2 P sc.n (fun i => c₀ • s P i) E) := by
      rw [w.reduction_smul3, e1, ← hEvalSmul]
      exact MetricCone.dist_smul_smul _ _ _
    rw [e2]
    calc ((c₀⁻¹ : ℝ≥0) : ℝ) * dist (w.reduce2 P y) (w.toBase5.coneSum2 P sc.n (fun i => c₀ • s P i) E)
        ≤ ((c₀⁻¹ : ℝ≥0) : ℝ) * (3 * e + c₀ / 8) :=
          mul_le_mul_of_nonneg_left (h1.trans hfP) (by positivity)
      _ = (3 * e + c₀ / 8) / c₀ := by rw [NNReal.coe_inv]; ring
  have h2 : dist (w.toBase5.coneSum2 P sc.n (s P) E) (w.toBase5.coneSum2 P sc.n (fun i => a i.1 i.2) E) ≤ ρ := by
    have hsq := w.dist_sq_conePoint_eq_sum h7 (hs.1 P hP).1 (fun i => (J i.1 i.2).toBoundedStep) (by convert hESpec.1)
    exact (pow_le_pow_iff_left₀ dist_nonneg hρ two_ne_zero).1 (by rw [hsq]; exact hd P hP)
  have h3 : @dist ((w.A.res P).M.F) _ (w.toBase5.coneSum2 P sc.n (fun i => a i.1 i.2) E) (w.reduce2 P (w.combinedConjugateBoxSum J X)) ≤
      S⁻¹ :=
    (dist_comm _ _).le.trans (hxP E hETauSpec)
  have h4 : dist (w.reduce2 P (w.combinedConjugateBoxSum J X)) (w.reduce2 P x') ≤ S⁻¹ :=
    (w.dist_reduceAt_le P _ _).trans (by rw [dist_comm]; exact hXPrimeBound)
  have hScaledYDistLe : @dist ((w.A.res P).M.F) _ (w.reduce2 P (c₀⁻¹ • y)) (w.toBase5.coneSum2 P sc.n (s P) E) ≤
      (3 * e + c₀ / 8) / c₀ := h5
  have h2' : @dist ((w.A.res P).M.F) _ (w.toBase5.coneSum2 P sc.n (s P) E)
      (w.toBase5.coneSum2 P sc.n (fun i => a i.1 i.2) E) ≤ ρ := h2
  have hEvalDistLe : @dist ((w.A.res P).M.F) _ (w.toBase5.coneSum2 P sc.n (fun i => a i.1 i.2) E) (w.reduce2 P (w.combinedConjugateBoxSum J X)) ≤
      S⁻¹ := h3
  have ht := dist_triangle4 (w.reduce2 P (c₀⁻¹ • y)) (w.toBase5.coneSum2 P sc.n (s P) E)
    (w.toBase5.coneSum2 P sc.n (fun i => a i.1 i.2) E) (w.reduce2 P (w.combinedConjugateBoxSum J X))
  have hResidueTriangle := dist_triangle (w.reduce2 P (c₀⁻¹ • y)) (w.reduce2 P (w.combinedConjugateBoxSum J X)) (w.reduce2 P x')
  have hResidueDistLe : dist (w.reduce2 P (c₀⁻¹ • y)) (w.reduce2 P x') ≤ (3 * e + c₀ / 8) / c₀ + ρ + 2 * S⁻¹ := by linarith
  have hKc : (3 * e + c₀ / 8) / c₀ = 3 * e / c₀ + 1 / 8 := by field_simp
  refine ⟨c₀⁻¹ • y, hy', ?_⟩
  have hScaledYTriangle := dist_triangle (c₀⁻¹ • y) x' (w.combinedConjugateBoxSum J X)
  linarith [hBP.2]

end ZetaTheory.GridApproximation
