/- Reading edition
Proves a perturbation lemma for ApproxLe, monotonicity of primewise
approximation in the error, and removal of a scalar factor 1. Then proves that
some constants exist for which, under the stated parameter, scale and modulus
hypotheses and explicit inequalities relating Q, Q2 and modulus7, a matrix
block at Q is bounded by a stack of approximants at Q2, with an explicit error
term. Three moduli appear in the statement, not two.
Name warnings: dist_prod_place_map_le states no distance bound and no place
map. modulus7 is an arbitrary natural parameter.
-/

module

public import P.Zeta.I.InterpolatedLayerProfiles
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.PrimeFibreFrameComparison
public import P.Zeta.B.BumpWindowPerturbation
public import P.Zeta.M.MatrixBlockCertificate
public import P.Zeta.S.ScaleParameterChecks
public import P.Zeta.F.FibreInterpEquivariance
public import P.Zeta.G.GlobalApproximationFromPrimeModels
public import P.Zeta.F.FullRegimeScaledStack
public import P.Zeta.E.ErrorLevelArithmetic
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.P.PathApproximationStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ZetaTheory.SieveParams.averagedWeightProfile.TwoModulusTransfer
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem approxLe_of_dist_le {w : ZeroEstimates.Setup2} {P : Nat.Primes} {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {x y y' : (SampleDomain → σ → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F} {δ d : ℝ} (hxy : ApproxLe δ x y)
    (hd : ∀ E, Uniform2 E → dist (y E) (y' E) ≤ d) : ApproxLe (δ + 2 * d) x y' := by
  intro E E' hE
  have hy := hd E' hE.snd
  have h1 := hxy E E' hE
  have a1 : dist (x (fun ω => E ω + E' ω) ⊞₂ y' E') (x (fun ω => E ω + E' ω) ⊞₂ y E') ≤ d := by
    have := dist_box_eq_of_compatible (x (fun ω => E ω + E' ω)) (y' E') (x (fun ω => E ω + E' ω)) (y E')
    rw [dist_self, zero_add] at this
    exact this.trans (by rw [dist_comm]; exact hy)
  have a3 : dist (x E ⊞₂ y E') (x E ⊞₂ y' E') ≤ d := by
    have := dist_box_eq_of_compatible (x E) (y E') (x E) (y' E')
    rw [dist_self, zero_add] at this
    exact this.trans hy
  linarith [dist_triangle4 (x (fun ω => E ω + E' ω) ⊞₂ y' E') (x (fun ω => E ω + E' ω) ⊞₂ y E')
    (x E ⊞₂ y E') (x E ⊞₂ y' E')]

theorem full_mono_error {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : StructuralData w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : Full2.HasPrimewiseApproximation sc τ' y yp e) (he : e ≤ e') : Full2.HasPrimewiseApproximation sc τ' y yp e' :=
  fun X hX => ZeroEstimates.PrimeWeights2.ForMostGoodPrimes.mono _ (h X hX) he fun _ _ hP E hE hτ => (hP E hE hτ).trans he

theorem le_of_smul_one {w : ZeroEstimates.Setup2} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ (StructuralData.smul 1 y) δ) : Le act ξ y δ := by
  refine ⟨h.1, fun A X hXMem => ?_⟩
  have e : (StructuralData.smul 1 y).Y X = y.Y X := one_smul _ _
  have := h.2 A X hXMem
  rwa [e] at this

end ZetaTheory.SieveParams.averagedWeightProfile.TwoModulusTransfer

namespace ZetaTheory.SieveParams.averagedWeightProfile
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.GradedFlag.Approximation15

theorem dist_prod_place_map_le : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {modulus7 Q Q₂ : ℕ} [NeZero modulus7] [NeZero Q] [NeZero Q₂],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 → ModulusBounds2 β r sc radius3 US modulus7 Q →
    h * sc.T ^ 2 * Q₂ ≤ Q → zc ≤ Real.log Q₂ → radius3 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    ∀ (weightFamily : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 (segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (J₂ : ∀ x : GridParameters Φ β r, w.VanishingWeights sc Q₂ ((excessWeightFamily (β := β) h η k₀ x).toBoundedStep h η)) (α : Φ × Fin (r + 1)),
      Le liftAdd (matrixBlock h η β r k₀ Q weightFamily α) (StructuralData.stack fun b : Unit × Fin (segmentDegree β r + 1) => (J₂ (α, b.2)).toRationalApproximantFamily.toStructuralData)
        (C * PrimePowerApproximation.lowDigitSum sc 6 + C * η * Real.sqrt (r * Θ * (segmentDegree β r + 1))) := by
  obtain ⟨cS, hS⟩ := ZetaTheory.SieveParams.ScaleParameterChecks.exists_scale_and_low_digit_sum_bounds
  obtain ⟨cF, hF⟩ := primeFibre_approx_frameSum
  obtain ⟨cCard, hCardSpec⟩ := BumpPerturbation.frame_dist_le_digitSum
  obtain ⟨cBound, hB⟩ := matrixBlock_full_and_witt
  refine ⟨max 1000 (max cS (max cF (max cCard cBound))), 100, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q Q₂ _ _ _ hN hR hSd hQ₂ hZcLeLogQTwo hQTwoBound3 hLogQTwoLe hY weightFamily J₂ α
  have hRS := hR.mono ((le_max_left cS _).trans (le_max_right 1000 _))
  have hRF := hR.mono (((le_max_left cF _).trans (le_max_right cS _)).trans (le_max_right 1000 _))
  have hRT := hR.mono ((((le_max_left cCard cBound).trans (le_max_right cF _)).trans (le_max_right cS _)).trans
    (le_max_right 1000 _))
  have hRBound := hR.mono ((((le_max_right cCard cBound).trans (le_max_right cF _)).trans (le_max_right cS _)).trans
    (le_max_right 1000 _))
  obtain ⟨hBFirst, hBSecond⟩ := hB hN hRBound hSd weightFamily α
  obtain ⟨-, -, -, -, hCLogT, hDigitSumMono, -, hEpsT⟩ := hS hN hRS.env hRS.hSizeLeTheta hRS.hInvBetaLeTheta
  obtain ⟨hQLeAux, -, -, hSdFour, -⟩ := hSd
  have hFourK : PrimePowerApproximation.isAdmissible2 sc := hR.env.prime_power_scale_of_bounds
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hFourK.1
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hFourK.1
  obtain ⟨hScaledFiveLeSixDiv, hDigitSumAux2, hDigitSumBound, -, -, -⟩ := error_level_chain_bounds hFourK
  have hLowDigitSevenLeOne : PrimePowerApproximation.lowDigitSum sc 7 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
  have hLowDigitNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := Real.rpow_nonneg hTPos.le _
  have hOneLeTRpow : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow hOneLeT (by norm_num)
  have hFiveLeSixDivTwoHundred : PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 6 / 200 := le_trans (le_mul_of_one_le_left hEpsT hOneLeTRpow) hScaledFiveLeSixDiv
  have hInvTLeDigitSum : 1 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hQCastPos : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hQTwoPos : (0 : ℝ) < Q₂ := Nat.cast_pos.mpr (NeZero.pos Q₂)
  have hr1 : (1 : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (segmentDegree β r)]
  have hQLeModulus : (Q : ℝ) ≤ modulus7 := by
    refine le_trans ?_ hQLeAux
    have h4 : (1 : ℝ) ≤ 4 ^ segmentDegree β r := one_le_pow₀ (by norm_num)
    have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
    have h1 : (1 : ℝ) ≤ 4 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this hOneLeTPowTen zero_le_one (by linarith)
      linarith
    calc (Q : ℝ) = 1 * Q := (one_mul _).symm
      _ ≤ 4 ^ segmentDegree β r * ((segmentDegree β r : ℝ) + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right h1 hQCastPos.le
  have hLogModulusNonneg : 0 ≤ Real.log modulus7 := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne modulus7))
  have hLogQLe : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_le_log hQCastPos hQLeModulus
    linarith
  have hLogQTwoLeTRpow : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := hLogQTwoLe.trans hR.hUSLe
  have hTLeTSq : sc.T ≤ sc.T ^ 2 := by
    calc sc.T = sc.T * 1 := (mul_one _).symm
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left hOneLeT hTPos.le
      _ = sc.T ^ 2 := (sq _).symm
  have hTenYNTLeTauQTwo : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left hTLeTSq (mul_nonneg (by norm_num) hy)) hY
    · have h0 : 10 * sc.Y ^ sc.n * sc.T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hTPos.le
      exact h0.trans (mul_pos sc.tauPos hQTwoPos).le
  have hnm : (Fintype.card (Unit × Fin (segmentDegree β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
    have := hCLogT
    have hi : (0 : ℝ) ≤ (((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have hTwoRCast : ((2 * r : ℝ≥0) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [hTwoRCast] at this
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨hyS, hyR⟩ := scaled_stack_full_regime_cert hFourK Q₂ 1 (by rw [NNReal.coe_one]; exact hOneLeTRpow)
    (a' := fun b : Unit × Fin (segmentDegree β r + 1) => (excessWeightFamily (β := β) h η k₀ (α, b.2)).toBoundedStep h η)
    (fun b => (J₂ (α, b.2)).toBoundedStep) (fun b => (J₂ (α, b.2)).le_one) (fun b => J₂ (α, b.2)) hnm hTenYNTLeTauQTwo
    (fun _ => hLogQTwoLeTRpow)
  have hε : 11 * PrimePowerApproximation.lowDigitSum sc 6 ≤ 1 / 10 := by linarith
  have hFourDigitNonneg : 0 ≤ 4 * PrimePowerApproximation.lowDigitSum sc 5 := by linarith
  have hFourDigitLeOne : 4 * PrimePowerApproximation.lowDigitSum sc 5 ≤ 1 := by linarith
  have hDigitSumAux := TransferCertificate.pathApprox_mono hyR le_rfl le_rfl (show 1 / sc.T ≤ 4 * PrimePowerApproximation.lowDigitSum sc 5 by linarith)
  have hDigitBound := TwoModulusTransfer.full_mono_error hyS (show PrimePowerApproximation.lowDigitSum sc 6 ≤ 11 * PrimePowerApproximation.lowDigitSum sc 6 by linarith)
  have hτ : 0 < sc.τ / sc.T := div_pos sc.tauPos hTPos
  have hTauDivLe : sc.τ / sc.T ≤ sc.τ := div_le_self sc.tauPos.le hOneLeT
  have hq : ∀ _ : Unit × Fin (segmentDegree β r + 1), 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q₂ := fun _ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hTPos]
    exact hTenYNTLeTauQTwo
  have hOneLeH : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT) hR.env.threshold_le_half
  have hQ' : ∀ _ : Unit × Fin (segmentDegree β r + 1), (Q₂ : ℝ) ≤ sc.τ / sc.T * Q := fun _ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hTPos]
    have hHPos : 0 < h := by linarith
    have hInvHMulLe : h⁻¹ * Q ≤ sc.τ * Q := mul_le_mul_of_nonneg_right hR.env.hLowScale hQCastPos.le
    have h2 : sc.T ^ 2 * Q₂ ≤ h⁻¹ * Q := by
      rw [le_inv_mul_iff₀ hHPos]
      linarith
    have h3 := mul_le_mul_of_nonneg_left hTLeTSq hQTwoPos.le
    linarith
  have hOneLeG : (1 : ℝ) ≤ sc.G := hOneLeT.trans sc.threshold_le_half
  have hΛ : sc.G ^ 1000 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ hOneLeG (le_max_left 1000 _)) hR.env.lambdaLower2
  have hPrimeEquiv : ∀ P : Nat.Primes, Eqv fun E : SampleDomain → Unit × Fin (segmentDegree β r + 1) → ZMod ((P : ℕ) ^ sc.n) =>
      primeFibreInterp h η β r k₀ w sc.n (α.2 : ℕ) P E := fun P =>
    FibreInterpEquivariance.eqv_smul_fibre_interp (w := w) P sc.n threePoints (fun v => some (threePoints v)) (segmentScale h β r)
      (fun _ => (shiftedLevelCount β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ b => segmentStepProfile h η β r k₀ (α.2 : ℕ) (b.2 : ℕ))
      (fun _ b => (weightFamily (α, b.2)).toBoundedStep) _ (0, 1)
  have hPrimeLocal := fun P : Nat.Primes => FibreInterpEquivariance.eqv_smul_profile_sum (w := w) P sc.n
    (fun b : Unit × Fin (segmentDegree β r + 1) => (excessWeightFamily (β := β) h η k₀ (α, b.2)).toBoundedStep h η)
    (fun b => (J₂ (α, b.2)).toBoundedStep) 1 (some 0)
  have hD : sc.ω.ForMostGoodPrimes (1 / 4) fun P => ApproxLe (PrimePowerApproximation.lowDigitSum sc 1 + 2 * (10 * η * Real.sqrt (r * Θ * (segmentDegree β r + 1))))
      (fun E : SampleDomain → Unit × Fin (segmentDegree β r + 1) → ZMod ((P : ℕ) ^ sc.n) => primeFibreInterp h η β r k₀ w sc.n (α.2 : ℕ) P E)
      (fun E => (1 : ℝ≥0) • GradedFlag.nodeFrameSum (w := w) P sc.n
        (fun φ l => (excessWeightFamily (β := β) h η k₀ (α, l)).toBoundedStep h η) E (some 0)) := by
    refine ZeroEstimates.PrimeWeights2.ForMostGoodPrimes.mono _ (ZeroEstimates.PrimeWeights2.for_most_good_primes_of_forall_mem _ fun P hP => ?_) (by norm_num) fun _ _ hQ => hQ
    refine TwoModulusTransfer.approxLe_of_dist_le (hF hN hRF P hP (α.2 : ℕ)).1 fun E hE => ?_
    rw [one_smul]
    exact hCardSpec hN hRT P hP (α.2 : ℕ) E hE
  have hMain := Full2.le_of_compatible_prime_models hFourK hτ hTauDivLe hnm hq (fun _ => hLogQTwoLeTRpow) hQ' (fun _ => hLogQLe) hΛ hε hFourDigitNonneg hFourDigitLeOne
    hBSecond hDigitSumAux hPrimeEquiv hPrimeLocal hBFirst hDigitBound hD
  refine TransferCertificate.le_mono_error2 (TwoModulusTransfer.le_of_smul_one hMain) ?_
  have hS0 : 0 ≤ η * Real.sqrt (r * Θ * (segmentDegree β r + 1)) := mul_nonneg hN.etaPos.le (Real.sqrt_nonneg _)
  linarith

end ZetaTheory.SieveParams.averagedWeightProfile
