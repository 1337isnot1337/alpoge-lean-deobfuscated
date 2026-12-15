/- Reading edition
Provides power comparison lemmas and error monotonicity, then combines the transfer,
moduli and tiered-weight results to establish the full cone approximation statement.
-/

module
public import P.Zeta.C.ConeApproxStatementDefinition
import P.Zeta.C.ConeApproxFromTransferStructure
import P.Zeta.T.TieredWeightModuliConstruction
import P.Zeta.T.TieredWeightVanishingBounds
import P.Zeta.S.SingleWeightNodeApproximation
import P.Zeta.N.NodeFamilyRegularityBounds
import P.Zeta.G.GridProfileWindowEstimates
import P.Zeta.T.TripleGridProfileAndDigitBounds
import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas
import P.ZeroEstimates.W.WideScalePowerAndErrorEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ConeApproximationAssembly
open ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private theorem nat_cast_le_pow_of_two_le3 {Θ : ℝ} (hΘ : 2 ≤ Θ) (x : ℕ) : (x : ℝ) ≤ Θ ^ x :=
  calc (x : ℝ) ≤ 2 ^ x := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ Θ ^ x := pow_le_pow_left₀ (by norm_num) hΘ x

private theorem pow_mul_le_rpow_of_pow_le {Θ T x : ℝ} {c : ℕ} (hΘ : 0 ≤ Θ) (h : Θ ^ c ≤ T) (hx : 0 ≤ x) :
    Θ ^ ((c : ℝ) * x) ≤ T ^ x := by
  rw [Real.rpow_mul hΘ, Real.rpow_natCast]
  exact Real.rpow_le_rpow (pow_nonneg hΘ c) h hx

private theorem neg_rpow_le_of_pow_le2 {Θ T x : ℝ} {c : ℕ} (hΘ : 0 < Θ) (h : Θ ^ c ≤ T) (hx : 0 ≤ x) :
    T ^ (-x) ≤ Θ ^ (-((c : ℝ) * x)) := by
  have hT : 0 ≤ T := (pow_pos hΘ c).le.trans h
  rw [Real.rpow_neg hT, Real.rpow_neg hΘ.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hΘ _) (pow_mul_le_rpow_of_pow_le hΘ.le h hx)

private theorem approx_mono_error {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : StructuralData w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : HasPrimewiseApproximation sc τ' y yp e) (he : e ≤ e') : HasPrimewiseApproximation sc τ' y yp e' := by
  intro X hX
  exact PrimeWeights2.ForMostGoodPrimes.mono sc.ω (h X hX) he fun P _ hP E hE hECondition => (hP E hE hECondition).trans he

theorem cone_approx_statement_of_inputs (hTS : BlockIndex3.MainApproximation) (hRH2 : ZeroEstimates.BandApproximantExists) : coneApproxStatement := by
  obtain ⟨cStart, hStartSpec⟩ := cone_approx_of_transfer_structure hTS
  obtain ⟨cMid2, hMidSpec⟩ := exists_exponents_of_band_approximant hRH2
  obtain ⟨cHigh, hHighSpec⟩ := single_weight_family_compat
  refine ⟨cStart + cMid2 + cHigh, fun ce hce A => ?_⟩
  obtain ⟨C, auxExponent, hq⟩ := hStartSpec ce (by omega) (A + 1)
  obtain ⟨c₂, hmo⟩ := hMidSpec ce (auxExponent + 1)
  set s : ℕ := auxExponent + c₂ + cHigh + 20 * ce + 729 * A + 20000 with hs
  refine ⟨C, 1000000 * s * s, ?_⟩
  intro w sc g hR hDense hG hScaleOk hGPowLeLambda he Θ r m k hm1 hMAddKEqR hrn hRAux hΘ hThetaPowLeT2 hNormY hβ hη ϖ i₀ hi₀ hIndexBound hϖ f hf hft
  set c : ℕ := 1000000 * s * s with hc
  have hs1 : 1 ≤ s := by omega
  have hSLower : 10000 + 20 * ce ≤ s := by omega
  have hMillionMulSLeC : 1000000 * s ≤ c := Nat.le_mul_of_pos_right _ hs1
  have hss : s * s ≤ c := by
    rw [hc, mul_assoc]
    exact Nat.le_mul_of_pos_left (s * s) (by norm_num)
  have hcs : s ≤ c := le_trans (Nat.le_mul_of_pos_left s (by norm_num)) hMillionMulSLeC
  have hShiftedProductLeC : (auxExponent + c₂ + 9) * auxExponent ≤ c := le_trans (Nat.mul_le_mul (by omega) (by omega)) hss
  have hMulMillionLeC : ∀ a : ℕ, a ≤ s → a * 1000000 ≤ c := fun a ha =>
    le_trans (Nat.mul_le_mul_right _ ha) (by rw [mul_comm]; exact hMillionMulSLeC)
  have hThousandMulLeC : ∀ a : ℕ, a ≤ s → 1000 * a ≤ c := fun a ha =>
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left a (by norm_num : 1000 ≤ 1000000)) (hMulMillionLeC a ha)
  have hle : ∀ a : ℕ, a ≤ s → a ≤ c := fun a ha => le_trans ha hcs
  have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by omega : 0 < s) hcs)
  have hThetaPos : 0 < Θ := by linarith
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hOneLeT : 1 ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : 0 < sc.T := by linarith
  have hThetaPowLeT : ∀ a : ℕ, a ≤ c → Θ ^ a ≤ sc.T := fun a ha => (pow_le_pow_right₀ hOneLeTheta ha).trans hThetaPowLeT2
  have hThetaPowLeThousandthRoot : ∀ a : ℕ, 1000 * a ≤ c → Θ ^ a ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro a ha
    calc Θ ^ a = Θ ^ ((a : ℕ) : ℝ) := (Real.rpow_natCast Θ a).symm
      _ ≤ Θ ^ ((c : ℝ) * (1 / 1000)) := by
          refine Real.rpow_le_rpow_of_exponent_le hOneLeTheta ?_
          have : (1000 * a : ℕ) ≤ (c : ℕ) := ha
          have h' : ((1000 * a : ℕ) : ℝ) ≤ c := by exact_mod_cast this
          push_cast at h'
          linarith
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := pow_mul_le_rpow_of_pow_le hThetaPos.le hThetaPowLeT2 (by norm_num)
  have hThetaLeCube : Θ ≤ Θ ^ 3 := le_self_pow₀ hOneLeTheta (by norm_num)
  have hHundredThetaLeProduct : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ hThetaPos.le
  have hFiveThetaAddFourLeSq : 5 * Θ + 4 ≤ Θ ^ 2 := by rw [sq]; linarith
  have hOneLeBeta : 1 ≤ g.β := by
    have h1 : 1 ≤ sc.T ^ c := one_le_pow₀ hOneLeT
    exact h1.trans hDense.2.2.1
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hOneLeG : 1 ≤ sc.G := by linarith [sc.hundred_le_T, sc.threshold_le_half]
  have hGPowersLeLambda : ∀ a : ℕ, a ≤ c → sc.G ^ a ≤ sc.ω.Λ := fun a ha => (pow_le_pow_right₀ hOneLeG ha).trans hGPowLeLambda
  have hBetaTPowersLeG : ∀ a : ℕ, a ≤ c → (g.β * sc.T) ^ a ≤ sc.G := fun a ha => (pow_le_pow_right₀ hOneLeBetaT ha).trans hG
  have hMLeR : m ≤ r := by omega
  have hrR : (r : ℝ) = m + k := by exact_mod_cast hMAddKEqR.symm
  obtain ⟨q, q', N₁, R, iq, hIq2, iN, J, ScaledLubStepRelationBounds, hN₁, hNOneMulLeQPrime, hQPrimeLe, hlq, hQAux, hTraceZero, hR1, hSqBound⟩ :=
    hmo c (hle _ (by omega)) w sc g (ZeroEstimates.ScaleConditions2.mono (by omega) hR) hDense hG hScaleOk hGPowLeLambda he Θ r m k hm1 hMAddKEqR hrn hRAux hΘ hThetaPowLeT2 hNormY hβ
      hη ϖ i₀ ⌈C * Real.log Θ / g.η⌉₊ hi₀ hIndexBound hϖ f hf hft
  haveI := iq
  haveI := hIq2
  haveI := iN
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hOneLeQAux : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hOneLeNOne : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have hOneLeThetaRpow : (1 : ℝ) ≤ Θ ^ (((auxExponent + 1 : ℕ) : ℝ) * Θ) := Real.one_le_rpow hOneLeTheta (by positivity)
  have hNOneLeQPrime : (N₁ : ℝ) ≤ q' := le_trans (le_mul_of_one_le_right (by positivity) hOneLeThetaRpow) hNOneMulLeQPrime
  have hQPrimeLeQ : (q' : ℝ) ≤ q := by
    refine le_trans ?_ hQPrimeLe
    have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
    have hr1 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h1 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 hr1) hOneLeTPowTen
    calc (q' : ℝ) = q' * 1 := by ring
      _ ≤ q' * (3 ^ r * (r + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg hOneLeQ
  have hLogQPrimeLeLogQ : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) hQPrimeLeQ
  have hLogNOneLeLogQ : Real.log N₁ ≤ Real.log q := Real.log_le_log (by linarith) (hNOneLeQPrime.trans hQPrimeLeQ)
  set Z : ℝ := ((auxExponent + c₂ + 6 : ℕ) : ℝ) * Θ ^ 3 with hDataZ
  have hThetaCubeNonneg : 0 ≤ Θ ^ 3 := (pow_pos hThetaPos 3).le
  have hThetaCubeLeZ : Θ ^ 3 ≤ Z :=
    le_mul_of_one_le_left hThetaCubeNonneg (by exact_mod_cast (by omega : 1 ≤ auxExponent + c₂ + 6))
  have hZLeThetaPow : Z ≤ Θ ^ (auxExponent + c₂ + 9) := by
    rw [hDataZ, show auxExponent + c₂ + 9 = (auxExponent + c₂ + 6) + 3 by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (nat_cast_le_pow_of_two_le3 (by linarith) _) hThetaCubeNonneg
  have hLogQLeZ : Real.log q ≤ Z := by
    refine hlq.trans ?_
    rw [hDataZ]
    refine mul_le_mul_of_nonneg_right ?_ hThetaCubeNonneg
    push_cast
    linarith
  have hHundredLeZ : 100 ≤ Z := by linarith
  have hZT : Z ^ 1000000 ≤ sc.T := by
    calc Z ^ 1000000 ≤ (Θ ^ (auxExponent + c₂ + 9)) ^ 1000000 := pow_le_pow_left₀ (by linarith) hZLeThetaPow _
      _ = Θ ^ ((auxExponent + c₂ + 9) * 1000000) := (pow_mul _ _ _).symm
      _ ≤ sc.T := hThetaPowLeT _ (hMulMillionLeC _ (by omega))
  have hLogqPow : Real.log q ^ auxExponent ≤ sc.T := by
    calc Real.log q ^ auxExponent ≤ (Θ ^ (auxExponent + c₂ + 9)) ^ auxExponent := pow_le_pow_left₀ hLogQNonneg (hLogQLeZ.trans hZLeThetaPow) _
      _ = Θ ^ ((auxExponent + c₂ + 9) * auxExponent) := (pow_mul _ _ _).symm
      _ ≤ sc.T := hThetaPowLeT _ hShiftedProductLeC
  have hLogSumLeThousandthRoot : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hP := pow_pos hThetaPos (auxExponent + c₂ + 9)
    have h1 : Real.log q + Real.log q' ≤ Θ ^ (auxExponent + c₂ + 10) := by
      calc Real.log q + Real.log q' ≤ 2 * Θ ^ (auxExponent + c₂ + 9) := by linarith
        _ ≤ Θ ^ (auxExponent + c₂ + 9) * Θ := by
          have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ)      ≤ Θ) hP.le
          linarith
        _ = Θ ^ (auxExponent + c₂ + 10) := (pow_succ _ _).symm
    exact h1.trans (hThetaPowLeThousandthRoot _ (hThousandMulLeC _ (by omega)))
  have hMKAddFourLeThousandthRoot : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (m : ℝ) + k + 4 ≤ Θ ^ 2 := by rw [← hrR]; linarith
    exact this.trans (hThetaPowLeThousandthRoot 2 (hThousandMulLeC _ (by omega)))
  have hMLeTheta : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hMLeR) hRAux
  have hFiveMAddFourLeRoot : (5 * m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (by linarith : (5 * m : ℝ) + 4 ≤ Θ ^ 2).trans (hThetaPowLeThousandthRoot 2 (hThousandMulLeC _ (by omega)))
  have hExpIndexEtaLeT : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 ?_) hDense.2.1
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (by omega : i₀ ≤ g.K)
    exact mul_le_mul_of_nonneg_right this g.etaPos.le
  have hOneLeExpIndexEta : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.etaPos.le)
  have hTSqLeBeta : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ hOneLeT (hle 2 (by omega))).trans hDense.2.2.1
  have hBetaLeBetaMulExp : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.betaPos.le hOneLeExpIndexEta
  have hHundredTLeTSq : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right sc.hundred_le_T hTPos.le
  have hTLeVarpi : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have hBetaTLeG : g.β * sc.T ≤ sc.G := (le_self_pow₀ hOneLeBetaT hc0).trans hG
  have hBetaExp : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hExpIndexEtaLeT g.betaPos.le
  have hVarpiLeG : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith
  have hRLeGFourth : (R : ℝ) ≤ sc.G ^ 4 := hSqBound.trans (pow_le_pow_right₀ hOneLeG (by norm_num))
  have hScaledQPrimeLeQ : (3 : ℝ) ^ m * (m + 1) * q' * sc.T ^ 10 ≤ q := by
    refine le_trans ?_ hQPrimeLe
    have h3 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) hMLeR
    have hm' : (m : ℝ) + 1 ≤ r + 1 := by
      have : (m : ℝ) ≤ r := by exact_mod_cast hMLeR
      linarith
    have hA : (3 : ℝ) ^ m * (m + 1) ≤ 3 ^ r * (r + 1) := mul_le_mul h3 hm' (by positivity) (by positivity)
    have hB : (0 : ℝ) ≤ q' * sc.T ^ 10 := mul_nonneg (by positivity) (pow_nonneg hTPos.le _)
    calc (3 : ℝ) ^ m * (m + 1) * q' * sc.T ^ 10 = (3 ^ m * (m + 1)) * (q' * sc.T ^ 10) := by ring
      _ ≤ (3 ^ r * (r + 1)) * (q' * sc.T ^ 10) := mul_le_mul_of_nonneg_right hA hB
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
  have hQEstimate := hq w sc g (ZeroEstimates.ScaleConditions2.mono (by omega) hR) (ZeroEstimates.WideScale.wide_scale_parameters_antitone hDense (hle _ (by omega)))
    (hBetaTPowersLeG auxExponent (hle _ (by omega))) hScaleOk (hGPowersLeLambda auxExponent (hle _ (by omega))) he Θ r m k hm1 hMAddKEqR hrn hRAux hΘ (hThetaPowLeT auxExponent (hle _ (by omega))) hNormY hβ
    hη ϖ i₀ hi₀ hIndexBound hϖ f hf hft q q' N₁ R
    (le_trans (Real.rpow_le_rpow_of_exponent_le hOneLeTheta (by push_cast; rw [add_mul, one_mul]; linarith)) hN₁)
    (le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hOneLeTheta (by push_cast; rw [add_mul, one_mul]; linarith))
      (by positivity)) hNOneMulLeQPrime)
    hQPrimeLe hLogqPow hQAux hTraceZero hR1 hSqBound J ScaledLubStepRelationBounds
  have hHighApp := hHighSpec w sc g (ZeroEstimates.ScaleConditions2.mono (by omega) hR) (hBetaTPowersLeG cHigh (hle _ (by omega))) hScaleOk (hGPowersLeLambda cHigh (hle _ (by omega))) Θ r
    m k hm1 hMAddKEqR hrn hRAux hΘ (hThetaPowLeT cHigh (hle _ (by omega))) hNormY hβ hη ϖ i₀ hIndexBound hϖ f hf hft R hR1 hRLeGFourth q q' hQPrimeLe hLogSumLeThousandthRoot hQAux J
  have hScaleEstimate := (single_node_family_regularity hScaleOk hMKAddFourLeThousandthRoot (ZetaTheory.TripleGridProfileHelpers.isDecreasingProfile_gridProfile g f hf)
    (ZetaTheory.Full2.WindowAuxLemmas.grid_indicator_le_one g f) J hScaledQPrimeLeQ hLogSumLeThousandthRoot hQAux (hGPowersLeLambda 100 (hle _ (by omega))) hTLeVarpi hVarpiLeG hR1 hRLeGFourth).1
  have hLogNOneLe2 : Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans hLogNOneLeLogQ (le_trans (by linarith [Real.log_nonneg hOneLeQAux]) hLogSumLeThousandthRoot)
  have hStepAux14 := tieredWeight_moduli_bounds hScaleOk g (by omega : m ≤ sc.n) hFiveMAddFourLeRoot i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ ScaledLubStepRelationBounds hTraceZero
    hLogNOneLe2
  have hLowDigitNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := Real.rpow_nonneg hTPos.le _
  have hDigitMono : PrimePowerApproximation.lowDigitSum sc 5 ≤ PrimePowerApproximation.lowDigitSum sc 6 := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hLowDigitSumLeThetaRpow : PrimePowerApproximation.lowDigitSum sc 6 ≤ Θ ^ (-((A : ℝ) + 10)) := by
    have h1 := neg_rpow_le_of_pow_le2 (x := (1 / 3 : ℝ) ^ 6) hThetaPos hThetaPowLeT2 (by norm_num)
    unfold PrimePowerApproximation.lowDigitSum
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le hOneLeTheta ?_)
    have : ((729 * (A + 10) : ℕ) : ℝ) ≤ c := by exact_mod_cast le_trans (Nat.mul_le_mul_right _ (by norm_num : 729 ≤ 1000)) (hThousandMulLeC (A + 10) (by omega))
    push_cast at this
    norm_num
    linarith
  have hu : 0 < Θ ^ (-(A : ℝ)) := Real.rpow_pos_of_pos hThetaPos _
  have hThetaNegShiftBound : Θ ^ (-((A : ℝ) + 10)) ≤ Θ ^ (-(A : ℝ)) / 10000 := by
    rw [show -((A : ℝ) + 10) = -(A : ℝ) + (-10) by ring, Real.rpow_add hThetaPos]
    have hThetaNegTenBound : Θ ^ (-10 : ℝ) ≤ 1 / 10000 := by
      rw [Real.rpow_neg hThetaPos.le]
      have h2 : (10000 : ℝ) ≤ Θ ^ (10 : ℝ) := by
        have h3 : Θ ^ (2 : ℝ) ≤ Θ ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeTheta (by norm_num)
        rw [Real.rpow_two, sq] at h3
        have h4 : (100 : ℝ) * 100 ≤ Θ * Θ := mul_le_mul hΘ hΘ (by norm_num) hThetaPos.le
        linarith
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2
    calc Θ ^ (-(A : ℝ)) * Θ ^ (-10 : ℝ) ≤ Θ ^ (-(A : ℝ)) * (1 / 10000) := mul_le_mul_of_nonneg_left hThetaNegTenBound hu.le
      _ = Θ ^ (-(A : ℝ)) / 10000 := by ring
  have h1 : Θ ^ (-((A + 1 : ℕ) : ℝ)) ≤ Θ ^ (-(A : ℝ)) / 100 := by
    rw [show -((A + 1 : ℕ) : ℝ) = -(A : ℝ) + (-1) by push_cast; ring, Real.rpow_add hThetaPos, Real.rpow_neg_one]
    have hDistConeLe : Θ⁻¹ ≤ 1 / 100 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hΘ
    calc Θ ^ (-(A : ℝ)) * Θ⁻¹ ≤ Θ ^ (-(A : ℝ)) * (1 / 100) := mul_le_mul_of_nonneg_left hDistConeLe hu.le
      _ = Θ ^ (-(A : ℝ)) / 100 := by ring
  have ho : 10 * PrimePowerApproximation.lowDigitSum sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) := by
    have hTenLeThousandthRoot : (10 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := (by rw [pow_one]; linarith : (10 : ℝ) ≤ Θ ^ 1).trans (hThetaPowLeThousandthRoot 1 (hThousandMulLeC _ (by omega)))
    unfold PrimePowerApproximation.lowDigitSum
    calc 10 * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) :=
          mul_le_mul_of_nonneg_right hTenLeThousandthRoot (Real.rpow_nonneg hTPos.le _)
      _ = sc.T ^ (1 / 1000 + -((1 / 3 : ℝ) ^ 5)) := (Real.rpow_add hTPos _ _).symm
      _ ≤ sc.T ^ (-(1 / 400 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hInvTLeTenLowDigitSum : 1 / sc.T ≤ 10 * PrimePowerApproximation.lowDigitSum sc 5 := by
    unfold PrimePowerApproximation.lowDigitSum
    have hDistConeLe : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [hDistConeLe]
    have h2 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    linarith [Real.rpow_nonneg hTPos.le (-((1 / 3 : ℝ) ^ 5))]
  have hTauNeZero : sc.τ ≠ 0 := sc.tauPos.ne'
  have hTDivTauLeBetaT : sc.T / sc.τ ≤ g.β * sc.T := by
    have hDistConeLe : sc.T / sc.τ ≤ sc.T / g.β⁻¹ :=
      div_le_div_of_nonneg_left hTPos.le (inv_pos.2 g.betaPos) hR.1.2
    rw [div_inv_eq_mul] at hDistConeLe
    linarith
  have hBetaTExp : g.β * sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log (by linarith : 0 < g.β * sc.T)]
    exact Real.exp_le_exp.2 hβ
  have hExpTheta : Real.exp Θ ≤ Θ ^ (((auxExponent + 1 : ℕ) : ℝ) * Θ) := by
    rw [Real.rpow_def_of_pos hThetaPos]
    apply Real.exp_le_exp.2
    have hl : 1 ≤ Real.log Θ := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hc1 : (1 : ℝ) ≤ ((auxExponent + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ auxExponent + 1)
    have hP : 1 ≤ Real.log Θ * ((auxExponent + 1 : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hl hc1
    calc Θ = 1 * Θ := by ring
      _ ≤ (Real.log Θ * ((auxExponent + 1 : ℕ) : ℝ)) * Θ := mul_le_mul_of_nonneg_right hP hThetaPos.le
      _ = Real.log Θ * (((auxExponent + 1 : ℕ) : ℝ) * Θ) := by ring
  have hNOneLeScaledQPrime : (N₁ : ℝ) ≤ sc.τ / sc.T * q' := by
    have hTauDivTNonneg : 0 ≤ sc.τ / sc.T := div_nonneg sc.tauPos.le hTPos.le
    calc (N₁ : ℝ) = sc.τ / sc.T * (N₁ * (sc.T / sc.τ)) := by field_simp
      _ ≤ sc.τ / sc.T * (N₁ * Θ ^ (((auxExponent + 1 : ℕ) : ℝ) * Θ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hTDivTauLeBetaT.trans (hBetaTExp.trans hExpTheta)) (by positivity)) hTauDivTNonneg
      _ ≤ sc.τ / sc.T * q' := mul_le_mul_of_nonneg_left hNOneMulLeQPrime hTauDivTNonneg
  have hTenYPowLe : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * N₁ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hTPos]
    linarith
  have hFiveRSubKLeZ : ((((5 * r - k : ℕ) : ℝ≥0)) : ℝ) ≤ Z := by
    rw [NNReal.coe_natCast]
    have hDistConeLe : ((5 * r - k : ℕ) : ℝ) ≤ 5 * r := by
      have : (5 * r - k : ℕ) ≤ 5 * r := Nat.sub_le _ _
      exact_mod_cast this
    have hThetaSqCube : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
    linarith
  have hUnitFinCardLeZ : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ Z := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    have hThetaSqCube : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
    linarith
  refine ⟨q', N₁, hIq2, iN, singleWeightNodeFamily m k J q' ϖ R, StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ScaledLubStepRelationBounds α).toRationalApproximantFamily.toStructuralData),
    sc.τ / sc.T, Θ ^ (-((A + 1 : ℕ) : ℝ)), 20 * PrimePowerApproximation.lowDigitSum sc 6, 10 * PrimePowerApproximation.lowDigitSum sc 5, Z, ?_⟩
  have hGPowLambda : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := hGPowersLeLambda (10000 + 20 * ce) (hle _ hSLower)
  refine ⟨hHundredLeZ, hZT, hNormY.trans (hThetaLeCube.trans hThetaCubeLeZ), hGPowLambda, div_pos sc.tauPos hTPos, div_le_self sc.tauPos.le hOneLeT,
    hTenYPowLe, hLogNOneLeLogQ.trans hLogQLeZ, hNOneLeScaledQPrime, hLogQPrimeLeLogQ.trans hLogQLeZ, hFiveRSubKLeZ, hUnitFinCardLeZ, hQEstimate, ?_, ?_, ?_, hHighApp, ?_, ?_, ?_⟩
  · exact ho
  · exact TransferCertificate.pathApprox_mono hScaleEstimate (pow_le_pow_right₀ hOneLeG (by norm_num)) (pow_le_pow_right₀ hOneLeG (by norm_num)) le_rfl
  · exact TransferCertificate.pathApprox_mono hStepAux14.2 (pow_le_pow_right₀ hOneLeG (by norm_num)) (pow_le_pow_right₀ hOneLeG (by norm_num)) hInvTLeTenLowDigitSum
  · exact approx_mono_error hStepAux14.1 (by linarith)
  · linarith
  · linarith

end ZetaTheory.Full2.ConeApproximationAssembly
