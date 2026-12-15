/- Reading edition
Combines band approximation and perturbation distance hypotheses to obtain a constant such
that, under tower constants and harmonic balance, a specific scaled partition distance is
at most T⁻³.
-/

module
public import P.AuxiliaryBounds.B.BandApproximantHypotheses
import P.AuxiliaryBounds.B.BandConstantProfileIntegrals
import P.AuxiliaryBounds.E.ExponentialGridApproximationData
import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities
import P.AuxiliaryBounds.B.BandApproximantExistence
import P.AuxiliaryBounds.P.PrimePowerDigitGramBound
import P.AuxiliaryBounds.C.ConvexCombinationsOfRationalApproximants
import P.AuxiliaryBounds.C.CrossEnergyAndGramComparisons
import P.AuxiliaryBounds.V.VanishingWeightGramBounds
import P.AuxiliaryBounds.V.VanishingWeightShiftStability
import P.AuxiliaryBounds.C.CompatibleModularDigitApproximations
import P.ZeroEstimates.C.CATZeroBoxDistributivityEstimate
import P.AuxiliaryBounds.I.IntervalAndTowerStepRepresentations
import P.AuxiliaryBounds.T.TowerTruncationProfile
import P.AuxiliaryBounds.Q.QuotientEntropyBound
import P.ZeroEstimates.C.CATZeroConeShiftCompatibilityBound
public import P.AuxiliaryBounds.T.TowerScaleAndWeightTransport

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem exists_tower_scaling_bound (hH : BandApproximantExists) (hR : PerturbationDistanceBound) :
    ∃ c : ℕ, ∀ (w : Setup2) (sc sc₁ : InfiniteDepthScaling) (g : ExtendedGridPoint),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → ScalingGridBounds c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (L : ℕ) (hConstants2 : TowerConstants2 g L) (iA tA : ℕ), g.K ≤ 2 * L → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      L ≤ iA → iA ≤ tA → tA ≤ g.K → (∀ i, iA ≤ i → i < tA → hConstants2.hConstants2 i = 1) → (∀ i, tA ≤ i → hConstants2.hConstants2 i = 0) →
      hConstants2.n ≤ sc.n →
    ∀ (n' b k : ℕ) (z : ℝ), hConstants2.n ≤ n' → n' + b ≤ k → sc.T ^ c ≤ (q₀ : ℝ) ^ b →
      sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n' → k * Real.log q₀ ≤ z → z ≤ sc.T →
    ∀ (targetModulus commonModulus : ℕ) [NeZero targetModulus] [NeZero commonModulus], targetModulus = (q₀ : ℕ) ^ (n' + b) → commonModulus = (q₀ : ℕ) ^ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ commonModulus →
    ∀ (weightsA : w.VanishingWeights sc₁ targetModulus (g.bandIndicatorProfile iA tA)) (JB : w.VanishingWeights sc commonModulus (hConstants2.truncatedDifferenceProfile iA)),
    ∃ S : (SampleDomain → ZMod commonModulus) → w.A.M.F, Eqv S ∧
      (∀ X, Uniform2 X → (S X).mean2 = 0) ∧
      (∀ X, Uniform2 X → norm2 (S X) ≤ 2 * Real.sqrt (2 * sc.T)) ∧
      (∀ X, Uniform2 X → ∀ (Δ : Type) [Fintype Δ] (Z : SampleDomain → Δ) (κ : Δ → ℤ), Indep X Z → Loc Z →
        H Z ≤ sc.T ^ 10 → (∀ d, |(κ d : ℝ)| ≤ sc.T) →
        dist (S (shift2 X (κ ∘ Z)) ⊞₂ partitionValue w.A.toEquivariantModel Z) (S X ⊞₂ partitionValue w.A.toEquivariantModel Z) ≤ (sc.T ^ 20)⁻¹) ∧
      (∀ X, Uniform2 X → ∀ (Δ : Type) (Z : SampleDomain → Δ), Loc Z → H Z ≤ sc.T ^ 10 →
        -(sc.T ^ 20)⁻¹ ≤ pairing2 (S X) (partitionValue w.A.toEquivariantModel Z)) ∧
      (∀ X, Uniform2 X → pairing2 (S X) (partitionValue w.A.toEquivariantModel (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ≤ (sc.T ^ 20)⁻¹) ∧
      ∀ X, Uniform2 X →
        dist ((weightsA.Y (fun ω => ((X ω).val : ZMod targetModulus)) ⊞₂
              (⌈sc.T ^ 3⌉₊ : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ⊞₂
            (JB.Y X ⊞₂ (⌈sc.T ^ 3⌉₊ : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω => (X ω).val / (q₀ : ℕ) ^ n')))
          (S X ⊞₂ (2 * ⌈sc.T ^ 3⌉₊ : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ≤
          (sc.T ^ 3)⁻¹ := by
  obtain ⟨cH, hcH⟩ := exists_vanishing_weights_wide hH
  obtain ⟨cF, hcF⟩ := exists_exponent_gram_quotient_le_inv hH hR
  obtain ⟨m, hMEq⟩ : ∃ m : ℕ, m = 20 * cF + 60 := ⟨_, rfl⟩
  obtain ⟨c, hCEq⟩ : ∃ c : ℕ, c = 1000 * (m + 1) * (cH + 1) * (cF + 1) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc sc₁ g hCOne hScaleEq hOneLeTPow hOneAux hScaleOneTau hScaleOneAux hScaleOneLo hInvNLeScale hApply q₀ hq₀ L hConstants2 iA tA hK hLEtaBound hL hiAux htA hBaseChange hBaseChangeAux
    hNLe19 n' b k z hn' hk hb hPowLe36 hLogLe32 hzLeT targetModulus commonModulus _ _ hBasePos3 hModulusEq hMeasurable2 weightsA JB
  obtain ⟨hHundredLeT, hFirst, hTBound, hBeta, hce, hc1, hMulExponentBound, hExponentBound, hExponentAux, hMMulCHLeC, hBetaLe, hX1, hTLeX, hBetaAux, hTPowBound, hPowProp, hTPowLeBeta2, hLoLeY,
    hLogYLeT, hLogBetaLe, he0, hG4, hm1, hmLower, hLeading2, hEntropyDropPos, hTm, hee, hTLeMax, hOneLeGh, hScaleLower4, hOneLeY4, hNBound16, hQCastPow, hqZeroLower2, hLogQBaseLe, hQCastPos,
    hQLeExpT, hYPow, hYBoundMono, hTCube, hEventually17, hStepBound24, hTY, hKEtaLeLogT, hNKEtaBound, hKEtaLeT2, hBetaMulTPowLe, hTPowLeBetaTPow, hBetaTPowCHBound, hErrorMulTPowLeOne, hMultOne, hTPowerBound, hScaledPowLeLambda,
    hPowTwentyLe3, hRatioBound7, hTPowCHLeBeta, hBetaTPowMono, hInvMono, hRaiseInput, hIntervalCondition, hUpper3, hTenBetaLePow, hTenLeTPow, hYLeQPow, hQPowSplit, hQScaleLower, hT20, hTPowLeG2,
    hTPowMBound, hLeBound2, hτ', hLambdaBound⟩ :=
    tower_scale_bounds_of_harmonic_balance cH cF m c hMEq hCEq sc g hApply q₀ hq₀ L hConstants2 iA tA hK hLEtaBound hL hiAux htA hBaseChange hBaseChangeAux hNLe19 n' b k
      z hn' hk hb hPowLe36 hLogLe32 hzLeT targetModulus commonModulus hBasePos3 hModulusEq hMeasurable2
  set T := sc.T with hTDef
  set eScale : ℝ := (T ^ m)⁻¹ with hEpsDef5
  set gScale : ℝ := max sc.G ((g.β * T ^ m) ^ cH) with hGPrime2
  have hBalance := hApply
  obtain ⟨⟨he, hTauBeta⟩, hKT, hKEta, hTPowLeBeta, hScaleLe, hXLambda, hBalanceAux, hThin, hYAux⟩ := hBalance
  let unitScale : InfiniteDepthScaling :=
    { ω := sc.ω, n := 1, T := T, e := eScale, τ := g.β⁻¹, G := gScale, lo := sc.lo, Y := sc.Y, bounded2 := sc.bounded2,
      one_le_n := le_rfl, depthBound2 := by simpa using hLogYLeT, hundred_le_T := sc.hundred_le_T, threshold_le_half := hTLeMax, tPowInvPos := hEntropyDropPos,
      power_bound := by rw [one_div]; exact inv_anti₀ hTBound hTm, eps_pos := inv_pos.mpr hBeta, tLe := hRatioBound7,
      card_le2 := by rw [hEpsDef5, div_inv_eq_mul]; exact hPowTwentyLe3 }
  have hWeightsNonempty : Nonempty (w.VanishingWeights unitScale commonModulus (g.bandIndicatorProfile iA tA)) :=
    hcH w unitScale g (T ^ m) hTm le_rfl
      ⟨hKT.trans hTm, hKEta.trans hTm, hTPowCHLeBeta, hBetaTPowCHBound.trans (hBetaTPowMono.trans hScaleLe), hBetaTPowCHBound.trans (hBetaTPowMono.trans hXLambda),
        hBalanceAux, hInvMono (inv_anti₀ (by positivity)
          (by rw [← pow_mul]; exact hTPowBound hMMulCHLeC)), hYAux⟩
      (le_max_right _ _) (inv_anti₀ (by positivity) hTPowCHLeBeta) le_rfl _ commonModulus
      hRaiseInput hIntervalCondition hUpper3
      (by
        show sc.Y ^ 1 * (g.β * T ^ m) ^ cH ≤ commonModulus
        rw [pow_one]
        exact (mul_le_mul_of_nonneg_left (hBetaTPowCHBound.trans (hPowProp le_rfl)) (by positivity)).trans
          (hYBoundMono hMMulCHLeC))
      hQLeExpT
  obtain ⟨weights⟩ := hWeightsNonempty
  obtain ⟨rescaled, hRescaled⟩ := Setup2.VanishingWeights.of_le_params w weightsA (sc' := unitScale) hScaleEq.symm hCOne.symm hScaleOneLo.symm hInvNLeScale.symm hOneLeTPow.le
    (hOneAux.le.trans hee) (hScaleOneAux.le.trans (le_max_left _ _)) (hTauBeta.trans hScaleOneTau.symm.le)
    (by
      show 10 * sc.Y ^ 1 ≤ g.β⁻¹ * targetModulus
      rw [pow_one, ← div_eq_inv_mul, le_div_iff₀ hBeta]
      linarith only [hQScaleLower])
  set V : (SampleDomain → ZMod commonModulus) → SampleDomain → ℕ := fun X ω => (X ω).val / (q₀ : ℕ) ^ n' with hV
  set r : ℝ≥0 := (⌈T ^ 3⌉₊ : ℝ≥0) with hr
  have hr1 : 1 ≤ r := by
    have h : 0 < ⌈T ^ 3⌉₊ := Nat.ceil_pos.mpr (by positivity)
    simp only [hr]
    exact_mod_cast h
  have hNondegenerateAux : ∀ X : SampleDomain → ZMod commonModulus, Uniform2 X →
      dist (weightsA.Y (fun ω => ((X ω).val : ZMod targetModulus)) ⊞₂ r • partitionValue w.A.toEquivariantModel (V X))
        (weights.Y X ⊞₂ r • partitionValue w.A.toEquivariantModel (V X)) ≤ 50 * eScale := by
    intro X hX
    have h := Setup2.VanishingWeights.dist_box_add_quotient_le w (sc := unitScale) (q := commonModulus) (qc := targetModulus) (Ω := (q₀ : ℕ) ^ n')
      (u := (q₀ : ℕ) ^ b) (v' := (q₀ : ℕ) ^ (k - (n' + b)))
      (by rw [hModulusEq, hBasePos3, ← pow_add]; congr 1; omega) (by rw [hBasePos3, pow_add]) rfl weights rescaled hX
      (c := fun ω => ((X ω).val : ZMod targetModulus)) (fun ω => by rw [ZMod.val_natCast])
      (by
        show 10 * sc.Y ≤ g.β⁻¹ * (((q₀ : ℕ) ^ n' : ℕ) : ℝ)
        push_cast
        rw [← div_eq_inv_mul, le_div_iff₀ hBeta]
        linarith only [hYLeQPow]) hr1
    rw [hRescaled] at h
    exact h
  obtain ⟨raisedData, hRaised⟩ := Setup2.RationalApproximantFamily.raise_order_of_vanishing w hRaiseInput weights.toRationalApproximantFamily
    (n := sc.n) sc.one_le_n
  obtain ⟨weakenedData, hWeakened⟩ := Setup2.RationalApproximantFamily.mono w JB.toRationalApproximantFamily (R' := gScale) (B' := gScale) (e' := eScale) (τ' := g.β⁻¹)
    (ε' := eScale) (le_max_left _ _) (le_max_left _ _) hee hTauBeta hee
  set e' : ℝ := 120 * eScale with hOneLeE4
  set G' : ℝ := 10 ^ 6 * T ^ 20 * gScale with hG'
  let sc' : InfiniteDepthScaling :=
    { ω := sc.ω, n := sc.n, T := T ^ 20, e := e', τ := g.β⁻¹, G := G', lo := sc.lo, Y := sc.Y,
      bounded2 := sc.bounded2, one_le_n := sc.one_le_n, depthBound2 := sc.depthBound2.trans hT20, hundred_le_T := hHundredLeT.trans hT20,
      threshold_le_half := hTPowLeG2, tPowInvPos := by positivity, power_bound := hLeBound2, eps_pos := inv_pos.mpr hBeta, tLe := hτ',
      card_le2 := hLambdaBound }
  set a : Fin 2 → ℕ → ℝ → ℝ≥0 := ![g.bandIndicatorProfile iA tA, hConstants2.truncatedDifferenceProfile iA] with ha
  let J : ∀ i : Fin 2, w.RationalApproximantFamily sc'.ω commonModulus sc'.n (a i) gScale gScale eScale sc'.τ eScale :=
    Fin.cases (motive := fun i => w.RationalApproximantFamily sc'.ω commonModulus sc'.n (a i) gScale gScale eScale sc'.τ eScale)
      raisedData
      (Fin.cases (motive := fun i => w.RationalApproximantFamily sc'.ω commonModulus sc'.n (a i.succ) gScale gScale eScale sc'.τ eScale)
        weakenedData finZeroElim)
  have hWeightSumEqTrunc : (fun m μ => ∑ i : Fin 2, (fun _ => (1 : ℝ≥0)) i * a i m μ) = (hConstants2.trunc hConstants2.n).toBoundedStep := by
    rw [TowerConstants2.trunc_toBoundedStep_eq_profile, ← interval_add_tower_eq_full hConstants2 hK hL hiAux htA hBaseChange hBaseChangeAux]
    funext m μ
    simp [a, Fin.sum_univ_two]
  obtain ⟨S', hS'⟩ := Setup2.exists_weighted_sum w (sc := sc') Finset.univ (N := 2) (by simp) (by norm_num) a (fun _ => 1) J
    hEntropyDropPos.le
    (by
      intro i _
      fin_cases i
      · exact ⟨hRaiseInput.1, hRaiseInput.2.1, hRaiseInput.2.2.1, fun m hm => hRaiseInput.2.2.2 m (sc.one_le_n.trans hm)⟩
      · exact JB.toBoundedStep)
    (by
      intro i _
      fin_cases i
      · exact weights.supp
      · exact JB.supp)
    (fun _ _ => le_rfl)
    (fun m μ => (congrFun (congrFun hWeightSumEqTrunc m) μ).le.trans (RectangleRepresentation.toBoundedStep_le_one _ m μ))
    hEntropyDropPos
    (by
      show ((2 : ℕ) : ℝ) * eScale + e' / 2 ≤ e'
      rw [hOneLeE4]; push_cast; linarith only [hEntropyDropPos])
    (by
      show 60 * ((2 : ℕ) : ℝ) * eScale ≤ e'
      rw [hOneLeE4]; push_cast; linarith only [hEntropyDropPos])
    hOneLeGh
    (by
      show Real.log (gScale / eScale) ≤ T ^ 20
      rw [hEpsDef5, div_inv_eq_mul]
      have h1 : (gScale * T ^ m) ^ 20 ≤ sc.Y ^ 2 := hPowTwentyLe3.trans sc.Lambda_le_Y_sq
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith only [h2, hLogYLeT, hT20, hTBound])
    (by
      show ((2 : ℕ) : ℝ) ≤ Real.exp (T ^ 20)
      have := Real.add_one_le_exp (T ^ 20)
      push_cast
      linarith only [this, hHundredLeT, hT20])
    (by
      show 10 ^ 5 * ((2 : ℕ) : ℝ) ^ 2 * T ^ 20 * gScale ≤ G'
      rw [hG']
      push_cast
      calc 10 ^ 5 * (2 : ℝ) ^ 2 * T ^ 20 * gScale = 4 * 10 ^ 5 * (T ^ 20 * gScale) := by ring
        _ ≤ 10 ^ 6 * (T ^ 20 * gScale) := mul_le_mul_of_nonneg_right (by norm_num) (by     positivity)
        _ = 10 ^ 6 * T ^ 20 * gScale := by ring)
    (by
      show 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * commonModulus
      rw [← div_eq_inv_mul, le_div_iff₀ hBeta]
      have h1 : (g.β * T) ^ c ≤ (g.β * T) ^ (c * (sc.n + 1)) :=
        hPowProp (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      calc 10 * sc.Y ^ sc.n * g.β = sc.Y ^ sc.n * (10 * g.β) := by ring
        _ ≤ sc.Y ^ sc.n * (g.β * T) ^ (c * (sc.n + 1)) :=
            mul_le_mul_of_nonneg_left (hTenBetaLePow.trans h1) (by positivity)
        _ ≤ commonModulus := hMeasurable2)
    (hLogQBaseLe.trans hT20)
  obtain ⟨S'', hS''⟩ := Setup2.VanishingWeights.exists_weights_same_Y_of_profile_eq w hWeightSumEqTrunc S'
  have hYSumEq : ∀ X, S'.Y X = weights.Y X ⊞₂ JB.Y X := by
    intro X
    rw [hS', cone_sum_fin_two2]
    simp only [one_smul]
    congr 1
    · show raisedData.Y X = weights.Y X
      rw [hRaised]
    · show weakenedData.Y X = JB.Y X
      rw [hWeakened]
  have hVLocal : ∀ X : SampleDomain → ZMod commonModulus, Uniform2 X → Loc (V X) :=
    fun X hX => Loc.comp' hX.1 (fun x : ZMod commonModulus => x.val / (q₀ : ℕ) ^ n')
  have hHVLeT : ∀ X : SampleDomain → ZMod commonModulus, Uniform2 X → H (V X) ≤ T := fun X hX => (entropy_div_le_log hX _).trans hLogQBaseLe
  have hBetaMulTPowLe2 : g.β * T ^ 20 ≤ (g.β * T) ^ 20 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hBetaLe (by norm_num)) (by positivity)
  have hTwentyMulCFLeC : 20 * cF ≤ c := hExponentBound (by omega)
  have hTPowTwentyPowLe : (T ^ 20) ^ cF ≤ T ^ c := by rw [← pow_mul]; exact hTPowBound hTwentyMulCFLeC
  have hBetaTPowLe : (g.β * T ^ 20) ^ cF ≤ (g.β * T) ^ c := by
    calc (g.β * T ^ 20) ^ cF ≤ ((g.β * T) ^ 20) ^ cF := pow_le_pow_left₀ (by positivity) hBetaMulTPowLe2 cF
      _ = (g.β * T) ^ (20 * cF) := (pow_mul _ _ _).symm
      _ ≤ (g.β * T) ^ c := hPowProp hTwentyMulCFLeC
  have hScaleConditions : ScalingGridBounds cF sc' g := by
    refine ⟨⟨?_, le_rfl⟩, hKT.trans hT20, hKEta.trans hT20, hTPowTwentyPowLe.trans hTPowLeBeta, hBetaTPowLe.trans hScaleLe, hBetaTPowLe.trans hXLambda,
      hBalanceAux, hInvMono (inv_anti₀ (by positivity) hTPowTwentyPowLe), hYAux⟩
    show 120 * eScale ≤ ((T ^ 20) ^ cF)⁻¹
    have h1 : T ^ (20 * cF + 60) ≤ T ^ m := hTPowBound hLeading2
    have h2 : (120 : ℝ) ≤ T ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hHundredLeT 60)
    have h3 : 120 * T ^ (20 * cF) ≤ T ^ m := by
      calc 120 * T ^ (20 * cF) ≤ T ^ 60 * T ^ (20 * cF) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = T ^ (20 * cF + 60) := by ring
        _ ≤ T ^ m := h1
    rw [hEpsDef5, ← pow_mul, inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h3]
  have hGramLeInvTPow : ∀ X : SampleDomain → ZMod commonModulus, Uniform2 X → pairing2 (S'.Y X) (partitionValue w.A.toEquivariantModel (V X)) ≤ (T ^ 20)⁻¹ := by
    intro X hX
    have key : ∀ (q : ℕ) [NeZero q], q = (q₀ : ℕ) ^ k → ∀ (J : w.VanishingWeights sc' q (hConstants2.trunc hConstants2.n).toBoundedStep)
        (X : SampleDomain → ZMod q), Uniform2 X →
        pairing2 (J.Y X) (partitionValue w.A.toEquivariantModel fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ 1 / sc'.T := by
      intro q _ hq J X hX
      subst hq
      refine hcF w sc' g hScaleConditions q₀ (hq₀.trans hT20) L hConstants2 hNLe19 ?_ k n' hn' (by omega) ?_ ?_ J X hX
      · refine hLEtaBound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have : 1 / T ^ 20 ≤ 1 / T := one_div_le_one_div_of_le hTBound hT20
        show 1 - 1 / T ≤ 1 - 1 / T ^ 20
        linarith only [this]
      · show sc.Y ^ sc.n * (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k
        have h1 : (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ (g.β * T) ^ (c * (sc.n + 1)) := by
          rw [pow_mul, pow_mul]
          exact pow_le_pow_left₀ (by positivity) hBetaTPowLe _
        calc sc.Y ^ sc.n * (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ sc.Y ^ sc.n * (g.β * T) ^ (c * (sc.n + 1)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ commonModulus := hMeasurable2
          _ = ((q₀ : ℕ) : ℝ) ^ k := by rw [hQCastPow]
      · show ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp (T ^ 20)
        rw [← hQCastPow]
        exact hQLeExpT.trans (Real.exp_le_exp.mpr hT20)
    have h := key commonModulus hModulusEq S'' X hX
    rw [hS''] at h
    simpa [one_div] using h
  refine ⟨S'.Y, S'.eqv, fun X hX => S'.mean X hX, ?_, ?_, ?_, hGramLeInvTPow, ?_⟩
  ·
    intro X hX
    have h := Setup2.VanishingWeights.normSq_sub_crossEnergy_le w S' hX
    have hWeightSumValid : crossEnergy sc'.n (fun m μ => ∑ i ∈ Finset.univ, (fun _ => (1 : ℝ≥0)) i * a i m μ)
        (fun m μ => ∑ i ∈ Finset.univ, (fun _ => (1 : ℝ≥0)) i * a i m μ) ≤ T := by
      rw [hWeightSumEqTrunc]
      exact (selfPairing_le (RectangleRepresentation.toBoundedStep_adapted _) (RectangleRepresentation.toBoundedStep_le_one _) S''.toBoundedStep.1).trans hNKEtaBound
    have hSmallProduct3 : 100 * sc'.e * sc'.T ≤ 1 := by
      show 100 * e' * T ^ 20 ≤ 1
      rw [hOneLeE4, show 100 * (120 * eScale) * T ^ 20 = 12000 * eScale * T ^ 20 by ring]
      exact hStepBound24 (by omega) (by norm_num) (by norm_num) hEntropyDropPos.le le_rfl
    have h2 : norm2 (S'.Y X) ^ 2 ≤ 8 * T := by
      have := (abs_le.mp h).2
      linarith only [this, hWeightSumValid, hSmallProduct3, hFirst]
    have h3 : Real.sqrt (8 * T) = 2 * Real.sqrt (2 * T) := by
      rw [show (8 : ℝ) * T = 2 ^ 2 * (2 * T) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [← h3, ← Real.sqrt_sq (normOf_nonneg (S'.Y X))]
    exact Real.sqrt_le_sqrt h2
  ·
    intro X hX Δ _ Z κ hXZ hDataZ hKappaBound17 hκ
    have hq4 : 4 * T * g.β ≤ commonModulus := by
      have h1 : (g.β * T) ^ 2 ≤ (g.β * T) ^ c := hPowProp (by omega)
      have h2 : sc.Y * (g.β * T) ^ c ≤ commonModulus := hYBoundMono le_rfl
      have h3 : (g.β * T) ^ c ≤ sc.Y * (g.β * T) ^ c := le_mul_of_one_le_left (by positivity) hOneLeY4
      have h4 : 4 * T * g.β ≤ (g.β * T) ^ 2 := by
        rw [sq]; nlinarith only [hX1, hTLeX, hHundredLeT, hBeta, hBetaAux]
      linarith only [h1, h2, h3, h4]
    have h := Setup2.VanishingWeights.dist_shift_box_partition_le w S' hX hDataZ hXZ
      (hKappaBound17.trans ((hTPowBound (show 10 ≤ 20 by norm_num)).trans hTPowLeG2)) κ (fun d => by
        refine (hκ d).trans ?_
        show T ≤ g.β⁻¹ * commonModulus / 4
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← div_eq_inv_mul, le_div_iff₀ hBeta]
        linarith only [hq4])
    refine h.trans ?_
    show 50 * e' ≤ (T ^ 20)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ (by positivity), hOneLeE4,
      show 50 * (120 * eScale) * T ^ 20 = 6000 * eScale * T ^ 20 by ring]
    exact hStepBound24 (by omega) (by norm_num) (by norm_num) hEntropyDropPos.le le_rfl
  ·
    intro X hX Δ Z hDataZ hKappaBound17
    have h := Setup2.VanishingWeights.gram_partition_lower_bound w S' hX hDataZ (hKappaBound17.trans (hTPowBound (show 10 ≤ 20 by norm_num)))
    refine le_trans ?_ h
    apply neg_le_neg
    show 100 * e' * T ^ 20 ≤ (T ^ 20)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ (by positivity), hOneLeE4,
      show 100 * (120 * eScale) * T ^ 20 * T ^ 20 = 12000 * eScale * T ^ 40 by ring]
    exact hStepBound24 (by omega) (by norm_num) (by norm_num) hEntropyDropPos.le le_rfl
  ·
    intro X hX
    have hA2 : norm2 (weights.Y X) ^ 2 ≤ T + 1 := by
      have h := (abs_le.mp (Setup2.VanishingWeights.normSq_sub_crossEnergy_le w weights hX)).2
      have hg : crossEnergy unitScale.n (g.bandIndicatorProfile iA tA) (g.bandIndicatorProfile iA tA) ≤ T := by
        refine (selfPairing_le hIntervalCondition hUpper3 hRaiseInput.1).trans ?_
        show ((1 : ℕ) : ℝ) * (g.K * g.η) ≤ T
        rw [Nat.cast_one, one_mul]; exact hKEtaLeT2
      have hSmallProduct3 : 100 * unitScale.e * unitScale.T ≤ 1 := by
        show 100 * eScale * T ≤ 1
        have := hStepBound24 (j := 1) (C := 100) (by omega) (by norm_num) (by norm_num) hEntropyDropPos.le le_rfl
        simpa using this
      linarith only [h, hg, hSmallProduct3]
    have hNormJBSqLe : norm2 (JB.Y X) ^ 2 ≤ T + 1 := by
      have h := (abs_le.mp (Setup2.VanishingWeights.normSq_sub_crossEnergy_le w JB hX)).2
      have hWeightCondition : g.IsBandConstant (hConstants2.truncatedDifferenceProfile iA) := by
        rw [← hConstants2.towerRect_toBoundedStep (hiAux.trans htA)]; exact RectangleRepresentation.toBoundedStep_adapted _
      have hWeightLeOne : ∀ m μ, hConstants2.truncatedDifferenceProfile iA m μ ≤ 1 := by
        rw [← hConstants2.towerRect_toBoundedStep (hiAux.trans htA)]; exact RectangleRepresentation.toBoundedStep_le_one _
      have hg : crossEnergy sc.n (hConstants2.truncatedDifferenceProfile iA) (hConstants2.truncatedDifferenceProfile iA) ≤ T :=
        (selfPairing_le hWeightCondition hWeightLeOne JB.toBoundedStep.1).trans hNKEtaBound
      have hSmallProduct3 : 100 * sc.e * sc.T ≤ 1 := by
        have := hStepBound24 (j := 1) (C := 100) (by omega) (by norm_num) (by norm_num) he0.le he
        simpa using this
      linarith only [h, hg, hSmallProduct3]
    have hΔ : pairing2 (weights.Y X ⊞₂ JB.Y X) (partitionValue w.A.toEquivariantModel (V X)) - pairing2 (weights.Y X) (partitionValue w.A.toEquivariantModel (V X)) -
        pairing2 (JB.Y X) (partitionValue w.A.toEquivariantModel (V X)) ≤ 3 * (T ^ 20)⁻¹ := by
      have h1 : pairing2 (weights.Y X ⊞₂ JB.Y X) (partitionValue w.A.toEquivariantModel (V X)) ≤ (T ^ 20)⁻¹ := by
        rw [← hYSumEq X]; exact hGramLeInvTPow X hX
      have h2 := Setup2.VanishingWeights.gram_partition_lower_bound w weights hX (hVLocal X hX) (hHVLeT X hX)
      have h3 := Setup2.VanishingWeights.gram_partition_lower_bound w JB hX (hVLocal X hX) (hHVLeT X hX)
      have h2' : 100 * unitScale.e * unitScale.T ≤ (T ^ 20)⁻¹ := by
        show 100 * eScale * T ≤ (T ^ 20)⁻¹
        rw [inv_eq_one_div, le_div_iff₀ (by positivity),
          show 100 * eScale * T * T ^ 20 = 100 * eScale * T ^ 21 by ring]
        exact hStepBound24 (by omega) (by norm_num) (by norm_num) hEntropyDropPos.le le_rfl
      have hScaledErrorLeInvTPow : 100 * sc.e * sc.T ≤ (T ^ 20)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (by positivity),
          show 100 * sc.e * T * T ^ 20 = 100 * sc.e * T ^ 21 by ring]
        exact hStepBound24 (hExponentBound (by omega)) (by norm_num) (by norm_num) he0.le he
      linarith only [h1, h2, h3, h2', hScaledErrorLeInvTPow]
    have hM := dist_shift_combine_le_of_gram_defect (weights.Y X) (JB.Y X) (partitionValue w.A.toEquivariantModel (V X)) hHundredLeT hA2 hNormJBSqLe hΔ
    have hC := hNondegenerateAux X hX
    rw [hYSumEq X]
    have hsplit : dist ((weightsA.Y (fun ω => ((X ω).val : ZMod targetModulus)) ⊞₂ r • partitionValue w.A.toEquivariantModel (V X)) ⊞₂
          (JB.Y X ⊞₂ r • partitionValue w.A.toEquivariantModel (V X)))
        ((weights.Y X ⊞₂ r • partitionValue w.A.toEquivariantModel (V X)) ⊞₂ (JB.Y X ⊞₂ r • partitionValue w.A.toEquivariantModel (V X))) ≤ 50 * eScale := by
      refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
      rw [dist_self, add_zero]; exact hC
    have hFiftyErrorBound : 50 * eScale ≤ (T ^ 3)⁻¹ / 2 := by
      rw [inv_eq_one_div, div_div, le_div_iff₀ (by positivity),
        show 50 * eScale * (T ^ 3 * 2) = 100 * eScale * T ^ 3 by ring]
      exact hStepBound24 (by omega) (by norm_num) (by norm_num) hEntropyDropPos.le le_rfl
    calc _ ≤ _ := dist_triangle _ ((weights.Y X ⊞₂ r • partitionValue w.A.toEquivariantModel (V X)) ⊞₂
            (JB.Y X ⊞₂ r • partitionValue w.A.toEquivariantModel (V X))) _
      _ ≤ 50 * eScale + (T ^ 3)⁻¹ / 2 := add_le_add hsplit hM
      _ ≤ (T ^ 3)⁻¹ := by linarith only [hFiftyErrorBound]

end ZeroEstimates
