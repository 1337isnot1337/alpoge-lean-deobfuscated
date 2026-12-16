/- Reading edition
Starts deriving a uniform constant of the form 2000(c + 100) from band approximant
existence, introducing the scale, grid, and prime data before the main argument.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.AuxiliaryBounds.E.EndomorphismOrderUpperBound
public import P.AuxiliaryBounds.P.ProjectedDistanceForCongruentShifts
public import P.AuxiliaryBounds.H.HeightApproximationFromBandApproximant
public import P.AuxiliaryBounds.S.SmallDistinctIntegerLabels
public import P.ZeroEstimates.Q.QuantitativeErrorBudgetInequalities
public import P.AuxiliaryBounds.T.TruncatedAverageDistanceBound
public import P.AuxiliaryBounds.G.GradedExtensionAndShearOrderBounds
public import P.AuxiliaryBounds.H.HarmonicBalanceAndApproximationTransport
public import P.AuxiliaryBounds.S.ScalingDecreasingProfilesAndGoodPoints
public import P.AuxiliaryBounds.C.CenterMapAndZeroBusemann
public import P.AuxiliaryBounds.E.EndomorphismOrderBoundWithArithmetic
public import P.AuxiliaryBounds.L.LogarithmicSquareBound
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.Auxiliary.V.ValuationPairingPrimeSums
public import P.AuxiliaryBounds.C.CenteredFiberScaleArithmetic

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ScaleArithmetic

theorem profile_perturbation_bound_of_band_approximant (h : BandApproximantExists) : ProfilePerturbationBound := by
  obtain ⟨c', hCCondition, hL⟩ := exists_height_approx_of_band_approximant h
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g hHarmonicBalance q₀ hq₀ σ₀ σ₁ _ _ _ _ j hcard a hst hti hle betaBound lo hi hBetaLower hBetaUpper hBetaLeLo hlh hHiLe hDivBound hint hGapLe
    N _ Nodes Grid _ _ _ _ X T₀ T₁ hCardLe35 hCardSecondLe hNondegData AlgNumbers _ U hU hU₀ hU₁ hQb hE hMulPowLe2 hN u u' hPDvdSub hu hu' V₀ V₀' hVLeft hVPrime3
    hVZeroErrorLe hSep7 x x' hx hx'
  have hBalanceAtC : ScalingGridBounds c' sc g := ScalingGridBounds.mono (by omega) hHarmonicBalance
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have : NeZero (q₀ : ℕ) := ⟨q₀.prop.ne_zero⟩
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hBetaGeOne2 : 1 ≤ g.β := (one_le_pow₀ (by linarith)).trans hHarmonicBalance.2.2.2.1
  obtain ⟨k, hkDef⟩ : ∃ k : ℕ, k = ⌈sc.T ^ 60⌉₊ := ⟨_, rfl⟩
  have hTPowSixtyLeK : sc.T ^ 60 ≤ k := hkDef ▸ Nat.le_ceil _
  have hkLe : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ]; nlinarith only [pow_pos hTPos 60, hT]
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ (by linarith)
    rw [hkDef]; linarith only [h1, h2, h3]
  have hThreeLeK : 3 ≤ k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ (by linarith) (by norm_num)
    have : (3 : ℝ) ≤ k := by linarith only [h1, hTPowSixtyLeK, hT]
    exact_mod_cast this
  have hKQBound := ScaleEstimates6.log_one_add_sum_le_sq hT (Nat.cast_nonneg k) hkLe (Nat.cast_nonneg ((q₀ : ℕ))) hq₀
  obtain ⟨cN, ul, hCNCondition, hcb, hCNAux, hCLogBound, hUlLogBound, hUlAux⟩ :=
    exists_distinct_small_labels sc.ω (T := sc.T ^ 2) (by nlinarith) k (q₀ : ℕ) (u := u) (u' := u')
      (by rw [← Int.cast_abs]; nlinarith only [hu, hT]) (by rw [← Int.cast_abs]; nlinarith only [hu', hT]) hKQBound
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hBetaGeOne2 (by linarith)
  have hYNonneg : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := PrimeWeights2.sum_weights_eq_one_of_subset sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.bounded2 P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  have hUniformBounds : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ AlgNumbers β ∧ (AlgNumbers β : ℝ) ≤ Real.exp sc.T := fun β =>
    ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaT (by omega)) (by positivity)) (hQb β).1,
      (hQb β).2⟩
  have hInrMulTPowLeN : (AlgNumbers (.inr j) : ℝ) * sc.T ^ c' ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (Nat.cast_nonneg _)) hMulPowLe2
  have hEstimateByIndex := fun v : Fin k => hL w sc g hBalanceAtC σ₀ σ₁ j hcard a hst hti hle betaBound hBetaLower hBetaUpper N Nodes Grid X T₀ T₁ hNondegData AlgNumbers U
    hU hU₀ hU₁ hUniformBounds hE hInrMulTPowLeN hN k hkLe (cN v) (by linarith [(hcb v).1]) (hcb v).2.1
  choose z hCompat33 hzint hZCastSucc3 hGoodPrimes2 using hEstimateByIndex
  let D : LocalModels.Data2 w.A.M k :=
    { g := fun v => shear6 (cN v)
      det := fun v => by simp [shear6, Matrix.det_fin_two]
      pairwise_first_rows_independent := fun v v' hvv' => by
        intro hc
        apply hvv'
        apply hCNCondition
        simp [shear6] at hc
        exact_mod_cast hc.symm
      z := z
      R := fun _ => ⌈2 * betaBound * sc.T ^ 4⌉₊ + 4
      int := hzint }

  set V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ := fun α => α.elim (lift2 X) fun β => lift2 (U β) with hVDef
  set b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0 := fun α m μ => betaBound.toNNReal * a α m μ with hBEqSmul
  set scaleUpper : ℝ := g.β * sc.T ^ 2 with hScaleDef3
  set R₀ : ℕ := ⌈2 * betaBound * sc.T ^ 4⌉₊ + 4 with hRZeroEq
  have hBetaBoundNonneg : 0 ≤ betaBound := g.beta_pos.le.trans hBetaLower
  obtain ⟨hRadNonneg, hProdLe, hNormMulLe, he₁, hAuxEstimate, hPowerBound, hKBound, hTenLeBetaT, hPowerEstimate⟩ := integer_step_scale_bounds (c := 2000 * (c' + 100)) (by omega) hT
    hHarmonicBalance.2.2.2.1 hBetaBoundNonneg hBetaUpper sc.tPowInvPos hHarmonicBalance.1.1 hHiLe hTPowSixtyLeK
  have hBetaGeOne2 : 1 ≤ g.β := by
    obtain ⟨-, -, -, hTPowLeBeta, -⟩ := hHarmonicBalance
    exact (one_le_pow₀ (by linarith)).trans hTPowLeBeta
  have hBetaMulExpLtLo : g.β * Real.exp (g.K * g.η) < sc.lo := by
    obtain ⟨-, -, hBalanceLower, -, hBalanceUpper, -⟩ := hHarmonicBalance
    have h1 : 1 < g.β * sc.T := one_lt_mul_of_le_of_lt hBetaGeOne2 (by linarith)
    calc g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hBalanceLower g.beta_pos.le
      _ < (g.β * sc.T) ^ (2000 * (c' + 100)) := lt_self_pow₀ h1 (by omega)
      _ ≤ sc.lo := hBalanceUpper
  have hLoEstimate := scaled_profile_decreasing_bounded_supp hst hti hle (supportUpper := sc.lo) hBetaBoundNonneg hBetaGeOne2 hBetaMulExpLtLo
  have hb : ∀ α, IsDecreasingProfile sc.n (b α) := by
    exact hLoEstimate.1
  have hBUniformBound : ∀ α m μ, (b α m μ : ℝ) ≤ scaleUpper := by
    exact fun α m μ => (hLoEstimate.2.1 α m μ).trans hBetaUpper
  have hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    exact hLoEstimate.2.2
  have hLoLeP : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ) := by
    exact fun P hP => (sc.bounded2 P hP).1
  have hNMulLogPLeT : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.prop.pos
    calc sc.n * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.bounded2 P hP).2) (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.depthBound2
  have hsg := scaled_profile_gap_bounds (n := sc.n) (i := (none : Option (σ₀ ⊕ σ₁))) (j := some (Sum.inr j)) (scaleUpper := scaleUpper) (lo := lo) (hi := hi)
    (lt_of_lt_of_le g.beta_pos hBetaLower) hHiLe (by omega) hKBound hint hGapLe
  have hBInterleaves : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ := by
    exact hsg.1
  have hDiffSupportBounds : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    exact hsg.2.1
  have hBDiffSupport : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ scaleUpper ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    exact hsg.2.2
  have hVLoc : ∀ α, Loc (V α) := by
    intro α
    cases α with
    | none => exact hNondegData.1.comp (fun t => ((t.1).val : ℤ))
    | some β => exact (hU β).1.comp (fun t => (t.val : ℤ))
  have hExistsEForPrime : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Bounds5 (sc.τ / 4) E V := by
    exact exists_reduction_witness_of_balance (by omega) hHarmonicBalance j hNondegData hU₀ hU₁ hQb hE hMulPowLe2
  have hTPowLeBeta2 : sc.T ^ (100 * c' + 10000) ≤ g.β :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hHarmonicBalance.2.2.2.1
  have hBetaTPowLeLambda : (g.β * sc.T) ^ (100 * c' + 10000) ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ hOneLeBetaT (by omega)) hHarmonicBalance.2.2.2.2.2.1
  have he : sc.e ≤ (sc.T ^ (100 * c' + 10000))⁻¹ :=
    hHarmonicBalance.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)))
  have hTauLeRatioPow : sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tLe
  have hGRatioPowLeLambda : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.card_le2
  have hFiberSum : ∀ (u₁ : ℤ) (V₁ : SampleDomain → ℤ) (y : w.A.M.F), Real.log (1 + |(u₁ : ℝ)|) ≤ sc.T → (∀ v, cN v ≠ u₁) →
      sc.ω.ForMostGoodPrimes (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
        (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u₁) →
      Loc V₁ → prob (fun ω => V₁ ω ≠ lift2 X ω + u₁ * lift2 (U (.inr j)) ω) ≤ sc.τ / 4 →
      w.IsGoodCombinedPoint sc a (fun α => α.elim V₁ fun β => lift2 (U β)) y →
      dist ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u₁ : ℚ), 1)).center2) (betaBound.toNNReal • y) ≤
        3 * (g.β * (sc.T ^ 190)⁻¹ + betaBound * sc.e) + 2 * scaleUpper * sc.T ^ 2 / k + 10 := by
    intro u₁ V₁ y hu₁ hCNNeU hFiberInput hV₁ hFiberAux2 hy
    exact dist_centered_fiber_smul_le w sc g j hst hT hTPowLeBeta2 hBetaTPowLeLambda hBetaLower hBetaUpper hHiLe hcard hkLe hThreeLeK (by funext α m μ; rfl) hb hBUniformBound hsupp
      hLoLeP hNMulLogPLeT hBInterleaves hDiffSupportBounds rfl (fun β => rfl) hVLoc hExistsEForPrime hCNCondition hCLogBound D hRZeroEq (fun v => rfl) (fun v => rfl) hCompat33
      hZCastSucc3 hGoodPrimes2 u₁ V₁ y hu₁ hCNNeU hFiberInput hV₁ hFiberAux2 hy
  have hMostPrimes : sc.ω.ForMostGoodPrimes (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
      (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u) :=
    PrimeWeights2.ForMostGoodPrimes.mono _ hUlAux le_rfl fun P _ hP => ⟨hP.1, fun v => (hP.2 v).1⟩
  have hMostPrimes3 : sc.ω.ForMostGoodPrimes (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
      (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u') :=
    PrimeWeights2.ForMostGoodPrimes.mono _ hUlAux le_rfl fun P _ hP => ⟨hP.1, fun v => (hP.2 v).2⟩
  have hFiberSumAtX := hFiberSum u V₀ x (by rw [← Int.cast_abs]; exact hu) (fun v => (hcb v).2.2.1) hMostPrimes hVLeft hVZeroErrorLe hx
  have hFiberSumAtOtherX := hFiberSum u' V₀' x' (by rw [← Int.cast_abs]; exact hu') (fun v => (hcb v).2.2.2) hMostPrimes3 hVPrime3 hSep7 hx'
  obtain ⟨ceilCount, hCeilDef⟩ : ∃ ceilCount : ℕ, ceilCount = ⌈g.β / sc.T ^ 10⌉₊ := ⟨_, rfl⟩
  have hRatioLeCeil : g.β / sc.T ^ 10 ≤ ceilCount := hCeilDef ▸ Nat.le_ceil _
  have hCeilLe : (ceilCount : ℝ) ≤ g.β / sc.T ^ 10 + 1 := hCeilDef ▸ (Nat.ceil_lt_add_one (by linarith only [hTenLeBetaT])).le
  have hOneLeCeil : 1 ≤ ceilCount := by
    have : (1 : ℝ) ≤ ceilCount := by linarith only [hRatioLeCeil, hTenLeBetaT]
    exact_mod_cast this
  have hPrimeErrorNonneg : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := div_nonneg (by positivity) sc.ω.lambda_pos2.le
  have hMostPrimesCombined2 : sc.ω.ForMostGoodPrimes ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      Function.Injective fun v => (cN v : ZMod (P : ℕ)) :=
    PrimeWeights2.ForMostGoodPrimes.mono _ hUlAux (le_add_of_nonneg_left (inv_nonneg.2 (pow_nonneg hTPos.le _))) fun P _ hP => hP.1
  have hMostPrimesForEachV : ∀ v, sc.ω.ForMostGoodPrimes ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
        Bounds5 (sc.τ / 4) E (fun α => α.elim (lift2 X) fun β => lift2 (U β)) →
        dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P sc.n (betaBound.toNNReal • a)
          (rowShear2 E none (some (.inr j)) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹ :=
    fun v => PrimeWeights2.ForMostGoodPrimes.mono _ (hGoodPrimes2 v) (le_add_of_nonneg_right hPrimeErrorNonneg) fun P _ hP => hP
  have hModularValueLe : filtrationDefect q₀ D.supportFiltration (u : ZMod (q₀ : ℕ)) ceilCount ≤ g.β ^ 2 * sc.T ^ 40 :=
    endomorphism_order_bound w sc g hCCondition hHarmonicBalance q₀ hq₀ j hcard a hst hti hle hBetaLower hBetaUpper hBetaLeLo hlh hHiLe hDivBound hint hGapLe X T₀ T₁
      hCardLe35 hCardSecondLe hNondegData U hU hU₀ hU₁ hQb hE hMulPowLe2 hN hkDef cN hCNCondition (fun v => ⟨(hcb v).1, (hcb v).2.1⟩) ul hCNAux hCLogBound
      hUlLogBound rfl hMostPrimesCombined2 D (fun v => rfl) (fun v => rfl) hCompat33 hZCastSucc3 hMostPrimesForEachV hCeilDef _
  have hPairCondition : ∀ u₁ : ℤ, (∀ v, cN v ≠ u₁) → D.IsAdapted ((u₁ : ℚ), 1) := by
    intro u₁ hu₁
    refine ⟨by simp [Prod.ext_iff], fun v hPairEq => hu₁ v ?_⟩
    simp [LocalModels.Data2.ratio_scalar_descends, D, shear6] at hPairEq
    exact_mod_cast (by linarith : (cN v : ℚ) = u₁)
  have hModularEstimate := dist_nu_sq_le_of_congruent q₀ D (by omega) (R₀ := R₀) (fun v => le_rfl) hOneLeCeil (hPDvdSub.symm.dvd)
    (hPairCondition u fun v => (hcb v).2.2.1) (hPairCondition u' fun v => (hcb v).2.2.2)
  have hnum := total_error_le_beta_div_T (β := g.β) (T := sc.T) (betaBound := betaBound) (scaleUpper := scaleUpper) (e := sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹)
    (R₀ := R₀) (Ord := filtrationDefect q₀ D.supportFiltration (u : ZMod (q₀ : ℕ)) ceilCount) (k := k) (q := ceilCount) hT hPowerEstimate le_rfl hRadNonneg hProdLe hNormMulLe
    he₁ hAuxEstimate hTPowSixtyLeK hRatioLeCeil hCeilLe (Nat.cast_nonneg _) hPowerBound (integratedDefect_nonneg _ _ _ _) hModularValueLe
  have hmid : dist ((w.A.pl q₀).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u : ℚ), 1)).center2))
      ((w.A.pl q₀).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u' : ℚ), 1)).center2)) ≤
      √(4 * (8 * ceilCount * R₀ + 4 * (R₀ + 1) * filtrationDefect q₀ D.supportFiltration (u : ZMod (q₀ : ℕ)) ceilCount / (ceilCount * k) + 20 * (R₀ + 1))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by exact_mod_cast hModularEstimate))
  calc dist ((w.A.pl q₀).nu2 (betaBound.toNNReal • x)) ((w.A.pl q₀).nu2 (betaBound.toNNReal • x'))
      ≤ dist ((w.A.pl q₀).nu2 (betaBound.toNNReal • x)) ((w.A.pl q₀).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u : ℚ), 1)).center2)) +
        dist ((w.A.pl q₀).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u : ℚ), 1)).center2))
          ((w.A.pl q₀).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u' : ℚ), 1)).center2)) +
        dist ((w.A.pl q₀).nu2 ((k : ℝ≥0)⁻¹ • (D.supportFiltration.eval2 ((u' : ℚ), 1)).center2)) ((w.A.pl q₀).nu2 (betaBound.toNNReal • x')) :=
        dist_triangle4 _ _ _ _
    _ ≤ g.β / sc.T := by
        have e1 := (AuxiliaryTheory.IndexSet.center_dist_le (w.A.pl q₀) _ _).trans ((dist_comm _ _).le.trans hFiberSumAtX)
        have e2 := (AuxiliaryTheory.IndexSet.center_dist_le (w.A.pl q₀) _ _).trans hFiberSumAtOtherX
        linarith

end ZeroEstimates
