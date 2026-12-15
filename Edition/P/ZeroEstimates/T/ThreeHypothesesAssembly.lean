/- Reading edition
Combines the indicator, unit-level and sieve bound hypotheses with the vanishing-weight
estimate to establish the main target proposition.
-/

module
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.R.ResidueApproximationDefinitions
public import P.ZeroEstimates.P.PiecewisePeakProfileHypothesis
public import P.ZeroEstimates.E.ExponentialScaleFunctions
public import P.ZeroEstimates.U.UniformGluedIntervalProfileCondition
public import P.ZeroEstimates.S.ScaleParameterExistence
public import P.ZeroEstimates.T.TiledProfileSubspaceDistance
public import P.ZeroEstimates.S.ScaledDensityConstantEstimates
public import P.ZeroEstimates.R.RegimeParameterInequalities
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates

set_option maxHeartbeats 800000 in
theorem main_target_of_three_hypotheses (hL : IntervalProfileApproximation) (hP : DepthOnePlateauApproximation) (hR : ParameterizedProfileApproximation) : InductiveDepthStep := by
  obtain ⟨coordMap, hTenLeCoord, hA⟩ := exists_kappa_single_layer_bound hP
  obtain ⟨auxBound, hPosBounds, hBControl⟩ := exists_kappa_vanishing_weight_bound hL hP hR
  have hκ : 10 ≤ max coordMap auxBound := le_trans hTenLeCoord (le_max_left _ _)
  obtain ⟨c, c', hc, hcPrimeSpec⟩ := exists_admissible_scale_parameters (max coordMap auxBound) hκ
  refine ⟨c, c', by omega, ?_⟩
  intro w m ℓ sc sc₁ g L hExpFactor hℓ hn hn₁ hω₁ hT₁ he₁ hτ₁ hG₁ hScaleSpec hYSpec hLoBound hBalance hLogY hEllLeM hLineContinuous hη
    vr j₀ wd M a hThreeLeW htop hT
  obtain ⟨h, k, S, G, hParams, hSBound, hτ, he, hBoundSmall, hBoundLarge⟩ :=
    hcPrimeSpec m ℓ sc g L hExpFactor hℓ hn hLoBound hBalance hLogY hEllLeM hLineContinuous hη hThreeLeW htop hT
  change RegimeParams (max coordMap auxBound) sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G wd at hParams
  have hEvalCoord := hParams.mono hTenLeCoord (le_max_left _ _)
  have hEvalAux := hParams.mono hPosBounds (le_max_right _ _)
  have hlo : sc.lo = (⌊sc.lo⌋₊ : ℝ) := hBalance.2.2.2.2.2.2.1
  have hYLeFourFloorLo : sc.Y ≤ 4 * (⌊sc.lo⌋₊ : ℝ) := hLoBound.trans_eq (congrArg (fun t => 4 * t) hlo)
  have hmLarge := hParams.m_ge_million
  have hTwoLeM : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := le_trans (by norm_num) hmLarge
    exact_mod_cast this
  have hParamAux := hParams.wd_pos
  have hmRealPos : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hmLarge
  have hmSqWdPos : 0 < (m : ℝ) ^ 2 * wd := by positivity
  have hMWdPos : 0 < (m : ℝ) * wd := by positivity
  have hj := RegimeParams.levelScale_pos g L
  have hcAux := hParams.hBaseBound9
  have hTwoLeC : 2 ≤ c := by omega
  have hEllScaleSpec : IsLocalizedCutoff (1 / 20) (smoothBump (200 * ℓ) (1 / 20)) :=
    iteratedBump_isRadialMollifier (by norm_num) (by norm_num) (by linarith)
  have hK : 2 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (g.K * g.η) := by
    have := hParams.top_le; linarith
  obtain ⟨iA, hIA, hE⟩ := mollified_height_bound (A := 2 ^ h) (m := m) (j₀ := g.scaledLevel2 L)
    (M := (m : ℝ) * wd) (a := (m : ℝ) ^ 2 * wd) hEllScaleSpec g Nat.one_le_two_pow hTwoLeM hj hParams.eight_levelScale_le_m_wd
    hParams.eight_m_wd_le_m_sq_wd hParams.beta_le_levelScale_third hK hParams.etaLe
  have hWitness : AdmissibleLayerIndices g L m h ℓ wd iA hIA := hE
  have hTop := hParams.endpoints_data hWitness.1
  set A := 2 ^ h with hAEq5
  set rr : ℕ → ℝ := fun α => g.β * Real.exp (hIA α * g.η) / ((m : ℝ) ^ 2 * wd) with hrSq
  simp only [M, a]
  have hARealNonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hpc : (200 : ℝ) ≤ ℓ ^ c := le_trans hcAux (le_self_pow₀ (by linarith) (by omega))
  have hsr : ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 = ∑ α : Fin A, (A : ℝ) * rr α :=
    (sum_finProd_eq (fun p => rr p.1)).trans (by simp)
  have hcard : ((A * A : ℕ) : ℝ) = ∑ _α : Fin A, (A : ℝ) := by simp
  refine ⟨A * A, fun x => rr (finProdFinEquiv.symm x).1, fun x => (tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt), fun x => iA (finProdFinEquiv.symm x).1, fun x => hIA (finProdFinEquiv.symm x).1,
    fun x => depthRatio m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2, scaledDensity m,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hAEq5]; positivity
  · exact hParams.card_sq_le_S_cube.trans hSBound
  · have hk := (scaledDensity_bounds hTop).1
    have hParamOfTwoLeC := hParams.log_m_le_ell_pow hTwoLeC
    have hlm : 0 < Real.log m := Real.log_pos (by linarith)
    calc (m : ℝ) / ℓ ^ c ≤ m / (2000 * Real.log m) :=
          div_le_div_of_nonneg_left hmRealPos.le (by positivity) hParamOfTwoLeC
      _ ≤ scaledDensity m := hk
  · exact (scaledDensity_bounds hTop).2
  · intro x
    obtain ⟨hr1, hRadiusBound8⟩ := hTop.hRadiusMem _ (finProdFinEquiv.symm x).1.isLt
    refine ⟨by linarith, hRadiusBound8, ?_, hTop.tiles _ (finProdFinEquiv.symm x).1.isLt⟩
    rw [tower_apply_zero hTop (finProdFinEquiv.symm x).1.isLt]
    exact initialLevel_le_two_mul_m hTop _ (finProdFinEquiv.symm x).2.isLt
  · intro x
    exact hTop.top_eq _ (finProdFinEquiv.symm x).1.isLt
  · intro x i h1 h2
    exact steps_eq_one_on_middle hTop (finProdFinEquiv.symm x).1.isLt _ h1 h2
  · intro x i hi
    beta_reduce at hi
    obtain ⟨h1, h2, -⟩ := hTop.tiles _ (finProdFinEquiv.symm x).1.isLt
    show truncatedGridLevel g L m A k wd (rr (finProdFinEquiv.symm x).1) (hIA (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 i = 0
    unfold truncatedGridLevel
    rw [if_neg (by omega), if_neg (by omega)]
  · intro x
    obtain ⟨-, -, h1, h2, -, -⟩ := hWitness.1 _ (finProdFinEquiv.symm x).1.isLt
    have hee := exp_eta_le g
    have hThirtyLeCReal : (30 : ℝ) ≤ c := by exact_mod_cast (by omega : 30 ≤ c)
    constructor
    · rw [div_le_iff₀ (by linarith)]
      have h3 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c)
      have h4 := mul_le_mul_of_nonneg_left hThirtyLeCReal hMWdPos.le
      linarith
    · have h3 := mul_le_mul_of_nonneg_left hee (by linarith : (0 : ℝ) ≤ 1.3 * ((m : ℝ) * wd))
      have h4 := mul_le_mul_of_nonneg_right hThirtyLeCReal hMWdPos.le
      linarith
  · intro x
    exact measurable_depthRatio hTop _ _
  · intro x μ hμ
    have hμ' : g.scaledLevel2 L ≤ μ := hμ
    obtain ⟨h1, h2⟩ := depthRatio_bounds hTop (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ'
    refine ⟨h1, h2.trans (min_le_min le_rfl ?_)⟩
    have hμp : 0 < μ := lt_of_lt_of_le hj hμ'
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hMWdPos.le hc1) hμp.le
  · intro x μ μ' hμ hμμ'
    exact depthRatio_mono_up_to_ten hTop (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ μ' hμ hμμ'
    exact mul_depthRatio_mono hTop (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμμ'
  · intro x μ hμ hμ'
    exact depthRatio_le_tower_weight hTop (finProdFinEquiv.symm x).1.isLt (finProdFinEquiv.symm x).2.isLt hμ hμ'
  · intro μ hμ
    have hμ' : 2 * g.scaledLevel2 L ≤ μ := hμ
    constructor
    · have key : ∀ α : Fin A, (A : ℝ) * rr α * scaledDensity m * quarticKernel (μ / wd) - 200 * A ≤
          ∑ a : Fin A, rr α * depthRatio m A wd (rr α) a (rr α * μ) := by
        intro α
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun a => depthRatio m A wd (rr α) a (rr α * μ))]
        have h1 := lower_sum_estimate hTop α.isLt hμ'
        obtain ⟨hr1, hRadiusBound8⟩ := hTop.hRadiusMem _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right hRadiusBound8 (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * scaledDensity m * quarticKernel (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * scaledDensity m * quarticKernel (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * scaledDensity m * quarticKernel (μ / wd) - ((A * A : ℕ) : ℝ) * ℓ ^ c
          ≤ ∑ α : Fin A, ((A : ℝ) * rr α * scaledDensity m * quarticKernel (μ / wd) - 200 * A) := by
            rw [hsr, hcard, e1, e2, Finset.sum_sub_distrib]
            exact sub_le_sub le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc hARealNonneg])
        _ ≤ ∑ α : Fin A, ∑ a : Fin A, rr α * depthRatio m A wd (rr α) a (rr α * μ) :=
            Finset.sum_le_sum fun α _ => key α
        _ = ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * depthRatio m A wd (rr (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2 (rr (finProdFinEquiv.symm x).1 * μ) :=
            (sum_finProd_eq (fun p => rr p.1 * depthRatio m A wd (rr p.1) p.2 (rr p.1 * μ))).symm
    · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * (tilingTower hTop α a α.isLt).depthProfile (rr α * μ) ≤
          (A : ℝ) * rr α * scaledDensity m * quarticKernel (μ / wd) + 200 * A := by
        intro α
        rw [← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun a => (tilingTower hTop α a α.isLt).depthProfile (rr α * μ))]
        have h1 := upper_sum_estimate hTop α.isLt hμ'
        obtain ⟨hr1, hRadiusBound8⟩ := hTop.hRadiusMem _ α.isLt
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
        have h3 := mul_le_mul_of_nonneg_right hRadiusBound8 (by linarith : (0 : ℝ) ≤ 100 * A)
        linarith only [h2, h3]
      have e1 : (∑ α : Fin A, (A : ℝ) * rr α) * scaledDensity m * quarticKernel (μ / wd) =
          ∑ α : Fin A, (A : ℝ) * rr α * scaledDensity m * quarticKernel (μ / wd) := by
        rw [Finset.sum_mul, Finset.sum_mul]
      have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
      calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * (tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).depthProfile (rr (finProdFinEquiv.symm x).1 * μ)
          = ∑ α : Fin A, ∑ a : Fin A, rr α * (tilingTower hTop α a α.isLt).depthProfile (rr α * μ) :=
            sum_finProd_eq (fun p => rr p.1 * (tilingTower hTop p.1 p.2 p.1.isLt).depthProfile (rr p.1 * μ))
        _ ≤ ∑ α : Fin A, ((A : ℝ) * rr α * scaledDensity m * quarticKernel (μ / wd) + 200 * A) :=
            Finset.sum_le_sum fun α _ => key α
        _ ≤ (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * scaledDensity m * quarticKernel (μ / wd) + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
            rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
            exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc hARealNonneg])
  · have key : ∀ α : Fin A, ∑ a : Fin A, rr α * ((tilingTower hTop α a α.isLt).n : ℝ) ≤
        4 * ((A : ℝ) * rr α) * scaledDensity m + 200 * A := by
      intro α
      rw [← Finset.mul_sum]
      have hn' : ∀ a : Fin A, ((tilingTower hTop α a α.isLt).n : ℝ) = initialLevel m A k a := fun a => by
        rw [tower_apply_zero hTop]
      simp only [hn']
      rw [Fin.sum_univ_eq_sum_range (fun a => (initialLevel m A k a : ℝ))]
      have h1 := sum_level_counts_le hTop
      obtain ⟨hr1, hRadiusBound8⟩ := hTop.hRadiusMem _ α.isLt
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ rr α)
      have h3 := mul_le_mul_of_nonneg_right hRadiusBound8 (by linarith : (0 : ℝ) ≤ 100 * A)
      linarith only [h2, h3]
    have e1 : 4 * (∑ α : Fin A, (A : ℝ) * rr α) * scaledDensity m =
        ∑ α : Fin A, 4 * ((A : ℝ) * rr α) * scaledDensity m := by
      rw [Finset.mul_sum, Finset.sum_mul]
    have e2 : (∑ _α : Fin A, (A : ℝ)) * ℓ ^ c = ∑ _α : Fin A, (A : ℝ) * ℓ ^ c := Finset.sum_mul _ _ _
    calc ∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1 * ((tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n : ℝ)
        = ∑ α : Fin A, ∑ a : Fin A, rr α * ((tilingTower hTop α a α.isLt).n : ℝ) :=
          sum_finProd_eq (fun p => rr p.1 * ((tilingTower hTop p.1 p.2 p.1.isLt).n : ℝ))
      _ ≤ ∑ α : Fin A, (4 * ((A : ℝ) * rr α) * scaledDensity m + 200 * A) :=
          Finset.sum_le_sum fun α _ => key α
      _ ≤ 4 * (∑ x : Fin (A * A), rr (finProdFinEquiv.symm x).1) * scaledDensity m + ((A * A : ℕ) : ℝ) * ℓ ^ c := by
          rw [hsr, hcard, e1, e2, Finset.sum_add_distrib]
          exact add_le_add le_rfl (Finset.sum_le_sum fun α _ => by linarith only [mul_le_mul_of_nonneg_left hpc hARealNonneg])
  · intro hFieldCond _ hRange hQLe hLogQBaseLe hgq weights JB
    have hParamBound := hParams.one_le_four_m_sq_wd_S
    have hBoundAOfMax := pow_ell_bound hcAux (le_max_left coordMap auxBound) hκ hc
    have hBoundBOfMax := pow_ell_bound hcAux (le_max_right coordMap auxBound) hκ hc
    constructor
    · have hEventually17 : ∀ x : Fin (A * A), IsAdmissibleModulus coordMap sc.ω m ℓ S wd 1 (hRange (tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) := by
        intro x
        obtain ⟨h1, h2, -⟩ := hgq x
        refine (hBoundLarge _ (by exact_mod_cast h1) ?_).mono (le_max_left _ _) hParamBound
        have h2' : ((hRange (tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) ≤ hFieldCond := by exact_mod_cast h2
        exact (Real.log_le_log (by positivity) h2').trans hLogQBaseLe
      have hExpLePrimeFamily : ∀ x : Fin (A * A), Real.exp ((200 * ℓ) ^ (coordMap + 3)) ≤ ((hRange (tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 : ℕ) : ℝ) := by
        intro x
        obtain ⟨-, -, h3⟩ := hgq x
        have : (200 * ℓ) ^ (coordMap + 3) ≤ ℓ ^ c := by
          have := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (coordMap + 3); linarith
        push_cast
        exact (Real.exp_le_exp.2 this).trans h3
      have hSameSecondCoord : ∀ x x' : Fin (A * A), (finProdFinEquiv.symm x).2 = (finProdFinEquiv.symm x').2 →
          hRange (tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1 = hRange (tilingTower hTop (finProdFinEquiv.symm x').1 (finProdFinEquiv.symm x').2 (finProdFinEquiv.symm x').1.isLt).n + 1 := by
        intro x x' hxx'
        rw [tower_apply_zero hTop, tower_apply_zero hTop, hxx']
      have hPa := hA w sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G wd sc₁ iA hIA finProdFinEquiv.symm
        (fun x => hRange (tilingTower hTop (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm x).1.isLt).n + 1) hEvalCoord hWitness hω₁ hn₁ (hScaleSpec.trans hlo) (by rw [hYSpec]; exact hYLeFourFloorLo)
        (by rw [hT₁]; exact hSBound.trans hT) (by rw [hτ₁]; exact hτ) (by rw [he₁]; exact he) hEventually17 hExpLePrimeFamily hSameSecondCoord weights
      intro X hX
      refine Setup2.PathApproximation.mono w (hPa X hX) hSBound ?_ le_rfl
      refine add_le_add (le_of_eq (Finset.sum_congr rfl ?_)) ?_
      · intro x _
        beta_reduce
        rw [← hTop.top_eq _ (finProdFinEquiv.symm x).1.isLt]; push_cast; ring
      · rw [Fintype.card_fin]
        calc ((A * A : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (coordMap + 3)
            = ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * (4 * (200 * ℓ) ^ (coordMap + 3)) := by ring
          _ ≤ ((A * A : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * ℓ ^ c :=
            mul_le_mul_of_nonneg_left hBoundAOfMax (mul_nonneg (Nat.cast_nonneg _) hmSqWdPos.le)
    · have hEventually17 := (hBoundSmall hFieldCond hQLe hLogQBaseLe).mono (le_max_right _ _) hParamBound
      have hPb := hBControl w sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G wd sc iA hIA rr hTop finProdFinEquiv.symm hFieldCond hEvalAux hWitness
        rfl hn hlo hYLeFourFloorLo (hSBound.trans hT) hτ he hEventually17 JB
      intro X hX
      refine Setup2.PathApproximation.mono w (hPb X hX) hSBound ?_ le_rfl
      rw [Fintype.card_fin]
      have hCardMWdNonneg : 0 ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) := by positivity
      have hp0 := pow_nonneg (show (0 : ℝ) ≤ 200 * ℓ by linarith) (auxBound + 3)
      calc ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (200 * ℓ) ^ (auxBound + 3)
          ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * (4 * (200 * ℓ) ^ (auxBound + 3)) :=
            mul_le_mul_of_nonneg_left (by linarith) hCardMWdNonneg
        _ ≤ ((A * A : ℕ) : ℝ) * m * ((m : ℝ) * wd) * ℓ ^ c := mul_le_mul_of_nonneg_left hBoundBOfMax hCardMWdNonneg

end ZeroEstimates
