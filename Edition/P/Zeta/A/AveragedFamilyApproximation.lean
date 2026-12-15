/- Reading edition
Expresses band-constant profiles as sums of cell indicators and proves a family sum is
close to an average of L family sums with rescaled parameters.
-/

module

public import P.Zeta.T.ThresholdLayerDecomposition
public import P.Zeta.P.ProfileEnergyDistance
public import P.Zeta.F.FamilySumLinearity
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.B.BandApproximantsYieldVanishingWeights
import P.ZeroEstimates.G.GeometricGridRectangleIntegrals
import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.FamilySumApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem grid_point_mem_cell (g : ExtendedGridPoint) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.schemeTensor i := by
  simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc, le_refl, and_true]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right (by linarith) g.etaPos)) g.betaPos

private theorem bandConstant_eq_sum_indicator {g : ExtendedGridPoint} {a : ℕ → ℝ → ℝ≥0} (ht : g.IsBandConstant a) (m : ℕ) :
    a m = fun μ => ∑ i ∈ Finset.range g.K,
      (g.schemeTensor i).indicator (fun _ => a m (g.β * Real.exp ((i + 1) * g.η))) μ := by
  funext μ
  by_cases h : ∃ i < g.K, μ ∈ g.schemeTensor i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hμ]
      exact ht.1 m i hi μ hμ _ (grid_point_mem_cell g i)
    · intro j _ hji
      exact Set.indicator_of_notMem (Set.disjoint_left.1 (ExtendedGridPoint.grid_intervals_disjoint g (Ne.symm hji)) hμ) _
    · intro hi'
      exact absurd (Finset.mem_range.2 hi) hi'
  · push_neg at h
    rw [ht.2 m μ h]
    exact (Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (h i (Finset.mem_range.1 hi)) _).symm

private theorem measurable_of_bandConstant {g : ExtendedGridPoint} {a : ℕ → ℝ → ℝ≥0} (ht : g.IsBandConstant a) (m : ℕ) :
    Measurable (a m) := by
  rw [bandConstant_eq_sum_indicator ht m]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc

private theorem bandConstant_weighted_sum {g : ExtendedGridPoint} {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) {b : ι → ℕ → ℝ → ℝ≥0}
    (ht : ∀ i, g.IsBandConstant (b i)) : g.IsBandConstant (fun m μ => ∑ i ∈ s, c i * b i m μ) := by
  constructor
  · intro m j hj μ hμ μ' hμ'
    exact Finset.sum_congr rfl fun i _ => by rw [(ht i).1 m j hj μ hμ μ' hμ']
  · intro m μ hμ
    exact Finset.sum_eq_zero fun i _ => by rw [(ht i).2 m μ hμ, mul_zero]

set_option maxHeartbeats 800000 in
theorem exists_averaged_family_approx (hH : BandApproximantExists) : ∀ c₀ cOffset : ℕ, ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' →
    ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ) [∀ α, NeZero (q α)],
      Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (L : ℕ), S ^ 7 ≤ L → (L : ℝ) ≤ 2 * S ^ 7 →
    ∃ sc' : InfiniteDepthScaling, sc'.n = sc.n ∧ sc'.T = sc.T ∧ sc'.Y = sc.Y ∧ TowerSandwichBounds c₀ sc' g S z ∧ TowerSandwichBounds cOffset sc' g S z ∧
      ∃ hPointwise11 : ∀ α (l : Fin L), w.VanishingWeights sc' (q α) (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep,
      ∀ X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1), Uniform2 (fun ω k => X k ω) →
        dist (w.stackedOutput N J X) (coneSum Finset.univ fun l : Fin L => (L : ℝ≥0)⁻¹ • w.stackedOutput N (fun α => hPointwise11 α l) X) ≤
          Real.sqrt (Fintype.card σ * N) / S ^ 6 := by
  obtain ⟨cF, hcFSpec⟩ := exists_exponent_vanishing_weights2 hH
  intro c₀ cOffset
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = c₀ + cOffset + 4 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = r * cF := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = c₀ + cOffset + u + 1 := ⟨_, rfl⟩
  refine ⟨20 * (k + 2 * r + 3) + u + 30, ?_⟩
  intro c' hc' w sc g S z hM σ _ _ N a q Ω _ hOmegaSpec J L hLBound3 hL2
  obtain ⟨⟨⟨hEOverT, hInvBetaLeTau⟩, hW⟩, hHundredLe, hzLeS, hST, hnz, hnLog, hKS, hExp, hη, hGAux⟩ := hM
  obtain ⟨hEvalBound, hWData, hWDataAux, hLowerBound, hTPowWLeLambda, hWAux11, hWBound11, hWY⟩ := id hW
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hSPowLeT4 : ∀ j, j ≤ c' → S ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hS1 hj).trans hST
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTGeMillion : (10 : ℝ) ^ 6 ≤ sc.T := by
    have h := hSPowLeT4 3 (by omega)
    have h' : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at h' ⊢
    linarith
  have hβ : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hWDataAux
  have hBetaNonneg : (0 : ℝ) ≤ g.β := by linarith
  have hX1 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hOneLeT
  have hBetaTPos : (0 : ℝ) < g.β * sc.T := by linarith
  have hPowLeBetaTPow : ∀ j : ℕ, sc.T ^ j ≤ (g.β * sc.T) ^ j := fun j =>
    pow_le_pow_left₀ hTPos.le (le_mul_of_one_le_left hTPos.le hβ) j
  have hBetaMulTPowLe2 : g.β * sc.T ^ r ≤ (g.β * sc.T) ^ r := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by omega)) (pow_nonneg hTPos.le r)
  have hBetaTPowLe : (g.β * sc.T ^ r) ^ cF ≤ (g.β * sc.T) ^ u := by
    rw [hu, pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg hBetaNonneg (pow_nonneg hTPos.le r)) hBetaMulTPowLe2 cF
  have hTPowLe : (sc.T ^ r) ^ cF ≤ sc.T ^ c' := by
    rw [← pow_mul, ← hu]
    exact pow_le_pow_right₀ hOneLeT (by omega)
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
  have hSevenLeP : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P hP
  have hLoLeY : sc.lo ≤ sc.Y := (sc.bounded2 P hP).1.trans (sc.bounded2 P hP).2
  have hOneLeY : (1 : ℝ) ≤ sc.Y := le_trans (by norm_num) (hSevenLeP.trans (sc.bounded2 P hP).2)
  have hLogYLeT : Real.log sc.Y ≤ sc.T := by
    have h0 := Real.log_nonneg hOneLeY
    have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
    nlinarith [sc.depthBound2]
  have hOneLeL : (1 : ℝ) ≤ L := le_trans (one_le_pow₀ hS1) hLBound3
  have hLPos : (0 : ℝ) < L := by linarith
  have hOneLeL2 : 1 ≤ L := by exact_mod_cast hOneLeL
  have hLLeT : (L : ℝ) ≤ sc.T := by
    refine hL2.trans (le_trans ?_ (hSPowLeT4 8 (by omega)))
    calc 2 * S ^ 7 ≤ S * S ^ 7 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hS0.le 7)
      _ = S ^ 8 := by ring
  have hLNeZero : (L : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hOneLeL2)
  have hee : sc.e ≤ (sc.T ^ r)⁻¹ := hEOverT.trans (inv_anti₀ (pow_pos hTPos r) (pow_le_pow_right₀ hOneLeT (by omega)))
  have hTLeBetaTPow : sc.T ≤ (g.β * sc.T) ^ k :=
    (le_mul_of_one_le_left hTPos.le hβ).trans (le_self_pow₀ hX1 (by omega))
  have hInvTPowLe : (sc.T ^ r)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]
    exact inv_anti₀ hTPos (le_self_pow₀ hOneLeT (by omega))
  have hτ' : sc.τ ≤ ((sc.T ^ r)⁻¹ / sc.T) ^ 4 :=
    sc.tauBound2.trans (pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hTPos.le) (div_le_div_of_nonneg_right hee hTPos.le) 4)
  have hRatioPowLeLambda : ((g.β * sc.T) ^ k / (sc.T ^ r)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc ((g.β * sc.T) ^ k * sc.T ^ r) ^ 20 ≤ ((g.β * sc.T) ^ k * (g.β * sc.T) ^ r) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg (pow_nonneg hBetaTPos.le k) (pow_nonneg hTPos.le r))
            (mul_le_mul_of_nonneg_left (hPowLeBetaTPow r) (pow_nonneg hBetaTPos.le k)) 20
      _ = (g.β * sc.T) ^ (20 * (k + r)) := by ring
      _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
      _ ≤ sc.ω.Λ := hTPowWLeLambda
  let sc' : InfiniteDepthScaling :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := (sc.T ^ r)⁻¹, τ := sc.τ, G := (g.β * sc.T) ^ k, lo := sc.lo,
      Y := sc.Y, bounded2 := sc.bounded2, one_le_n := sc.one_le_n, depthBound2 := sc.depthBound2, hundred_le_T := sc.hundred_le_T,
      threshold_le_half := hTLeBetaTPow, tPowInvPos := inv_pos.2 (pow_pos hTPos r), power_bound := hInvTPowLe, tauPos := sc.tauPos, tauBound2 := hτ',
      lambdaLe := hRatioPowLeLambda }
  have hTower : ∀ j, j ≤ c₀ + cOffset → TowerSandwichBounds j sc' g S z := fun j hj =>
    { width_params_exist := ⟨⟨inv_anti₀ (pow_pos hTPos j) (pow_le_pow_right₀ hOneLeT (by omega)), hInvBetaLeTau⟩,
        (GridParameters.antitone_exponent2 hW hOneLeT (by omega) : GridParameters j sc g sc.T)⟩
      logBound2 := hHundredLe, valLeOne := hzLeS, hSPowLeT3 := (pow_le_pow_right₀ hS1 (by omega)).trans hST, scaled_linear_term_le_fourth_pow := hnz,
      depthBound2 := hnLog, hKLe12 := hKS, scaled_bound_le := hExp, etaLe := hη,
      scaleCondition := pow_le_pow_right₀ hX1 (by omega) }
  have hθ : ∀ l : Fin L, (0 : ℝ) ≤ (((l : ℕ) : ℝ) + 1) / L := fun l => by positivity
  have hStepProps : ∀ α (l : Fin L),
      IsDecreasingProfile sc.n (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep ∧
      g.IsBandConstant (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep ∧
      ∀ m μ, (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep m μ ≤ 1 := fun α l =>
    thresholdRectangle_step_props (J α).toBoundedStep (hOmegaSpec.tiles α) (hθ l)
  have hWr : GridParameters cF sc' g (sc.T ^ r) := by
    have hXm : (g.β * sc.T ^ r) ^ cF ≤ (g.β * sc.T) ^ c' := hBetaTPowLe.trans (pow_le_pow_right₀ hX1 (by omega))
    refine ⟨hEvalBound.trans (le_self_pow₀ hOneLeT (by omega)), hWData.trans (le_self_pow₀ hOneLeT (by omega)), hTPowLe.trans hWDataAux,
      hXm.trans hLowerBound, hXm.trans hTPowWLeLambda, hWAux11, fun P hP => ?_, hWY⟩
    obtain ⟨hl, hr'⟩ := hWBound11 P hP
    refine ⟨hl, hr'.trans ?_⟩
    have : (sc.T ^ c')⁻¹ ≤ ((sc.T ^ r) ^ cF)⁻¹ := inv_anti₀ (pow_pos (pow_pos hTPos r) cF) hTPowLe
    gcongr
  have hWeightsNonempty : ∀ α (l : Fin L),
      Nonempty (w.VanishingWeights sc' (q α) (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep) := by
    intro α l
    have hTauLeInv : sc.τ ≤ ((sc.T ^ r) ^ cF)⁻¹ := by
      have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [div_le_one hTPos]; exact hOneLeT)
      have hx : sc.e / sc.T ≤ sc.e := div_le_self sc.tPowInvPos.le hOneLeT
      refine sc.tauBound2.trans ((pow_le_of_le_one (div_nonneg sc.tPowInvPos.le hTPos.le) (hx.trans he1) (by norm_num)).trans
        (hx.trans (hEOverT.trans (inv_anti₀ (pow_pos (pow_pos hTPos r) cF) hTPowLe))))
    have hqPos : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos _)
    exact hcFSpec w sc' g (sc.T ^ r) (le_self_pow₀ hOneLeT (by omega)) le_rfl hWr
      (hBetaTPowLe.trans (pow_le_pow_right₀ hX1 (by omega))) hTauLeInv hInvBetaLeTau _ (q α) (hStepProps α l).1 (hStepProps α l).2.1 (hStepProps α l).2.2
      ((mul_le_mul_of_nonneg_left (hBetaTPowLe.trans (pow_le_pow_right₀ hX1 (by omega))) (pow_nonneg (by linarith) _)).trans
        (hOmegaSpec.hYPowLeQ2 α))
      ((Real.log_le_iff_le_exp hqPos).1 (J α).qCondition)
  let hPointwise11 : ∀ α (l : Fin L), w.VanishingWeights sc' (q α) (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep :=
    fun α l => (hWeightsNonempty α l).some
  have hee' : (sc.T ^ r)⁻¹ ≤ 60 * (L : ℝ) * (sc.T ^ r)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.2 (pow_nonneg hTPos.le r)) (by linarith)
  have hScaledLPos : 0 < 60 * (L : ℝ) * (sc.T ^ r)⁻¹ := mul_pos (by linarith) (inv_pos.2 (pow_pos hTPos r))
  have hScaledLLeInvT : 60 * (L : ℝ) * (sc.T ^ r)⁻¹ ≤ 1 / sc.T := by
    have h3 : 60 * (L : ℝ) * sc.T ≤ sc.T ^ r := by
      calc 60 * (L : ℝ) * sc.T ≤ 60 * sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) hTPos.le
        _ ≤ sc.T * sc.T * sc.T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hTPos.le) hTPos.le
        _ = sc.T ^ 3 := by ring
        _ ≤ sc.T ^ r := pow_le_pow_right₀ hOneLeT (by omega)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hTPos r) hTPos]
    linarith
  have hTauLe2 : sc.τ ≤ (60 * (L : ℝ) * (sc.T ^ r)⁻¹ / sc.T) ^ 4 :=
    sc.tauBound2.trans (pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hTPos.le)
      (div_le_div_of_nonneg_right (hee.trans hee') hTPos.le) 4)
  have hMaxRatioPowLe : (max sc.G ((g.β * sc.T) ^ (k + r + 3)) / (60 * (L : ℝ) * (sc.T ^ r)⁻¹)) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * sc.T) ^ (k + r + 3)) with h | h
    · rw [max_eq_right h]
      calc _ ≤ ((g.β * sc.T) ^ (k + r + 3) / (sc.T ^ r)⁻¹) ^ 20 :=
            pow_le_pow_left₀ (div_nonneg (pow_nonneg hBetaTPos.le _) hScaledLPos.le)
              (div_le_div_of_nonneg_left (pow_nonneg hBetaTPos.le _) (inv_pos.2 (pow_pos hTPos r)) hee') 20
        _ ≤ ((g.β * sc.T) ^ (k + r + 3) * (g.β * sc.T) ^ r) ^ 20 := by
            rw [div_inv_eq_mul]
            exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hBetaTPos.le _) (pow_nonneg hTPos.le _))
              (mul_le_mul_of_nonneg_left (hPowLeBetaTPow r) (pow_nonneg hBetaTPos.le _)) 20
        _ = (g.β * sc.T) ^ (20 * (k + 2 * r + 3)) := by ring
        _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
        _ ≤ sc.ω.Λ := hTPowWLeLambda
    · rw [max_eq_left h]
      have hGNonneg : 0 ≤ sc.G := by linarith [sc.threshold_le_half]
      exact (pow_le_pow_left₀ (div_nonneg hGNonneg hScaledLPos.le)
        (div_le_div_of_nonneg_left hGNonneg sc.tPowInvPos (hee.trans hee')) 20).trans sc.lambdaLe
  let scaledSc : InfiniteDepthScaling :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := 60 * (L : ℝ) * (sc.T ^ r)⁻¹, τ := sc.τ,
      G := max sc.G ((g.β * sc.T) ^ (k + r + 3)), lo := sc.lo, Y := sc.Y, bounded2 := sc.bounded2,
      one_le_n := sc.one_le_n, depthBound2 := sc.depthBound2, hundred_le_T := sc.hundred_le_T, threshold_le_half := sc.threshold_le_half.trans (le_max_left _ _),
      tPowInvPos := hScaledLPos, power_bound := hScaledLLeInvT, tauPos := sc.tauPos, tauBound2 := hTauLe2, lambdaLe := hMaxRatioPowLe }
  have hExistsSameY : ∀ α, ∃ J' : w.VanishingWeights scaledSc (q α) (a α), J'.Y = (J α).Y := fun α =>
    Setup2.VanishingWeights.of_le_params w (J α) (sc' := scaledSc) rfl rfl rfl rfl le_rfl (hee.trans hee') (le_max_left _ _) le_rfl
      (J α).hat
  choose approx6 hJSpec12 using hExistsSameY
  have hAvgSum : ∀ α m μ, ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep m μ ≤ 1 := by
    intro α m μ
    calc _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin L)), (L : ℝ≥0)⁻¹ * 1 :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ((hStepProps α l).2.2 m μ) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_inv_cancel₀ hLNeZero]
  have hLogRatioLeT : Real.log ((g.β * sc.T) ^ k / (sc.T ^ r)⁻¹) ≤ sc.T := by
    rw [div_inv_eq_mul]
    have h1 : (g.β * sc.T) ^ k * sc.T ^ r ≤ sc.Y := calc
      _ ≤ (g.β * sc.T) ^ k * (g.β * sc.T) ^ r := mul_le_mul_of_nonneg_left (hPowLeBetaTPow r) (pow_nonneg hBetaTPos.le k)
      _ = (g.β * sc.T) ^ (k + r) := by ring
      _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
      _ ≤ sc.lo := hLowerBound
      _ ≤ sc.Y := hLoLeY
    exact (Real.log_le_log (mul_pos (pow_pos hBetaTPos k) (pow_pos hTPos r)) h1).trans hLogYLeT
  have hScaleLeMax : 10 ^ 5 * (L : ℝ) ^ 2 * sc.T * (g.β * sc.T) ^ k ≤ max sc.G ((g.β * sc.T) ^ (k + r + 3)) := by
    refine le_trans ?_ (le_max_right _ _)
    have h4 : 10 ^ 5 * (L : ℝ) ^ 2 * sc.T ≤ sc.T ^ 4 := by
      have hLSqLeTSq : (L : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ hLPos.le hLLeT 2
      calc 10 ^ 5 * (L : ℝ) ^ 2 * sc.T ≤ 10 ^ 5 * sc.T ^ 2 * sc.T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLSqLeTSq (by norm_num)) hTPos.le
        _ = 10 ^ 5 * sc.T ^ 3 := by ring
        _ ≤ sc.T * sc.T ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hTPos.le 3)
        _ = sc.T ^ 4 := by ring
    calc 10 ^ 5 * (L : ℝ) ^ 2 * sc.T * (g.β * sc.T) ^ k ≤ sc.T ^ 4 * (g.β * sc.T) ^ k :=
          mul_le_mul_of_nonneg_right h4 (pow_nonneg hBetaTPos.le k)
      _ ≤ (g.β * sc.T) ^ (r + 3) * (g.β * sc.T) ^ k :=
          mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hOneLeT (by omega)).trans (hPowLeBetaTPow _)) (pow_nonneg hBetaTPos.le k)
      _ = (g.β * sc.T) ^ (k + r + 3) := by ring
  have hAvgWeights : ∀ α, ∃ F : w.VanishingWeights scaledSc (q α) (fun m μ => ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep m μ),
      ∀ V, F.Y V = coneSum Finset.univ fun l => (L : ℝ≥0)⁻¹ • (hPointwise11 α l).Y V := by
    intro α
    exact Setup2.exists_weighted_sum w (sc := scaledSc) (Finset.univ : Finset (Fin L)) (N := L) (by simp) hOneLeL2
      (fun l => (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep) (fun _ => (L : ℝ≥0)⁻¹)
      (fun l => (hPointwise11 α l).toRationalApproximantFamily) (inv_pos.2 (pow_pos hTPos r)).le (fun l _ => (hStepProps α l).1)
      (fun l _ => (hPointwise11 α l).supp) (fun _ _ => inv_le_one_of_one_le₀ (by exact_mod_cast hOneLeL2))
      (hAvgSum α) (inv_pos.2 (pow_pos hTPos r))
      (by
        show (L : ℝ) * (sc.T ^ r)⁻¹ + 60 * (L : ℝ) * (sc.T ^ r)⁻¹ / 2 ≤ 60 * (L : ℝ) * (sc.T ^ r)⁻¹
        have : 0 ≤ (L : ℝ) * (sc.T ^ r)⁻¹ := mul_nonneg hLPos.le (inv_nonneg.2 (pow_nonneg hTPos.le r))
        linarith)
      le_rfl (one_le_pow₀ hX1) hLogRatioLeT (hLLeT.trans (by show sc.T ≤ Real.exp sc.T; linarith [Real.add_one_le_exp sc.T])) hScaleLeMax
      (J α).hat (J α).qCondition
  choose F hF using hAvgWeights
  have hSumSpec2 : ∀ α, g.IsBandConstant (fun m μ => ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep m μ) := fun α =>
    bandConstant_weighted_sum Finset.univ (fun _ => (L : ℝ≥0)⁻¹) fun l => (hStepProps α l).2.1
  have hδ : ∀ α m μ, |((a α m μ : ℝ≥0) : ℝ) - ((∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep m μ : ℝ≥0) : ℝ)| ≤ (L : ℝ)⁻¹ := by
    intro α m μ
    have hx0 : (0 : ℝ) ≤ (a α m μ : ℝ) := NNReal.coe_nonneg _
    have hx1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast (J α).le_one m μ
    obtain ⟨h1, h2⟩ := riemann_threshold_sandwich hOneLeL2 hx0 hx1
    rw [Finset.sum_range] at h1 h2
    have hAvgCast : ((∑ l ∈ (Finset.univ : Finset (Fin L)),
        (L : ℝ≥0)⁻¹ * (thresholdRectangle g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).toBoundedStep m μ : ℝ≥0) : ℝ) =
        (L : ℝ)⁻¹ * ∑ l : Fin L, (if (((l : ℕ) : ℝ) + 1) / L < (a α m μ : ℝ) then (1 : ℝ) else 0) := by
      push_cast
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [thresholdRectangle_step_eq (J α).toBoundedStep (hOmegaSpec.tiles α) (hθ l)]
      split_ifs <;> simp
    rw [hAvgCast, abs_sub_le_iff]
    constructor <;> linarith
  have hNKEtaLeS : (sc.n : ℝ) * g.K * g.η ≤ S := by
    have hOneLeZ : (1 : ℝ) ≤ z := by linarith
    have hZPos : (0 : ℝ) < z := by linarith
    have hZInvCubeLe : z * (z ^ 3)⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ (pow_pos hZPos 3)).2 (by rw [one_mul]; exact le_self_pow₀ hOneLeZ (by norm_num))
    calc (sc.n : ℝ) * g.K * g.η ≤ z * S * (z ^ 3)⁻¹ :=
          mul_le_mul (mul_le_mul hnz hKS (Nat.cast_nonneg _) hZPos.le) hη g.etaPos.le (mul_nonneg hZPos.le hS0.le)
      _ = S * (z * (z ^ 3)⁻¹) := by ring
      _ ≤ S * 1 := mul_le_mul_of_nonneg_left hZInvCubeLe hS0.le
      _ = S := mul_one S
  have hA : (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 ≤ (S ^ 13)⁻¹ := by
    have hInvLSqLe : ((L : ℝ)⁻¹) ^ 2 ≤ (S ^ 14)⁻¹ := by
      calc ((L : ℝ)⁻¹) ^ 2 ≤ ((S ^ 7)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.2 hLPos.le) (inv_anti₀ (pow_pos hS0 7) hLBound3) 2
        _ = (S ^ 14)⁻¹ := by rw [inv_pow, ← pow_mul]
    calc (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 ≤ S * (S ^ 14)⁻¹ :=
          mul_le_mul hNKEtaLeS hInvLSqLe (sq_nonneg _) hS0.le
      _ = (S ^ 13)⁻¹ := by
          rw [show (S ^ 14 : ℝ) = S * S ^ 13 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hS0.ne', one_mul]
  have hB : 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T ≤ (S ^ 13)⁻¹ := by
    have hSPowLeT : 48000 * S ^ 20 ≤ sc.T := by
      have h3 : (48000 : ℝ) ≤ S ^ 3 := by
        have h' : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        norm_num at h'
        linarith
      calc 48000 * S ^ 20 ≤ S ^ 3 * S ^ 20 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hS0.le _)
        _ = S ^ 23 := by ring
        _ ≤ sc.T := hSPowLeT4 23 (by omega)
    have hTSqLeTPow : sc.T ^ 2 ≤ sc.T ^ r := pow_le_pow_right₀ hOneLeT (by omega)
    have hInvMulCancel : (S ^ 13)⁻¹ * S ^ 13 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hS0.ne')
    have hSn : 0 ≤ (S ^ 13)⁻¹ := inv_nonneg.2 (pow_nonneg hS0.le _)
    rw [show 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T = 24000 * L * sc.T / sc.T ^ r by ring,
      div_le_iff₀ (pow_pos hTPos r)]
    calc 24000 * (L : ℝ) * sc.T ≤ 24000 * (2 * S ^ 7) * sc.T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by norm_num)) hTPos.le
      _ = (S ^ 13)⁻¹ * (48000 * S ^ 20 * sc.T) := by linear_combination (-(48000 * S ^ 7 * sc.T)) * hInvMulCancel
      _ ≤ (S ^ 13)⁻¹ * (sc.T * sc.T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSPowLeT hTPos.le) hSn
      _ = (S ^ 13)⁻¹ * sc.T ^ 2 := by ring
      _ ≤ (S ^ 13)⁻¹ * sc.T ^ r := mul_le_mul_of_nonneg_left hTSqLeTPow hSn
  refine ⟨sc', rfl, rfl, rfl, hTower c₀ (by omega), hTower cOffset (by omega), hPointwise11, fun X hX => ?_⟩
  have hSumEq : w.stackedOutput N J X = w.stackedOutput N approx6 X := by
    simp only [Setup2.stackedOutput, Setup2.combinedApproximant, hJSpec12]
  have hreg := familySum_eq_box_of_decomp w N L F hPointwise11 (L : ℝ≥0)⁻¹ (fun α V => hF α V) X hX
  rw [hSumEq, ← hreg]
  have hDistSqLe : ∀ pairIdx : σ × Fin N, dist ((approx6 pairIdx.1).Y (X pairIdx)) ((F pairIdx.1).Y (X pairIdx)) ^ 2 ≤ 2 * (S ^ 13)⁻¹ := by
    intro pairIdx
    have hNondegX : Uniform2 (X pairIdx) := (nondegenerate_family_iff.mp hX).1 pairIdx
    have h1 := dist_sq_le_energy_diff w (approx6 pairIdx.1) (F pairIdx.1) hNondegX
    have h2 := energy_sq_diff_le (n := sc.n) (measurable_of_bandConstant (hOmegaSpec.tiles pairIdx.1))
      (measurable_of_bandConstant (hSumSpec2 pairIdx.1)) (hOmegaSpec.tiles pairIdx.1) (hSumSpec2 pairIdx.1) (J pairIdx.1).le_one
      (hAvgSum pairIdx.1) (hδ pairIdx.1)
    calc _ ≤ _ := h1
      _ ≤ (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 + 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T :=
          add_le_add h2 le_rfl
      _ ≤ (S ^ 13)⁻¹ + (S ^ 13)⁻¹ := add_le_add hA hB
      _ = 2 * (S ^ 13)⁻¹ := by ring
  have hsq : dist (w.stackedOutput N approx6 X) (w.stackedOutput N F X) ^ 2 ≤ Fintype.card σ * N * (2 * (S ^ 13)⁻¹) := by
    rw [dist_familySum_sq_eq_sum w N approx6 F X hX]
    calc _ ≤ ∑ idx17 : σ × Fin N, 2 * (S ^ 13)⁻¹ := Finset.sum_le_sum fun pairIdx _ => hDistSqLe pairIdx
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hTwoInvLe : 2 * (S ^ 13)⁻¹ ≤ (S ^ 12)⁻¹ := by
    have h2 : 2 * S⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hS0]
      linarith
    calc 2 * (S ^ 13)⁻¹ = (S ^ 12)⁻¹ * (2 * S⁻¹) := by
          rw [show (S ^ 13 : ℝ) = S ^ 12 * S by ring, mul_inv]
          ring
      _ ≤ (S ^ 12)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (pow_nonneg hS0.le _))
      _ = (S ^ 12)⁻¹ := mul_one _
  have hSqrtDivNonneg : 0 ≤ Real.sqrt (Fintype.card σ * N) / S ^ 6 := div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hS0.le _)
  refine (pow_le_pow_iff_left₀ dist_nonneg hSqrtDivNonneg (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
  rw [div_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := hsq
    _ ≤ Fintype.card σ * N * (S ^ 12)⁻¹ := mul_le_mul_of_nonneg_left hTwoInvLe (by positivity)
    _ = _ := by rw [div_eq_mul_inv, ← pow_mul]

end ZetaTheory.FamilySumApprox

end
