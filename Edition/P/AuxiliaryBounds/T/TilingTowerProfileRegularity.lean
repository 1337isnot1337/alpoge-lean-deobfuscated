/- Reading edition
Proves monotonicity of the clipping ramp, disjointness of distinct bands, boundedness of
truncated difference profiles and decreasing structure of tower and weighted clip
profiles, then assembles joint bounds.
-/

module
public import P.AuxiliaryBounds.R.RegimeParameterConsequencesPart2
public import P.AuxiliaryBounds.T.ThresholdLeavesFromProfileApproximation
public import P.AuxiliaryBounds.T.TowerApproximationFromIntervalLayers
public import P.AuxiliaryBounds.T.TilingProfilesAndDepthRatios
public import P.AuxiliaryBounds.C.CappedTowerProfileEnergyBound
public import P.AuxiliaryBounds.C.ColumnSliceProductBoundOverIntegers
public import P.AuxiliaryBounds.C.ComponentwiseBoundAssembly
public import P.AuxiliaryBounds.W.WeightedHypothesisTransport
public import P.AuxiliaryBounds.S.SingleLayerTentRescaling
public import P.AuxiliaryBounds.W.WeightedThresholdSumProperties

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
namespace ParameterBounds4
open ZeroEstimates.RectangleRepresentation

section ParamFacts
variable {w : Setup2} {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA tA : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]



theorem regime_basic_bounds (hParams9 : RegimeParams κ ω g L m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hParams9.m_ge
  have hκ := hParams9.hKappaBound10
  have hOneLeEll : (1 : ℝ) ≤ 200 * ℓ := by linarith [hParams9.hBaseBound9]
  have hℓ : ℓ ≤ m := by
    calc ℓ ≤ 200 * ℓ := by linarith [hParams9.hBaseBound9]
      _ ≤ (200 * ℓ) ^ κ := le_self_pow₀ hOneLeEll (by omega)
      _ ≤ m := hParams9.hEllSqBound
  have hSBound : (m : ℝ) ^ 3 ≤ S := (pow_le_pow_right₀ hm (by omega)).trans hParams9.hMPowLe3
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) hSBound
  have hVarPos : (m : ℝ) ^ 3 ≤ wd :=
    hSBound.trans ((le_self_pow₀ hS1 (by norm_num)).trans (pow_ten_le_width hParams9))
  refine ⟨hm, hℓ, hSBound, hVarPos, ?_⟩
  have hA := hParams9.hCastBound3
  have hFactorPos6 : (0 : ℝ) ≤ 2 ^ h := by positivity
  calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := by gcongr
    _ = 4 * (m : ℝ) ^ 12 := by ring
    _ ≤ (m : ℝ) ^ 13 := by
      have : (4 : ℝ) ≤ m := le_trans (by norm_num) hParams9.m_ge
      have h12 : (0 : ℝ) ≤ (m : ℝ) ^ 12 := by positivity
      calc 4 * (m : ℝ) ^ 12 ≤ m * (m : ℝ) ^ 12 := by gcongr
        _ = (m : ℝ) ^ 13 := by ring
    _ ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm (by omega)
    _ ≤ S := hParams9.hMPowLe3

theorem regime_weight_le_G (hParams9 : RegimeParams κ ω g L m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
  obtain ⟨hm, -, -, hVarPos, -⟩ := regime_basic_bounds hParams9
  have hWdPos : 0 ≤ wd := le_trans (by positivity) hVarPos
  have hEllNonneg : 0 ≤ 200 * ℓ := by linarith [hParams9.hBaseBound9]
  have hFactorPos6 : (0 : ℝ) ≤ 2 ^ h := by positivity
  have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 :=
    calc (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 9 := pow_le_pow_right₀ hm (by norm_num)
      _ = ((m : ℝ) ^ 3) ^ 3 := by ring
      _ ≤ wd ^ 3 := by gcongr
  calc ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ
      ≤ (2 * (m : ℝ) ^ 6) ^ 2 * m * (m * wd) * m := by
        gcongr
        · exact hParams9.hCastBound3
        · exact hParams9.hEllSqBound
    _ = 4 * (m : ℝ) ^ 8 * wd * (m : ℝ) ^ 7 := by ring
    _ ≤ 4 * (m : ℝ) ^ 8 * wd * wd ^ 3 := by gcongr
    _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
      have : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
      nlinarith
    _ ≤ G := hParams9.hPowFourLe

theorem hasUniformProfileBounds_of_regime (hParams9 : RegimeParams κ ω g L m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, IsDecreasingProfile (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    HasUniformProfileBounds ω S (2 * m) a := by
  obtain ⟨hm, hℓ, hSBound, -, hSizeAux17⟩ := regime_basic_bounds hParams9
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) hSBound
  refine ⟨fun P hP => ⟨hst P hP, fun x i μ => (hle P x i μ).trans hS1⟩, hc.trans hSizeAux17, fun P hP => ?_⟩
  have hPrimeEstimate := hParams9.hLogPrimeLe2 P hP
  have hLogPNonneg : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  push_cast
  calc 2 * (m : ℝ) * Real.log (P : ℕ) ≤ 2 * m * m := by gcongr; exact hPrimeEstimate.trans hℓ
    _ ≤ (m : ℝ) ^ 3 := by
      have : (2 : ℝ) ≤ m := le_trans (by norm_num) hParams9.m_ge
      have : (0 : ℝ) ≤ m * m := by positivity
      nlinarith
    _ ≤ S := hSBound

theorem leftLeaf_mono (A α : ℕ) {x y : ℝ} (hxy : x ≤ y) : clippedAffineRamp A α x ≤ clippedAffineRamp A α y := by
  unfold clippedAffineRamp
  exact min_le_min le_rfl (max_le_max (by gcongr) le_rfl)

theorem eq_zero_of_min_one_sum_eq_zero {x y z : ℝ≥0} (h : min 1 (x + y + z) = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 : x + y + z = 0 := by
    rcases min_choice (1 : ℝ≥0) (x + y + z) with h' | h'
    · rw [h'] at h; exact absurd h one_ne_zero
    · rwa [h'] at h
  obtain ⟨hxy, hz⟩ := add_eq_zero.mp h1
  obtain ⟨hx, hy⟩ := add_eq_zero.mp hxy
  exact ⟨hx, hy, hz⟩

theorem logScale_nonneg (B₁ : ℕ) : 0 ≤ profileHeightBound B₁ := by
  unfold profileHeightBound
  have : (1 : ℝ) ≤ (rectangleScale B₁ : ℝ) := by unfold rectangleScale; norm_cast; omega
  have := Real.log_nonneg this
  linarith

theorem decreasing_clip_weighted_profile (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (α a : Fin (2 ^ h)) :
    IsDecreasingProfile (2 * m) (fun i μ =>
      (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ i / profileHeightBound (blockParam m))).toNNReal) := by
  refine ⟨fun i => ?_, ⟨1, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · have hc : Continuous (clippedAffineRamp (2 ^ h) a) := by
      unfold clippedAffineRamp; fun_prop
    exact (hc.measurable.comp ((weightedThreshold_measurable m k wd (r α) i).div_const _)).real_toNNReal
  · have : clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ i / profileHeightBound (blockParam m)) ≤ 1 := by
      unfold clippedAffineRamp; exact min_le_left _ _
    simpa using this
  · apply Real.toNNReal_le_toNNReal
    apply leftLeaf_mono
    exact div_le_div_of_nonneg_right (weightedThreshold_antitone m k wd (r α) μ (Nat.le_succ i))
      (logScale_nonneg _)
  · funext μ
    have hj := congrFun ((isDecreasingProfile_cappedTower (ℓ := 0) hT α a).2.2.2 i hi) μ
    exact (eq_zero_of_min_one_sum_eq_zero hj).1

theorem has_of_tiled_window_profiles (hParams9 : RegimeParams κ ω g L m h k Y ℓ S G wd)
    (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (indexEquiv2 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : IsAdmissibleModulus κ ω m ℓ S wd (2 * m) q)
    (H : ∀ α : Fin (2 ^ h), w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ i / profileHeightBound (blockParam m))).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹) :
    w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) i μ =>
              (clippedAffineRamp (2 ^ h) (indexEquiv2 x).2 (weightedThresholdSum m k wd (r (indexEquiv2 x).1) μ i / profileHeightBound (blockParam m))).toNNReal)
        (fun _ => q) ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, hVarPos, hSizeAux17⟩ := regime_basic_bounds hParams9
  have hWdPos : 0 ≤ wd := le_trans (by positivity) hVarPos
  have hEllNonneg : 0 ≤ 200 * ℓ := by linarith [hParams9.hBaseBound9]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hSizeFacts := regime_weight_le_G hParams9
  have hB1 : (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    refine le_trans ?_ hSizeFacts
    have : 0 ≤ (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by positivity
    nlinarith
  have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
  have hConstSumEq : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ =
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSumConst : ∑ _a : Fin (2 ^ h), ((m : ℝ) ^ 30)⁻¹ = (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBs : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    rw [hConstSumEq]; refine le_trans (le_of_eq ?_) hSizeFacts; ring
  have he : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hIndexPrimeSpec : ∀ (α : Fin (2 ^ h)) (P : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ),
      (((clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ i / profileHeightBound (blockParam m))).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    intro α P a i μ
    have : clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ i / profileHeightBound (blockParam m)) ≤ 1 := by
      unfold clippedAffineRamp; exact min_le_left _ _
    simpa using this
  have hTwoPowSqLeS : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by rw [hcast]; exact hSizeAux17
  have hPowEstimate := Setup2.Has2.abelianProd (w := w) hParams9.growth_scale (n := 2 * m) (A := 2 ^ h) hTwoPowSqLeS
    (s := fun α (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
      (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ i / profileHeightBound (blockParam m))).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ)
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hB1) hBs (fun _ => he)
    (fun α _ _ a => decreasing_clip_weighted_profile hT α a) hIndexPrimeSpec (size_params_and_prime_power_bound hParams9 hq _).1 H
  have hst : HasUniformProfileBounds ω S (2 * m) (fun (_ : Nat.Primes) (x : Fin (2 ^ h) × Fin (2 ^ h)) i μ =>
      (clippedAffineRamp (2 ^ h) x.1 (weightedThresholdSum m k wd (r x.2) μ i / profileHeightBound (blockParam m))).toNNReal) := by
    refine hasUniformProfileBounds_of_regime hParams9 ?_ (fun _ _ x => decreasing_clip_weighted_profile hT x.2 x.1) (fun P x => hIndexPrimeSpec x.2 P x.1)
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [sq]
  have hEquivAux := HypothesisTransport.has_of_equiv (w := w) ((Equiv.prodComm _ _).trans indexEquiv2.symm) (q := fun _ : σ => q)
    (p := fun _ => q) (fun _ => rfl)
    (a' := fun (_ : Nat.Primes) (x : σ) i μ =>
      (clippedAffineRamp (2 ^ h) (indexEquiv2 x).2 (weightedThresholdSum m k wd (r (indexEquiv2 x).1) μ i / profileHeightBound (blockParam m))).toNNReal)
    hst (fun P _ y => by simp [Equiv.prodComm]) hPowEstimate
  refine Setup2.Has2.mono' hEquivAux ?_ ?_
  · rw [hConstSumEq]
  · rw [hSumConst]

theorem disjoint_bands_of_lt (g : ExtendedGridPoint) {i j : ℕ} (hij : i < j) : Disjoint (g.windowBand i) (g.windowBand j) := by
  unfold ExtendedGridPoint.windowBand
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨h2, -⟩
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (j * g.η) := by
    have := g.beta_pos
    have := g.eta_pos
    gcongr
  linarith

theorem truncatedDifferenceProfile_le_one {L : ℕ} (t : TowerConstants2 g L) (iA d : ℕ) (μ : ℝ) :
    t.truncatedDifferenceProfile iA d μ ≤ 1 := by
  unfold TowerConstants2.truncatedDifferenceProfile
  calc ∑ i ∈ Finset.range iA, (if d < t.tensorPowBinomTerm i then (g.windowBand i).indicator 1 μ else 0)
      ≤ ∑ i ∈ Finset.range iA, (g.windowBand i).indicator (1 : ℝ → ℝ≥0) μ :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ ≤ 1 := by
      by_cases hμ : ∃ i ∈ Finset.range iA, μ ∈ g.windowBand i
      · obtain ⟨i₀, hi₀, hMuMem⟩ := hμ
        have hOtherIndicatorZero : ∀ j ∈ Finset.range iA, j ≠ i₀ → (g.windowBand j).indicator (1 : ℝ → ℝ≥0) μ = 0 := by
          intro j _ hj
          apply Set.indicator_of_notMem
          intro hMuMemOther
          rcases lt_or_gt_of_ne hj with h' | h'
          · exact Set.disjoint_left.mp (disjoint_bands_of_lt g h') hMuMemOther hMuMem
          · exact Set.disjoint_left.mp (disjoint_bands_of_lt g h') hMuMem hMuMemOther
        rw [Finset.sum_eq_single_of_mem i₀ hi₀ hOtherIndicatorZero]
        simp [Set.indicator_of_mem hMuMem]
      · push Not at hμ
        rw [Finset.sum_eq_zero (fun i hi => Set.indicator_of_notMem (hμ i hi) _)]
        exact zero_le_one

theorem decreasing_tower_profile (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (α a : Fin (2 ^ h)) :
    IsDecreasingProfile (2 * m) ((tilingTower hT α a α.isLt).truncatedDifferenceProfile L) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => truncatedDifferenceProfile_le_one _ _ _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold TowerConstants2.truncatedDifferenceProfile
    refine Finset.measurable_sum _ (fun i _ => ?_)
    split_ifs
    · exact measurable_one.indicator (by unfold ExtendedGridPoint.windowBand; exact measurableSet_Ioc)
    · exact measurable_const
  · unfold TowerConstants2.truncatedDifferenceProfile
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : d + 1 < (tilingTower hT α a α.isLt).tensorPowBinomTerm i
    · have h2 : d < (tilingTower hT α a α.isLt).tensorPowBinomTerm i := by omega
      simp [h1, h2]
    · simp [h1]
  · funext μ
    have hj := congrFun ((isDecreasingProfile_cappedTower (ℓ := 0) hT α a).2.2.2 d hd) μ
    exact (eq_zero_of_min_one_sum_eq_zero hj).2.2

theorem has_of_tiling_tower_profiles (hParams9 : RegimeParams κ ω g L m h k Y ℓ S G wd)
    (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (indexEquiv2 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : IsAdmissibleModulus κ ω m ℓ S wd (2 * m) q)
    (H : ∀ x : σ, w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) =>
        (tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt).truncatedDifferenceProfile L) (fun _ => q) (m * wd) ((m : ℝ) ^ 38)⁻¹) :
    w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) =>
        (tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt).truncatedDifferenceProfile L) (fun _ => q)
      (Fintype.card σ * (m * wd) + S ^ 31) (Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, hVarPos, hSizeAux17⟩ := regime_basic_bounds hParams9
  have hWdPos : 0 ≤ wd := le_trans (by positivity) hVarPos
  have hOneLeEll : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ (by linarith [hParams9.hBaseBound9])
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hSizeFacts := regime_weight_le_G hParams9
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr indexEquiv2, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsum : ∑ _x : σ, (m : ℝ) * wd = Fintype.card σ * (m * wd) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSumConst : ∑ _x : σ, ((m : ℝ) ^ 38)⁻¹ = Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBs : ∑ _x : σ, (m : ℝ) * wd ≤ G := by
    rw [hsum, hcard]
    refine le_trans ?_ hSizeFacts
    have h0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) := by positivity
    calc ((2 : ℝ) ^ h) ^ 2 * (m * wd) = ((2 : ℝ) ^ h) ^ 2 * (m * wd) * 1 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) * m * (200 * ℓ) ^ κ := by gcongr
      _ = ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  have hB : (m : ℝ) * wd ≤ G := by
    refine le_trans ?_ hBs
    rw [hsum, hcard]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 := one_le_pow₀ hA1
    have h0 : 0 ≤ (m : ℝ) * wd := by positivity
    nlinarith
  have he : ((m : ℝ) ^ 38)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hσ : (Fintype.card σ : ℝ) ≤ S := hcard ▸ hSizeAux17
  have hsg := Setup2.Has2.of_components2 (w := w) hParams9.growth_scale (n := 2 * m) hσ
    (s := fun x (_ : Nat.Primes) => (tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt).truncatedDifferenceProfile L)
    (q := fun _ => q) (B := fun _ => (m : ℝ) * wd) (e := fun _ => ((m : ℝ) ^ 38)⁻¹)
    (fun _ => hB) hBs (fun _ => he) (fun x _ _ => decreasing_tower_profile hT (indexEquiv2 x).1 (indexEquiv2 x).2)
    (fun x _ d μ => by exact_mod_cast truncatedDifferenceProfile_le_one _ L d μ) (size_params_and_prime_power_bound hParams9 hq σ).1 H
  refine Setup2.Has2.mono' hsg ?_ ?_
  · rw [hsum]
  · rw [hSumConst]

end ParamFacts

end ParameterBounds4
end ZeroEstimates
