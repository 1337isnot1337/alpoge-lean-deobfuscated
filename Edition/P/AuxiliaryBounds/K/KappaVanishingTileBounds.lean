/- Reading edition
Rational version of the tiling argument. Tile profile validity and summed subspace
distance bounds yield κ ≥ 10 with combined approximation bounds for vanishing-weight
families.
-/

module
public import P.AuxiliaryBounds.I.InnerOuterLogWindows
public import P.AuxiliaryBounds.R.RegimeParameterConsequencesPart2
public import P.AuxiliaryBounds.T.TilingTowerProfileRegularity
public import P.AuxiliaryBounds.S.SingleLayerAndInnerWindowProfiles
public import P.AuxiliaryBounds.T.ThresholdLeavesFromProfileApproximation
public import P.AuxiliaryBounds.T.TowerApproximationFromIntervalLayers
public import P.AuxiliaryBounds.T.TilingProfilesAndDepthRatios
public import P.AuxiliaryBounds.C.CappedTowerProfileEnergyBound
public import P.AuxiliaryBounds.C.ColumnSliceProductBoundOverIntegers
public import P.AuxiliaryBounds.T.TruncatedTripleSumEstimate
public import P.AuxiliaryBounds.C.ComponentwiseBoundAssembly
public import P.AuxiliaryBounds.C.CutOutDistanceIntegralBounds
public import P.AuxiliaryBounds.C.CombinedApproximantPathBound
public import P.AuxiliaryBounds.L.LiftPropertyStability
public import P.AuxiliaryBounds.W.WeightedHypothesisTransport
public import P.AuxiliaryBounds.S.SingleLayerTentRescaling
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open ZeroEstimates.RectangleRepresentation ParameterBounds4

section ParamFacts
variable {w : Setup2} {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA tA : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
private theorem sum_subspaceDistSq_le_tile_bound (hParams9 : RegimeParams κ ω g L m h k Y ℓ S G wd)
    (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (hE : AdmissibleLayerIndices g L m h ℓ wd iA tA)
    (indexEquiv2 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (P : Nat.Primes) :
    ∑ x : σ, Cone.logDistanceSq2 (P : ℕ) (2 * m)
        (cappedTowerProfile m (2 ^ h) k wd (r (indexEquiv2 x).1) (innerWindow g L m ℓ wd)
          (tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt) (indexEquiv2 x).1 (indexEquiv2 x).2)
        ((tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt).truncatedDifferenceProfile (iA (indexEquiv2 x).1)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have key : ∀ x : σ, Cone.logDistanceSq2 (P : ℕ) (2 * m)
        (cappedTowerProfile m (2 ^ h) k wd (r (indexEquiv2 x).1) (innerWindow g L m ℓ wd)
          (tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt) (indexEquiv2 x).1 (indexEquiv2 x).2)
        ((tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt).truncatedDifferenceProfile (iA (indexEquiv2 x).1)) ≤
      ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((cappedTowerProfile m (2 ^ h) k wd (r (indexEquiv2 x).1) (innerWindow g L m ℓ wd)
            (tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt) (indexEquiv2 x).1 (indexEquiv2 x).2 d μ : ℝ) -
            ((tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt).truncatedDifferenceProfile (iA (indexEquiv2 x).1) d μ : ℝ)) ^ 2 / μ := by
    intro x
    set α := (indexEquiv2 x).1
    set a := (indexEquiv2 x).2
    set t := tilingTower hT α a α.isLt
    have hst := isDecreasingProfile_cappedTower (ℓ := ℓ) hT α a
    refine subspaceDistSq_le_integral_sum (P : ℕ) (2 * m) (lo := g.β)
      (hi := max (2 * ((m : ℝ) ^ 2 * wd)) (g.β * Real.exp (iA α * g.η))) (C := (iA α : ℝ) + 1)
      g.beta_pos hst.1 ?_ ?_ ?_
    · intro d
      unfold TowerConstants2.truncatedDifferenceProfile
      refine Finset.measurable_sum _ fun i _ => ?_
      split_ifs
      · exact measurable_one.indicator measurableSet_Ioc
      · exact measurable_const
    · intro d μ
      constructor
      · have := cappedTowerProfile_le_one m (2 ^ h) k wd (r α) (innerWindow g L m ℓ wd) t α a d μ
        have h1 : ((cappedTowerProfile m (2 ^ h) k wd (r α) (innerWindow g L m ℓ wd) t α a d μ : ℝ)) ≤ 1 := by
          exact_mod_cast this
        have : (0 : ℝ) ≤ iA α := Nat.cast_nonneg _
        linarith
      · unfold TowerConstants2.truncatedDifferenceProfile
        push_cast
        calc (∑ i ∈ Finset.range (iA α), ((if d < t.tensorPowBinomTerm i then (g.windowBand i).indicator 1 μ else 0 : ℝ≥0) : ℝ))
            ≤ ∑ i ∈ Finset.range (iA α), (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs
              · by_cases hμ : μ ∈ g.windowBand i
                · simp [Set.indicator_of_mem hμ]
                · simp [Set.indicator_of_notMem hμ]
              · simp
          _ = iA α := by simp
          _ ≤ iA α + 1 := by linarith
    · intro d μ hNonzero
      rcases hNonzero with hNonzero | hNonzero
      · have hb : ¬ (μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) := fun hμ =>
          hNonzero (cappedTowerProfile_eq_zero_outside hParams9 hT hE α a d hμ)
        push Not at hb
        exact ⟨hb.1.le, le_max_of_le_left hb.2⟩
      · unfold TowerConstants2.truncatedDifferenceProfile at hNonzero
        obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNonzero
        have hi' : i < iA α := Finset.mem_range.mp hi
        split_ifs at hne' with hd
        · have hμ : μ ∈ g.windowBand i := by
            by_contra hμ
            exact hne' (Set.indicator_of_notMem hμ _)
          obtain ⟨h1, h2⟩ := hμ
          have e1 : g.β ≤ g.β * Real.exp (i * g.η) := by
            have : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity [g.eta_pos.le])
            nlinarith [g.beta_pos]
          have e2 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (iA α * g.η) := by
            have : ((i : ℝ) + 1) ≤ iA α := by exact_mod_cast hi'
            gcongr
            · exact g.beta_pos.le
            · exact g.eta_pos.le
          exact ⟨(e1.trans h1.le), le_max_of_le_right (h2.trans e2)⟩
        · exact absurd rfl hne'
  calc _ ≤ ∑ x : σ, ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((cappedTowerProfile m (2 ^ h) k wd (r (indexEquiv2 x).1) (innerWindow g L m ℓ wd)
            (tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt) (indexEquiv2 x).1 (indexEquiv2 x).2 d μ : ℝ) -
            ((tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt).truncatedDifferenceProfile (iA (indexEquiv2 x).1) d μ : ℝ)) ^ 2 / μ :=
        Finset.sum_le_sum fun x _ => key x
    _ = ∑ y : Fin (2 ^ h) × Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((cappedTowerProfile m (2 ^ h) k wd (r y.1) (innerWindow g L m ℓ wd)
            (tilingTower hT y.1 y.2 y.1.isLt) y.1 y.2 d μ : ℝ) -
            ((tilingTower hT y.1 y.2 y.1.isLt).truncatedDifferenceProfile (iA y.1) d μ : ℝ)) ^ 2 / μ :=
        Fintype.sum_equiv indexEquiv2 _ _ fun x => rfl
    _ = _ := Fintype.sum_prod_type _
    _ ≤ _ := sum_capped_tower_gap_energy_le hParams9 hT hE

private theorem leftLeaf_weight_profile_valid (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (α a : Fin (2 ^ h)) :
    IsDecreasingProfile (2 * m) (fun i μ => (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ i / profileHeightBound (blockParam m))).toNNReal) ∧
      ∀ i μ, ((clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ i / profileHeightBound (blockParam m))).toNNReal : ℝ) ≤ 1 := by
  exact ⟨ParameterBounds4.decreasing_clip_weighted_profile hT α a, fun i μ => by exact_mod_cast ParameterBounds4.clip_toNNReal_le_one _ _ _⟩

private theorem leftLeaf_single_profile_valid (hm : 1 ≤ m) (α : ℕ) :
    IsDecreasingProfile (2 * m) (singleLayerProfile fun ν => (clippedAffineRamp (2 ^ h) α (innerWindow g L m ℓ wd ν)).toNNReal) ∧
      ∀ i μ, (singleLayerProfile (fun ν => (clippedAffineRamp (2 ^ h) α (innerWindow g L m ℓ wd ν)).toNNReal) i μ : ℝ) ≤ 1 := by
  exact ⟨ParameterBounds4.singleLayerProfile_decreasing (by omega) (ParameterBounds4.measurable_clip_innerWindow g L m (2 ^ h) α ℓ wd)
    (fun μ => ParameterBounds4.clip_toNNReal_le_one _ _ _),
    fun i μ => ParameterBounds4.singleLayerProfile_le_one (fun μ => ParameterBounds4.clip_toNNReal_le_one _ _ _) i μ⟩

private theorem tile_profile_valid_le_one (hT : TilingParams g L m (2 ^ h) k wd r iA tA) (α a : Fin (2 ^ h)) :
    IsDecreasingProfile (2 * m) ((tilingTower hT α a α.isLt).truncatedDifferenceProfile L) ∧
      ∀ i μ, (((tilingTower hT α a α.isLt).truncatedDifferenceProfile L i μ : ℝ≥0) : ℝ) ≤ 1 := by
  exact ⟨ParameterBounds4.decreasing_tower_profile hT α a, fun i μ => by exact_mod_cast ParameterBounds4.truncatedDifferenceProfile_le_one _ _ _ _⟩

end ParamFacts

theorem exists_kappa_vanishing_weight_bound (hL : IntervalProfileApproximation) (hP : DepthOnePlateauApproximation) (hR : ParameterizedProfileApproximation) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : Setup2) (ω : PrimeWeights2) (g : ExtendedGridPoint) (L m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : InfiniteDepthScaling) (iA tA : ℕ → ℕ)
      (r : ℕ → ℝ) (hT : TilingParams g L m (2 ^ h) k wd r iA tA)
      {σ : Type} [Fintype σ] [DecidableEq σ] (indexEquiv2 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : ℕ) [NeZero q],
      RegimeParams κ ω g L m h k Y ℓ S G wd → AdmissibleLayerIndices g L m h ℓ wd iA tA →
      sc.ω = ω → sc.n = 2 * m → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ tau2 S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      IsAdmissibleModulus κ ω m ℓ S wd (2 * m) q →
      ∀ J : ∀ x, w.VanishingWeights sc q
          ((tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt).truncatedDifferenceProfile (iA (indexEquiv2 x).1)),
        w.CombinedApproxBound J (S ^ 3) (Fintype.card σ * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨κ₁, hκ₁, H₁⟩ := threshold_leaves_of_profile_approx hR
  obtain ⟨κ₂, hκ₂, H₂⟩ := tower_profile_approx_of_interval hL
  obtain ⟨κ₃, hKappaLe2, H₃⟩ := exists_kappa_single_layer_approx hP
  refine ⟨max κ₁ (max κ₂ κ₃), le_trans hκ₁ (le_max_left _ _), ?_⟩
  intro w ω g L m h k Y ℓ S G wd sc iA tA r hT σ _ _ indexEquiv2 q _ hParams9 hE hω hn hlo hY hYAux hτ he hq J
  have hKappaOneLe : κ₁ ≤ max κ₁ (max κ₂ κ₃) := le_max_left _ _
  have hKappaTwoLe : κ₂ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKappaThreeLe : κ₃ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_right _ _) (le_max_right _ _)
  set κ := max κ₁ (max κ₂ κ₃) with hKappa4
  subst hω
  have hS : (100 : ℝ) ≤ S := hParams9.growth_scale.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hParams9.m_ge
  have hOneLeScaledL : (1 : ℝ) ≤ 200 * ℓ := by linarith [hParams9.hBaseBound9]
  have hWdPos : 0 < wd := lt_of_lt_of_le (by positivity) (pow_ten_le_width hParams9)
  have hTwoPowPos : (0 : ℝ) < 2 ^ h := by positivity
  have hPlainA := has_of_tiled_window_profiles (w := w) hParams9 hT indexEquiv2 hq (fun α => Setup2.Has2.mono'
    (H₁ w sc.ω g L m h k Y q ℓ S G wd (r α) (hParams9.mono hκ₁ hKappaOneLe)
      ⟨by linarith [(hT.hRadiusMem α α.isLt).1], (hT.hRadiusMem α α.isLt).2⟩ (admissibleModulus_mono hParams9 hKappaOneLe hq))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeScaledL hKappaOneLe) (by positivity)) le_rfl)
  have hPlainB := has_of_tiling_tower_profiles (w := w) hParams9 hT indexEquiv2 hq (fun x => H₂ w sc.ω g L m h k Y q ℓ S G wd
    (tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt) (hParams9.mono hκ₂ hKappaTwoLe)
    (by rw [tower_apply_zero hT]; exact initialLevel_le_two_mul_m hT _ (indexEquiv2 x).2.isLt) (admissibleModulus_mono hParams9 hKappaTwoLe hq))
  have hlo := has_innerWindow_clip_profiles (w := w) hParams9 hE indexEquiv2 hq hKappaLe2 hKappaThreeLe
    (fun j₁ j₂ h1 h2 h3 h4 h5 => H₃ w sc.ω g L m h k Y q ℓ S G wd j₁ j₂ h1 h2 h3 h4 h5)
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr indexEquiv2, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hSigmaAux := size_params_and_prime_power_bound hParams9 hq σ
  have hLeS : 2 * (Fintype.card σ : ℝ) ≤ S := by
    rw [hcard]
    have h1 := hParams9.hCastBound3
    have h2 : (2 : ℝ) ^ h * 2 ^ h ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) := mul_le_mul h1 h1 hTwoPowPos.le (by positivity)
    have h3 : (m : ℝ) ^ 13 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by omega)
    have h4 : 8 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      have : (8 : ℝ) ≤ m := by linarith [hParams9.m_ge]
      calc 8 * (m : ℝ) ^ 12 ≤ m * (m : ℝ) ^ 12 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = (m : ℝ) ^ 13 := by ring
    nlinarith [hParams9.hMPowLe3]
  have hOneLeM : 1 ≤ m := by exact_mod_cast hm1
  obtain ⟨hGEstimate, hBLe, hBAux⟩ := growth_budget_bounds hParams9
  obtain ⟨he₁, heThreeEq, heAux, heBound, hfin⟩ := error_budget_le_one hParams9 sc.tPowInvPos.le he
  have hPlainMem := Setup2.Has2.combine_three_truncated hParams9.growth_scale hSigmaAux.1 hLeS (fun P hP _ => hSigmaAux.2 P hP)
    (by
      intro i hi P _ x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact (leftLeaf_weight_profile_valid hT (indexEquiv2 x).1 (indexEquiv2 x).2).1
      · exact (leftLeaf_single_profile_valid hOneLeM _).1
      · exact (tile_profile_valid_le_one hT (indexEquiv2 x).1 (indexEquiv2 x).2).1)
    (by
      intro P x i μ
      simp only [Pi.add_apply, NNReal.coe_add]
      linarith [(leftLeaf_weight_profile_valid hT (indexEquiv2 x).1 (indexEquiv2 x).2).2 i μ, (leftLeaf_single_profile_valid (g := g) (L := L) (ℓ := ℓ) (wd := wd) (h := h) hOneLeM
        (2 ^ h - 1 - ((indexEquiv2 x).1 : ℕ))).2 i μ, (tile_profile_valid_le_one hT (indexEquiv2 x).1 (indexEquiv2 x).2).2 i μ])
    (by rw [hcard] at *; linarith) (by positivity) (by positivity) (by positivity) he₁ he₁ (by rw [hcard]; exact heThreeEq)
    (by rw [hcard]; linarith) hPlainA hlo hPlainB
  rw [hcard] at hPlainMem
  have hPlainMono := Setup2.Has2.mono' hPlainMem hBLe le_rfl
  have hA : 0 < 2 ^ h := Nat.two_pow_pos h
  have : Nonempty σ := ⟨indexEquiv2.symm (⟨0, hA⟩, ⟨0, hA⟩)⟩
  intro X hX
  rw [← hn] at hPlainMono
  have hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T := by
    have h5 : 5 * S ≤ S ^ 3 := by
      have : (5 : ℝ) ≤ S ^ 2 := by nlinarith
      calc 5 * S ≤ S ^ 2 * S := mul_le_mul_of_nonneg_right this (by linarith)
        _ = S ^ 3 := by ring
    linarith
  have hap := Setup2.combinedApproximant_pathApprox w (sc := sc) hPlainMono J
    (fun P _ x => by rw [hn]; exact isDecreasingProfile_cappedTower hT (indexEquiv2 x).1 (indexEquiv2 x).2)
    (fun P x i μ => cappedTowerProfile_le_one _ _ _ _ _ _ _ _ _ _ _)
    (Real.sqrt_nonneg (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2))
    (fun P _ => by
      rw [Real.sq_sqrt (by positivity), hn]
      exact sum_subspaceDistSq_le_tile_bound hParams9 hT hE indexEquiv2 P)
    (z := 2 * m * ℓ) (fun P hP => by
      rw [hn]; push_cast
      have := hParams9.hLogPrimeLe2 P hP
      have hTwoMNonneg : (0 : ℝ) ≤ 2 * m := by positivity
      calc 2 * (m : ℝ) * Real.log P ≤ 2 * m * ℓ := mul_le_mul_of_nonneg_left this hTwoMNonneg)
    hτ (by linarith) (le_trans hYAux sc.threshold_le_half) hBAux heBound hN X hX
  rw [hcard]
  refine Setup2.PathApproximation.mono w hap le_rfl le_rfl ?_
  rw [Real.sq_sqrt (by positivity), hcard]
  calc Real.sqrt _ ≤ Real.sqrt ((((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2) := Real.sqrt_le_sqrt (by linarith [hfin])
    _ = ((m : ℝ) ^ 2)⁻¹ * Real.sqrt (((2 : ℝ) ^ h) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end ZeroEstimates
