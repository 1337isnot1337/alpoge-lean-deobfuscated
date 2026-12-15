/- Reading edition
Over a Galois number field, combines tile profile validity and subspace distance bounds to
find a constant κ ≥ 10 giving combined approximation bounds for truncated tile profiles
under regime hypotheses.
-/

module
public import P.AuxiliaryBounds.R.RegularParameterRegime
public import P.AuxiliaryBounds.G.GaloisSingleLayerStatement
public import P.AuxiliaryBounds.I.IteratedRampDefectBound
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.W.WeightedThresholdHasProperty
public import P.AuxiliaryBounds.F.FieldTowerProfileApproximation
public import P.AuxiliaryBounds.R.RampLeafProfileApproximation
public import P.AuxiliaryBounds.F.FieldRegimeTilingProfileBounds
public import P.AuxiliaryBounds.I.InnerWindowClippedProfileBounds
public import P.AuxiliaryBounds.T.TruncatedTripleSumGaloisEstimate
public import P.AuxiliaryBounds.C.ConjugateCombinedApproximantPath
public import P.AuxiliaryBounds.S.SingleLayerTentProfileTransfer
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.I.InnerOuterLogWindows
public import P.AuxiliaryBounds.R.RegimeParameterConsequencesPart2
public import P.AuxiliaryBounds.T.TilingTowerProfileRegularity
public import P.AuxiliaryBounds.S.SingleLayerAndInnerWindowProfiles
public import P.AuxiliaryBounds.T.TilingProfilesAndDepthRatios
public import P.AuxiliaryBounds.C.CappedTowerProfileEnergyBound
public import P.AuxiliaryBounds.C.CutOutDistanceIntegralBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.RectangleRepresentation ZeroEstimates.ParameterBounds4

section ParamFacts
variable {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA tA : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
private theorem sum_subspace_dist_sq_le (hParams9 : RegimeParams κ ω g Lp m h k Y ℓ S G wd)
    (hT : TilingParams g Lp m (2 ^ h) k wd r iA tA) (hE : AdmissibleLayerIndices g Lp m h ℓ wd iA tA)
    (indexEquiv2 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (P : Nat.Primes) :
    ∑ x : σ, Cone.logDistanceSq2 (P : ℕ) (2 * m)
        (cappedTowerProfile m (2 ^ h) k wd (r (indexEquiv2 x).1) (innerWindow g Lp m ℓ wd)
          (tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt) (indexEquiv2 x).1 (indexEquiv2 x).2)
        ((tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt).truncatedDifferenceProfile (iA (indexEquiv2 x).1)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have key : ∀ x : σ, Cone.logDistanceSq2 (P : ℕ) (2 * m)
        (cappedTowerProfile m (2 ^ h) k wd (r (indexEquiv2 x).1) (innerWindow g Lp m ℓ wd)
          (tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt) (indexEquiv2 x).1 (indexEquiv2 x).2)
        ((tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt).truncatedDifferenceProfile (iA (indexEquiv2 x).1)) ≤
      ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((cappedTowerProfile m (2 ^ h) k wd (r (indexEquiv2 x).1) (innerWindow g Lp m ℓ wd)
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
      · have := cappedTowerProfile_le_one m (2 ^ h) k wd (r α) (innerWindow g Lp m ℓ wd) t α a d μ
        have h1 : ((cappedTowerProfile m (2 ^ h) k wd (r α) (innerWindow g Lp m ℓ wd) t α a d μ : ℝ)) ≤ 1 := by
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
          ((cappedTowerProfile m (2 ^ h) k wd (r (indexEquiv2 x).1) (innerWindow g Lp m ℓ wd)
            (tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt) (indexEquiv2 x).1 (indexEquiv2 x).2 d μ : ℝ) -
            ((tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt).truncatedDifferenceProfile (iA (indexEquiv2 x).1) d μ : ℝ)) ^ 2 / μ :=
        Finset.sum_le_sum fun x _ => key x
    _ = ∑ y : Fin (2 ^ h) × Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((cappedTowerProfile m (2 ^ h) k wd (r y.1) (innerWindow g Lp m ℓ wd)
            (tilingTower hT y.1 y.2 y.1.isLt) y.1 y.2 d μ : ℝ) -
            ((tilingTower hT y.1 y.2 y.1.isLt).truncatedDifferenceProfile (iA y.1) d μ : ℝ)) ^ 2 / μ :=
        Fintype.sum_equiv indexEquiv2 _ _ fun x => rfl
    _ = _ := Fintype.sum_prod_type _
    _ ≤ _ := sum_capped_tower_gap_energy_le hParams9 hT hE

private theorem scaled_leaf_weights_admissible_and_le_one (hT : TilingParams g Lp m (2 ^ h) k wd r iA tA) (α a : Fin (2 ^ h)) :
    IsDecreasingProfile (2 * m) (fun i μ => (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ i / profileHeightBound (blockParam m))).toNNReal) ∧
      ∀ i μ, ((clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ i / profileHeightBound (blockParam m))).toNNReal : ℝ) ≤ 1 := by
  exact ⟨ZeroEstimates.ParameterBounds4.decreasing_clip_weighted_profile hT α a, fun i μ => by exact_mod_cast ZeroEstimates.ParameterBounds4.clip_toNNReal_le_one _ _ _⟩

private theorem left_leaf_weights_admissible_and_le_one (hm : 1 ≤ m) (α : ℕ) :
    IsDecreasingProfile (2 * m) (singleLayerProfile fun ν => (clippedAffineRamp (2 ^ h) α (innerWindow g Lp m ℓ wd ν)).toNNReal) ∧
      ∀ i μ, (singleLayerProfile (fun ν => (clippedAffineRamp (2 ^ h) α (innerWindow g Lp m ℓ wd ν)).toNNReal) i μ : ℝ) ≤ 1 := by
  exact ⟨ZeroEstimates.ParameterBounds4.singleLayerProfile_decreasing (by omega) (ZeroEstimates.ParameterBounds4.measurable_clip_innerWindow g Lp m (2 ^ h) α ℓ wd)
    (fun μ => ZeroEstimates.ParameterBounds4.clip_toNNReal_le_one _ _ _),
    fun i μ => ZeroEstimates.ParameterBounds4.singleLayerProfile_le_one (fun μ => ZeroEstimates.ParameterBounds4.clip_toNNReal_le_one _ _ _) i μ⟩

private theorem term_weights_admissible_and_le_one (hT : TilingParams g Lp m (2 ^ h) k wd r iA tA) (α a : Fin (2 ^ h)) :
    IsDecreasingProfile (2 * m) ((tilingTower hT α a α.isLt).truncatedDifferenceProfile Lp) ∧
      ∀ i μ, (((tilingTower hT α a α.isLt).truncatedDifferenceProfile Lp i μ : ℝ≥0) : ℝ) ≤ 1 := by
  exact ⟨ZeroEstimates.ParameterBounds4.decreasing_tower_profile hT α a, fun i μ => by exact_mod_cast ZeroEstimates.ParameterBounds4.truncatedDifferenceProfile_le_one _ _ _ _⟩

end ParamFacts

theorem exists_kappa_vanishing_weight_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hL : IntervalProfileApproximation L) (hP : DepthOnePlateauApproximation L) (hR : ParameterizedProfileApproximation L) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (g : ExtendedGridPoint) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : InfiniteDepthScaling)
      (iA tA : ℕ → ℕ) (r : ℕ → ℝ) (hT : TilingParams g Lp m (2 ^ h) k wd r iA tA)
      {σ : Type} [Fintype σ] [DecidableEq σ] (indexEquiv2 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : ℕ) [NeZero q],
      w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd → AdmissibleLayerIndices g Lp m h ℓ wd iA tA →
      sc.ω = ω → sc.n = 2 * m → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ tau2 S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      IsAdmissibleModulus κ ω m ℓ S wd (2 * m) q →
      ∀ J : ∀ x, w.VanishingWeights sc β q
          ((tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt).truncatedDifferenceProfile (iA (indexEquiv2 x).1)),
        w.CombinedApproxBound J (S ^ 3) (Fintype.card σ * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨κ₁, hκ₁, H₁⟩ := ZeroEstimates.Field.Quantitative2.threshold_leaves_of_profile_approx L hR
  obtain ⟨κ₂, hκ₂, H₂⟩ := ZeroEstimates.Field.Quantitative2.tower_profile_approx_of_interval L hL
  obtain ⟨κ₃, hKappa, H₃⟩ := ZeroEstimates.Field.Quantitative2.exists_kappa_single_layer_approx L hP
  refine ⟨max κ₁ (max κ₂ κ₃), le_trans hκ₁ (le_max_left _ _), ?_⟩
  intro w ω β g Lp m h k Y ℓ S G wd sc iA tA r hT σ _ _ indexEquiv2 q _ hParams9 hE hω hn hlo hY hRegular hτ he hq J
  have hKappaOneLe : κ₁ ≤ max κ₁ (max κ₂ κ₃) := le_max_left _ _
  have hKappaTwoLe : κ₂ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKappaThreeLe : κ₃ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_right _ _) (le_max_right _ _)
  set κ := max κ₁ (max κ₂ κ₃) with hKappa4
  subst hω
  have hReg := hParams9.1
  have hS : (100 : ℝ) ≤ S := hReg.growth_scale.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hReg.m_ge
  have hFactorBound : (1 : ℝ) ≤ 200 * ℓ := by linarith [hReg.hBaseBound9]
  have hWdPos : 0 < wd := lt_of_lt_of_le (by positivity) (ZeroEstimates.ParameterBounds4.pow_ten_le_width hReg)
  have hTwoPowPos : (0 : ℝ) < 2 ^ h := by positivity
  have hFieldBound := ZeroEstimates.Field.Quantitative2.ParameterBounds4.has_of_tiled_window_profiles (w := w) hParams9 hT indexEquiv2 hq (fun α => ZeroEstimates.Field.Quantitative2.Setup2.Has2.mono'
    (H₁ w sc.ω β g Lp m h k Y q ℓ S G wd (r α) (hParams9.mono hκ₁ hKappaOneLe)
      ⟨by linarith [(hT.hRadiusMem α α.isLt).1], (hT.hRadiusMem α α.isLt).2⟩ (ZeroEstimates.ParameterBounds4.admissibleModulus_mono hReg hKappaOneLe hq))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hFactorBound hKappaOneLe) (by positivity)) le_rfl)
  have hFieldAux := ZeroEstimates.Field.Quantitative2.ParameterBounds4.has_of_tiling_tower_profiles (w := w) hParams9 hT indexEquiv2 hq (fun x => H₂ w sc.ω β g Lp m h k Y q ℓ S G wd
    (tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt) (hParams9.mono hκ₂ hKappaTwoLe)
    (by rw [tower_apply_zero hT]; exact initialLevel_le_two_mul_m hT _ (indexEquiv2 x).2.isLt) (ZeroEstimates.ParameterBounds4.admissibleModulus_mono hReg hKappaTwoLe hq))
  have hlo := ZeroEstimates.Field.Quantitative2.ParameterBounds4.has_innerWindow_clip_profiles (w := w) hParams9 hE indexEquiv2 hq hKappa hKappaThreeLe
    (fun j₁ j₂ h1 h2 h3 h4 h5 => H₃ w sc.ω β g Lp m h k Y q ℓ S G wd j₁ j₂ h1 h2 h3 h4 h5)
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr indexEquiv2, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hSigma := hParams9.size_params_and_prime_power_bound hq hParams9.card_mul_m_mul_sq_le σ
  have hLeS : 2 * (Fintype.card σ : ℝ) ≤ S := by
    rw [hcard]
    have h1 := hReg.hCastBound3
    have h2 : (2 : ℝ) ^ h * 2 ^ h ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) := mul_le_mul h1 h1 hTwoPowPos.le (by positivity)
    have h3 : (m : ℝ) ^ 13 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by omega)
    have h4 : 8 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      have : (8 : ℝ) ≤ m := by linarith [hReg.m_ge]
      calc 8 * (m : ℝ) ^ 12 ≤ m * (m : ℝ) ^ 12 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = (m : ℝ) ^ 13 := by ring
    nlinarith [hReg.hMPowLe3]
  have hOneLeM : 1 ≤ m := by exact_mod_cast hm1
  obtain ⟨hGEstimate, hBLe, hBAux⟩ := ZeroEstimates.ParameterBounds4.growth_budget_bounds hReg
  obtain ⟨he₁, heThreeEq, heAux, heBound, hfin⟩ := ZeroEstimates.ParameterBounds4.error_budget_le_one hReg sc.tPowInvPos.le he
  have hHasAll := ZeroEstimates.Field.Quantitative2.Setup2.Has2.min_one_add_three hParams9.growth_scale hSigma.1 hLeS (fun P hP _ => hSigma.2 P hP)
    (by
      intro i hi P _ x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact (scaled_leaf_weights_admissible_and_le_one hT (indexEquiv2 x).1 (indexEquiv2 x).2).1
      · exact (left_leaf_weights_admissible_and_le_one hOneLeM _).1
      · exact (term_weights_admissible_and_le_one hT (indexEquiv2 x).1 (indexEquiv2 x).2).1)
    (by
      intro P x i μ
      simp only [Pi.add_apply, NNReal.coe_add]
      linarith [(scaled_leaf_weights_admissible_and_le_one hT (indexEquiv2 x).1 (indexEquiv2 x).2).2 i μ, (left_leaf_weights_admissible_and_le_one (g := g) (Lp := Lp) (ℓ := ℓ) (wd := wd) (h := h) hOneLeM
        (2 ^ h - 1 - ((indexEquiv2 x).1 : ℕ))).2 i μ, (term_weights_admissible_and_le_one hT (indexEquiv2 x).1 (indexEquiv2 x).2).2 i μ])
    (by rw [hcard] at *; linarith) (by positivity) (by positivity) (by positivity) he₁ he₁ (by rw [hcard]; exact heThreeEq)
    (by rw [hcard]; linarith) hFieldBound hlo hFieldAux
  rw [hcard] at hHasAll
  have hHasMono := ZeroEstimates.Field.Quantitative2.Setup2.Has2.mono' hHasAll hBLe le_rfl
  have hA : 0 < 2 ^ h := Nat.two_pow_pos h
  have : Nonempty σ := ⟨indexEquiv2.symm (⟨0, hA⟩, ⟨0, hA⟩)⟩
  intro X hX
  rw [← hn] at hHasMono
  have hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T := by
    have h5 : 5 * S ≤ S ^ 3 := by
      have : (5 : ℝ) ≤ S ^ 2 := by nlinarith
      calc 5 * S ≤ S ^ 2 * S := mul_le_mul_of_nonneg_right this (by linarith)
        _ = S ^ 3 := by ring
    linarith
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) hRegular
  have hap := ZeroEstimates.Field.Quantitative2.Setup2.combinedApproximant_pathApprox w (sc := sc) hHasMono J
    (fun P _ x => by rw [hn]; exact isDecreasingProfile_cappedTower hT (indexEquiv2 x).1 (indexEquiv2 x).2)
    (fun P x i μ => cappedTowerProfile_le_one _ _ _ _ _ _ _ _ _ _ _)
    (Real.sqrt_nonneg (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2))
    (fun P _ => by
      rw [Real.sq_sqrt (by positivity), hn]
      exact sum_subspace_dist_sq_le hReg hT hE indexEquiv2 P)
    (z := 2 * m * ℓ) (fun P hP => by
      rw [hn]; push_cast
      have := hReg.hLogPrimeLe2 P hP
      have hTwoMNonneg : (0 : ℝ) ≤ 2 * m := by positivity
      calc 2 * (m : ℝ) * Real.log P ≤ 2 * m * ℓ := mul_le_mul_of_nonneg_left this hTwoMNonneg)
    hτ (by linarith) (le_trans hRegular sc.threshold_le_half) hBAux heBound hN (le_trans (ZeroEstimates.Field.Quantitative2.Setup2.GrowthScale.scale_le_S w hParams9.growth_scale) hST) X hX
  rw [hcard]
  refine ZeroEstimates.Field.Quantitative2.Setup2.PathApproximation.mono w hap le_rfl le_rfl ?_
  rw [Real.sq_sqrt (by positivity), hcard]
  calc Real.sqrt _ ≤ Real.sqrt ((((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2) := Real.sqrt_le_sqrt (by linarith [hfin])
    _ = ((m : ℝ) ^ 2)⁻¹ * Real.sqrt (((2 : ℝ) ^ h) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end ZeroEstimates.Field.Quantitative2
