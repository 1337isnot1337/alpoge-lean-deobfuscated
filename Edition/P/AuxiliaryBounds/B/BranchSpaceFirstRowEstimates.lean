/- Reading edition
Collects auxiliary estimates for paired cones built from shifted half profiles, including
translation contraction, near fixedness, cutting identities and a square root error
budget, to bound the branch space pairing.
-/

module
public import P.AuxiliaryBounds.F.FrobeniusLiftAndWindowErrorBounds
public import P.AuxiliaryBounds.D.DigitSumTermModelIdentities
public import P.AuxiliaryBounds.A.AveragedPairingConcavityEstimates
public import P.ZeroEstimates.A.AdjustedProfileInterlacingAndGap
public import P.AuxiliaryBounds.C.CutOutOfPairedLayeredSums
public import P.AuxiliaryBounds.S.ShearPairShiftedSteps

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (system : Scheme2 D)

private theorem dist_add_left_le (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  have h := dist_box_eq_of_compatible x y x y'
  simpa using h

private theorem pairedCone_natCast {n : ℕ} (a c : ℕ → ℝ → ℝ≥0) (firstCoord secondCoord : SampleDomain → ZMod (p ^ n)) (s : ZMod p) :
    pairedCone system n a c firstCoord secondCoord (s : OnePoint (ZMod p)) =
      layeredDigitSum system n a (fun o => firstCoord o + (((s.val : ℕ) : ℤ) : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum system n c secondCoord := by
  simp only [Int.cast_natCast]
  rfl

private theorem nearFixed_pairedCone_of_hyp {n : ℕ} {I₀ : Finset CoordSlot} {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} {errorTerm9 ϱ : ℝ}
    (hH : PairConesNearFixed system n I₀ ![firstCoord, secondCoord] errorTerm9 ϱ) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hALeRho : ∀ i μ, (a i μ : ℝ) ≤ ϱ) (hCLeRho : ∀ i μ, (c i μ : ℝ) ≤ ϱ) (s : ZMod p) :
    nearFixed I₀ errorTerm9 (pairedCone system n a c firstCoord secondCoord (s : OnePoint (ZMod p))) := by
  have h := hH a c ha hc hALeRho hCLeRho ((s.val : ℕ) : ℤ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [pairedCone_natCast]
  exact h

private theorem shifted_sub_eq_steps {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : ProfileHypotheses t lam e S k i₀ n om) :
    (fun i μ => shiftedHalfA t lam e om n i μ - e.toNNReal) = rStep t lam e om n ∧
      (fun i μ => shiftedHalfB t lam e om n i μ - e.toNNReal) = sStep t lam e om n := by
  obtain ⟨hu1, hu2, -, -⟩ := second_profiles_decreasing h
  obtain ⟨-, -, hx1, hx2⟩ := first_profiles_decreasing h
  have he : (e.toNNReal : ℝ) = e := Real.coe_toNNReal _ h.tPowInvPos.le
  refine ⟨funext fun i => funext fun μ => ?_, funext fun i => funext fun μ => ?_⟩
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := int_step_coe_eqs h hμ i
        obtain ⟨hcFirst, -, huX, -, -⟩ := hc hi
        have hpp := (ExceptionRate.profile_pos_parts_eq_excesses (profile_hypothesis_holds h hμ) i hi).1
        apply NNReal.eq
        rw [NNReal.coe_sub_def, huX, hcFirst, he, ← hpp]
        simp only [ExceptionRate.exceptionRateNNReal]
        congr 1
        ring
      · have h1 : shiftedHalfA t lam e om n i μ = 0 := by simp [shiftedHalfA, intStep, hμ]
        have h2 : rStep t lam e om n i μ = 0 := by simp [rStep, intStep, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu1.2.2.2 i hi, hx1.2.2.2 i hi]
      simp
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := int_step_coe_eqs h hμ i
        obtain ⟨-, hcSecond, -, hcFourth, -⟩ := hc hi
        have hpp := (ExceptionRate.profile_pos_parts_eq_excesses (profile_hypothesis_holds h hμ) i hi).2
        apply NNReal.eq
        rw [NNReal.coe_sub_def, hcFourth, hcSecond, he, ← hpp]
        simp only [ExceptionRate.exceptionRateNNReal]
        congr 1
        ring
      · have h1 : shiftedHalfB t lam e om n i μ = 0 := by simp [shiftedHalfB, intStep, hμ]
        have h2 : sStep t lam e om n i μ = 0 := by simp [sStep, intStep, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu2.2.2.2 i hi, hx2.2.2.2 i hi]
      simp

private theorem cut_pairedCone_shifted_eq {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : ProfileHypotheses t lam e S k i₀ n om)
    {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} (hCoordPairNondeg : Uniform2 (pair2 firstCoord secondCoord)) (s : OnePoint (ZMod p)) :
    PrimeCoordinates.cut2 W e.toNNReal (pairedCone system n (shiftedHalfA t lam e om n) (shiftedHalfB t lam e om n) firstCoord secondCoord s) =
      pairedCone system n (rStep t lam e om n) (sStep t lam e om n) firstCoord secondCoord s := by
  obtain ⟨hu1, hu2, -, -⟩ := second_profiles_decreasing h
  have hc := cut_out_weighted_sum_pair system hu1 hu2 e.toNNReal (nondegenerate_shear hCoordPairNondeg s).1
  obtain ⟨hX, hY⟩ := shifted_sub_eq_steps h
  rw [hX, hY] at hc
  exact hc

private theorem sqrt_error_budget_le {M x η errorTerm9 : ℝ} (hM : 1 ≤ M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hη : 0 ≤ η)
    (hErrorTermNonneg3 : 0 ≤ errorTerm9) (hxd : errorTerm9 + 2 * η ≤ x) :
    √(200 * M ^ 2 * x) + 9 * errorTerm9 + 6 * η ≤ 100 * M ^ 2 * √x := by
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hs1 : √x ≤ 1 := Real.sqrt_le_one.mpr hx1
  have hss : √x * √x = x := Real.mul_self_sqrt hx0
  have hxs : x ≤ √x := by nlinarith
  have hMNonneg : 0 ≤ M := by linarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hR : √(200 * M ^ 2 * x) ≤ 15 * M * √x := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt hx0]
    nlinarith [sq_nonneg M]
  have h1 : 15 * M * √x ≤ 15 * M ^ 2 * √x := by nlinarith
  have h2 : 9 * errorTerm9 + 6 * η ≤ 9 * (M ^ 2 * √x) := by nlinarith
  nlinarith

theorem branchSpace_le_of_first_row_proportional (hw : StandardWindowConventions) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : ProfileHypotheses t lam e S k i₀ n om) {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} (hCoordPairNondeg : Uniform2 (pair2 firstCoord secondCoord))
    {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η errorTerm9 ϱ : ℝ} (T : CombinedTestEstimate system n firstCoord secondCoord t lam e k om N' ε₁ δ)
    (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t)
    {v : ℤ} (hs : ((v : ZMod p) : OnePoint (ZMod p)) ∉ N') {I₀ : Finset CoordSlot} {L L' : SampleDomain → ℤ}
    (approxData3 : ShearLiftData W n v firstCoord secondCoord I₀ L L' η) (hη : 0 ≤ η) (hErrorTermNonneg3 : 0 ≤ errorTerm9) (hErrorLeOne6 : errorTerm9 + 2 * η + ε₁ ≤ 1)
    (hH : PairConesNearFixed system n I₀ ![firstCoord, secondCoord] errorTerm9 ϱ) (hGammaLe10 : S + n + 2 ≤ ϱ)
    {G : Subgroup RenamingGroup} [Fintype G] (hG : ∀ g ∈ G, rename2 g (restrictTo I₀) = restrictTo I₀) (w : FrobeniusProjectiveFiltration p W.M)
    (hNormBound23 : norm2 (partitionValue W (restrictTo I₀)) + 1 ≤ M)
    (hpr : dist (Lift.subgroupProj G (stabilizerProj (restrictTo I₀) (pairedCone system n (shiftedHalfA t lam e om n) (shiftedHalfB t lam e om n) firstCoord secondCoord
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexElement W I₀))
        (stabilizerProj (restrictTo I₀) (stabilizerProj (restrictTo I₀) (pairedCone system n (shiftedHalfA t lam e om n) (shiftedHalfB t lam e om n) firstCoord secondCoord
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexElement W I₀)) ≤ errorTerm9) :
    (shiftedAveragedPairing I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((layeredDigitSum system n om (fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum system n om secondCoord) ⊞₂ partitionValue W L) +
      shiftedAveragedPairing I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((layeredDigitSum system n om (fun o => firstCoord o + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum system n om secondCoord) ⊞₂
          partitionValue W L')) / 2 ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p ((v : ZMod p) : OnePoint (ZMod p)))
          (t.toNNReal • pairedCone system n (rStep t lam e om n) (sStep t lam e om n) firstCoord secondCoord ((v : ZMod p) : OnePoint (ZMod p))) w -
        t * pairing2 T.β.η w + t * norm2 w * (100 * M ^ 2 * √(errorTerm9 + 2 * η + ε₁)) := by
  have hTCoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith)
  have he0 : (e.toNNReal : ℝ) = e := Real.coe_toNNReal _ h.tPowInvPos.le
  have hε₁ : 0 ≤ ε₁ := le_trans dist_nonneg (T.β.dist_le4 OnePoint.infty)
  have hw0 : 0 ≤ norm2 w := normOf_nonneg w
  have hTNormNonneg : 0 ≤ t * norm2 w := mul_nonneg (by linarith) hw0
  have hEtaLeOne : η ≤ 1 := by linarith
  have hIZeroLeN : i₀ ≤ n := by
    have hInvTwoEPos : (0 : ℝ) < 1 / (2 * e) := one_div_pos.mpr (by linarith [h.tPowInvPos])
    have : (i₀ : ℝ) ≤ n := by linarith [h.hNBound5]
    exact_mod_cast this
  have hom : IsDecreasingProfile n om :=
    ⟨h.toBoundedStep.1, h.toBoundedStep.2.1, h.toBoundedStep.2.2.1, fun m hm => h.toBoundedStep.2.2.2 m (le_trans hIZeroLeN hm)⟩
  have hθ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [he0]
    linarith [h.power_bound]
  have hcast : ((v + p : ℤ) : ZMod p) = (v : ZMod p) := by push_cast; simp
  have hSNLe : S + n ≤ ϱ := by linarith
  have hSNTwoLe : S + n + 2 ≤ ϱ := hGammaLe10
  obtain ⟨hu1, hu2, -, -⟩ := second_profiles_decreasing h
  obtain ⟨-, -, hx1, hx2⟩ := first_profiles_decreasing h
  obtain ⟨hA, hA', hModelThird, hModelFourth⟩ := approxData3.shear_profile_approximation_bounds system hH hw h hSNLe hCoordPairNondeg
  obtain ⟨hB, hB'⟩ := approxData3.split_top_digit_partition_terms system hw hom hCoordPairNondeg
  obtain ⟨hl, hl'⟩ := approxData3.cone_split_eq system hw h hCoordPairNondeg
  obtain ⟨hZ2, hZ'⟩ := approxData3.nondegenerate_top_digit_pairs
  obtain ⟨hN, hN'⟩ := approxData3.norm_term_le_base_add
  have hModelBound := approxData3.mass_sum_le_gram_pairedCone system hw h hCoordPairNondeg hM hn hnp hSM hη
  have hEtaMono : 6 * η * M ^ 2 ≤ 6 * (errorTerm9 + 2 * η) * M ^ 2 := by
    have := sq_nonneg M
    nlinarith
  have hMassIdent : ∀ s' : OnePoint (ZMod p), mass2 p n (pS t lam e om n) + mass2 p n (qStep t lam e om n) -
      6 * (errorTerm9 + 2 * η) * M ^ 2 ≤ pairing2 (partitionValue W (restrictTo I₀)) (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') :=
    fun s' => le_trans (by linarith) (hModelBound s')
  have hPointSpec := relation_of_integer_shift firstCoord secondCoord v
  have hPointProp : IsAdaptedProjectiveBasis firstCoord secondCoord ((v : ZMod p) : OnePoint (ZMod p))
      (fun o => firstCoord o + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o) secondCoord := by
    have := relation_of_integer_shift firstCoord secondCoord (v + p)
    rwa [hcast] at this
  have hNormFirstLe : norm2 (partitionValue W approxData3.residueWithLabel) ≤ M := by linarith
  have hNormSecondLe : norm2 (partitionValue W approxData3.rightTopDigitPair) ≤ M := by linarith
  have hNormBoxLe : norm2 (partitionValue W (restrictTo I₀)) ≤ M := by linarith
  have hBaseNonneg : 0 ≤ errorTerm9 + 2 * η := by linarith
  rw [hB] at hA
  rw [hB'] at hA'
  have r1 := framed_window_comparison_bound system hw h T hδ hM hn hnp hSM ht hBaseNonneg hErrorLeOne6 hs hPointSpec (Z := approxData3.residueWithLabel) hZ2 hG w hA hNormBoxLe hNormFirstLe
    hMassIdent hθ
  have r2 := framed_window_comparison_bound system hw h T hδ hM hn hnp hSM ht hBaseNonneg hErrorLeOne6 hs hPointProp (Z := approxData3.rightTopDigitPair) hZ' hG w hA' hNormBoxLe
    hNormSecondLe hMassIdent hθ
  rw [hl] at r1
  rw [hl'] at r2
  have hPointwiseLe : ∀ (θ : ℝ≥0) (u u' : W.M.F), shiftedAveragedPairing I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u ≤
      shiftedAveragedPairing I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u' + t * norm2 w * dist u u' := by
    intro θ u u'
    have := shiftedAveragedPairing_sub_le_dist (I₀ := I₀) (G := G) (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal)
      (w := w) θ u u'
    rw [hTCoe] at this
    linarith
  have e1 := hPointwiseLe (1 / 2 + e.toNNReal)
    ((layeredDigitSum system n om (fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum system n om secondCoord) ⊞₂ partitionValue W L)
    ((layeredDigitSum system n om (fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum system n om secondCoord) ⊞₂
      partitionValue W (pair2 approxData3.E₁ approxData3.R))
  have d1 := (dist_add_left_le (layeredDigitSum system n om (fun o => firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) ⊞₂
    layeredDigitSum system n om secondCoord) _ _).trans approxData3.controlled_approx_of_same_point
  rw [hB] at e1 d1
  have e2 := hPointwiseLe (1 / 2 + e.toNNReal)
    ((layeredDigitSum system n om (fun o => firstCoord o + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum system n om secondCoord) ⊞₂ partitionValue W L')
    ((layeredDigitSum system n om (fun o => firstCoord o + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o) ⊞₂ layeredDigitSum system n om secondCoord) ⊞₂
      partitionValue W (pair2 (fun o => approxData3.E₁ o + (p : ZMod (p ^ (n + 1))) * approxData3.E₂ o) approxData3.R'))
  have d2 := (dist_add_left_le (layeredDigitSum system n om (fun o => firstCoord o + ((v + p : ℤ) : ZMod (p ^ n)) * secondCoord o) ⊞₂
    layeredDigitSum system n om secondCoord) _ _).trans approxData3.hApproxBound2
  rw [hB'] at e2 d2
  have m := shiftedAveragedPairing_midpoint_le (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hModelThird hModelFourth
    (1 / 2 + e.toNNReal)
  rw [approxData3.mid_lifted_profile_sums system hw h hCoordPairNondeg, hTCoe] at m
  have f := hPointwiseLe (1 / 2 + e.toNNReal)
    (pairedCone system n (shiftedHalfA t lam e om n) (shiftedHalfB t lam e om n) firstCoord secondCoord ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • partitionValue W (fun o => (approxData3.E₁ o, secondCoord o, approxData3.R o, approxData3.R' o)))
    (pairedCone system n (shiftedHalfA t lam e om n) (shiftedHalfB t lam e om n) firstCoord secondCoord ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • partitionValue W (restrictTo I₀))
  have hDistLe : dist (pairedCone system n (shiftedHalfA t lam e om n) (shiftedHalfB t lam e om n) firstCoord secondCoord ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • partitionValue W (fun o => (approxData3.E₁ o, secondCoord o, approxData3.R o, approxData3.R' o)))
      (pairedCone system n (shiftedHalfA t lam e om n) (shiftedHalfB t lam e om n) firstCoord secondCoord ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • partitionValue W (restrictTo I₀)) ≤ η := by
    refine (dist_add_left_le _ _ _).trans ?_
    rw [MetricCone.dist_smul_smul, dist_comm]
    have := approxData3.hAdditionalBound2
    push_cast
    linarith [dist_nonneg (x := partitionValue W (restrictTo I₀)) (y := partitionValue W (fun o => (approxData3.E₁ o, secondCoord o, approxData3.R o, approxData3.R' o)))]
  have hu0 := nearFixed_pairedCone_of_hyp system hH hu1 hu2 (fun i μ => (profiles_le_add h i μ).2.2.2.2.1.trans hSNTwoLe)
    (fun i μ => (profiles_le_add h i μ).2.2.2.2.2.1.trans hSNTwoLe) (v : ZMod p)
  have hx0 := nearFixed_pairedCone_of_hyp system hH hx1 hx2 (fun i μ => (profiles_le_add h i μ).2.2.1.trans hSNTwoLe)
    (fun i μ => (profiles_le_add h i μ).2.2.2.1.trans hSNTwoLe) (v : ZMod p)
  have hf := shiftedAveragedPairing_half_shift_le (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hu0
    e.toNNReal
  rw [hTCoe] at hf
  have hIP : FixedByFiniteCoordStabilizer (pairedCone system n (shiftedHalfA t lam e om n) (shiftedHalfB t lam e om n) firstCoord secondCoord ((v : ZMod p) : OnePoint (ZMod p))) :=
    (SaturatedFiltration.shiftedStep_polar_and_fixed system hu1 hu2 hCoordPairNondeg _).2.fixed_by_finite_coord_stabilizer hCoordPairNondeg.1
  have c := shiftedAveragedPairing_le_localPairing (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hIP hu0
    e.toNNReal (by rw [cut_pairedCone_shifted_eq system h hCoordPairNondeg]; exact hx0) hpr
  rw [cut_pairedCone_shifted_eq system h hCoordPairNondeg, hTCoe] at c
  have hEstimate := sqrt_error_budget_le hM (by linarith : 0 ≤ errorTerm9 + 2 * η + ε₁) hErrorLeOne6 hη hErrorTermNonneg3 (by linarith)
  have key : t * norm2 w * √(200 * M ^ 2 * (errorTerm9 + 2 * η + ε₁)) + 9 * (t * norm2 w * errorTerm9) + 6 * (t * norm2 w * η) ≤
      t * norm2 w * (100 * M ^ 2 * √(errorTerm9 + 2 * η + ε₁)) := by
    calc _ = t * norm2 w * (√(200 * M ^ 2 * (errorTerm9 + 2 * η + ε₁)) + 9 * errorTerm9 + 6 * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hEstimate hTNormNonneg
  have hD1Scaled := mul_le_mul_of_nonneg_left d1 hTNormNonneg
  have hD2Scaled := mul_le_mul_of_nonneg_left d2 hTNormNonneg
  have df' := mul_le_mul_of_nonneg_left hDistLe hTNormNonneg
  linarith

end ZeroEstimates
