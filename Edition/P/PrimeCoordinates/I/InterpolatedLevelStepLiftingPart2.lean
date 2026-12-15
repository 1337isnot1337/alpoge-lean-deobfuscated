/- Reading edition
Combines local approximation bounds and box law lifts at two scales to construct lifts for
the interpolation parameter α − 1/k with explicit error and degree bounds.
-/

module

public import P.PrimeCoordinates.R.RationalLiftsFromBranchInterpolationPart2
public import P.PrimeCoordinates.T.TowerShiftBoundsAlongScalesPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}

theorem approximable_mono {s : Sc} {𝒮 : StructuralData A n C₀ s} {x} {z ε ε' D D' : ℝ}
    (h : HasBoxLawLifts d 𝒮 x z ε D) (hε : ε ≤ ε') (hD : D ≤ D') : HasBoxLawLifts d 𝒮 x z ε' D' := fun L hL => by
  obtain ⟨y, hy, hl⟩ := h L hL
  exact ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩

theorem floor_exp_half_log_bounds {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ halfExpFloor z ∧ z / 2 - 1 ≤ Real.log (halfExpFloor z) ∧ Real.log (halfExpFloor z) ≤ z / 2 := by
  have h1 : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hQ : (1 : ℝ) ≤ halfExpFloor z :=
    by exact_mod_cast Nat.le_floor (by exact_mod_cast h1 : ((1 : ℕ) : ℝ) ≤ _)
  have below : Real.exp (z / 2) < halfExpFloor z + 1 := Nat.lt_floor_add_one _
  have e2 := Real.add_one_le_exp (1 : ℝ)
  refine ⟨by exact_mod_cast hQ, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by linarith), Real.exp_sub, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith
  · exact (Real.log_le_log (one_pos.trans_le hQ) (Nat.floor_le (by linarith))).trans_eq
      (Real.log_exp _)

variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem approximable_of_good_approx : ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) x (y : A.M.F) (L : SampleDomain → ℤ)
    (z ς e ε D : ℝ), (∀ p, Eqv (x p) ∧ Le (x p) (partitionValue (𝒮 p).W)) → s.logSizeBound n C₀ ≤ z →
    BoxLaw s.J z L → IsRat d y (s.t + 1) D → GoodApprox 𝒮 ς e y x L → ς ≤ ε → e + s.invLambdaPow 1 ≤ ε →
    HasBoxLawLifts d 𝒮 x z ε D := by
  filter_upwards [BoxLaw.eventually_sizeParams_of_large_radius n (C₀ := C₀) (by omega), eventually_approx_of_small_change (A := A) (n := n) h₀ 1]
    with s eventually_sizeParams_of_large_radius controlled_approx_of_same_point 𝒮 x y L z ς e ε D hx hz hL hy lift hSigmaLe he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g, (controlled_approx_of_same_point 𝒮 ς e _ x _ L' hx (eventually_sizeParams_of_large_radius z L' hz hL') hg
    (lift.g (fun p => (hx p).1) hL.compare_of_coordinate_dependence g)).mono hSigmaLe he⟩

theorem level_step_approximable_of_local_bounds (C₁ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j : ℕ)
    (α z ς e ε D : ℝ) (L : SampleDomain → ℤ) (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n →
    α ∈ Set.Icc (0 : ℝ) 1 → s.logSizeBound n C₀ ≤ z → BoxLaw s.J z L → IsRat d w (s.lam ^ C₁) D →
    D ≤ 2 * s.J ^ 2 → (ForMostGoodPrimes ς fun p => dist (A.restrictValue p.1 w) ((𝒮 p).shiftIncrement (u p)) ≤ e) →
    (∀ p E, PrimePowerApproximation s E L → dist (stabilizerProj L (u p)) ((𝒮 p).T.interpolated j α E) ≤ s.invLambdaPow 1) →
    ς + s.invLambdaPow 1 ≤ ε → e + 4 * s.invLambdaPow 1 ≤ ε → ε ≤ 1 / 2 →
    HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.interpolated j α) z ε (D + s.lam ^ C') := by
  obtain ⟨C', hC'⟩ := exists_rational_projection_approx (n := n) hA h₀ (C₁ + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_approx_bounded_radius (n := n) hA h₀ 1, approximable_of_good_approx (n := n) hA h₀,
    BoxLaw.eventually_sizeParams_of_large_radius n (C₀ := C₀) (by omega), eventually_invPowers_pos_antitone, eventually_le_lambda 1, eventually_unitIntervalModel, eventually_le_log (n + 1)]
    with s proj clip move eventually_sizeParams_of_large_radius ⟨_, _, tpos, anti⟩ hl joinShiftedUnit ht 𝒮 j α z ς e ε D L w u hj hα hz hL hw hD
      controlled_approx_of_same_point hpr hSigmaLe he hε
  obtain ⟨w', hw', -, red⟩ := proj 𝒮 L w _ D u hL.compare_of_coordinate_dependence hw (pow_le_pow_right₀ hl C₁.le_succ) hD
  have small : s.invLambdaPow (C₁ + 1) ≤ s.invLambdaPow 1 := anti (by omega)
  have lift : GoodApprox 𝒮 (ς + s.invLambdaPow (C₁ + 1)) (e + s.invLambdaPow (C₁ + 1) + s.invLambdaPow 1) w'
      (fun p => (𝒮 p).T.interpolated j α) L := ForMostGoodPrimes.mono (controlled_approx_of_same_point.conj2 red) le_rfl fun p ⟨h₁, h₂⟩ E hE => by
    have h₃ := hpr p E hE
    rw [← (𝒮 p).dist_pushforward] at h₃
    linarith [dist_triangle (A.restrictValue p.1 w') ((𝒮 p).shiftIncrement (stabilizerProj L (u p)))
      ((𝒮 p).shiftIncrement ((𝒮 p).T.interpolated j α E))]
  have one : √(n * dyadicScale s.etaOfScale) ≤ 1 := by
    have hu : s.t⁻¹ * s.t = 1 := inv_mul_cancel₀ (by linarith)
    have : (n : ℝ) * s.t⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_pos.2 (by linarith : 0 < s.t)]
    exact Real.sqrt_le_one.2 ((mul_le_mul_of_nonneg_left joinShiftedUnit.variance_le_two n.cast_nonneg).trans this)
  obtain ⟨y, hy, hClipSpec⟩ := clip 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.growth_geodesic_moments_and_bounds j hj α hα E hE).1,
    (norm_levelStep_le _ hj hα (by linarith [joinShiftedUnit.hLowerLe, joinShiftedUnit.pos]) hE).trans one,
    ((levelStep_symmetric _ hj hα).outputNode E hE).mean2⟩) (eventually_sizeParams_of_large_radius z L hz hL) (by linarith) (by linarith [tpos 1]) hw' lift
  exact move 𝒮 _ y L z _ _ ε _ (fun p => ⟨(levelStep_symmetric _ hj hα).eqv, levelStep_le_partitionElement _ hj hα⟩) hz hL hy hClipSpec
    (by linarith) (by linarith)

set_option maxHeartbeats 400000 in
theorem approximable_level_step_sub_inv (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j k : ℕ),
    j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSizeBound n C₀ ≤ z →
    z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.interpolated j α) (z / 2 + s.logSizeBound n C₀) ε₁ D₁ →
    HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (halfExpFloor z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(dyadicScale s.etaOfScale) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.interpolated j (α - 1 / k)) z
      (ε₁ + ε₂ + 2 * s.etaOfScale * √(dyadicScale s.etaOfScale) / k + s.invLogPow (κ + 5))
      (D₁ + D₂ + s.residueRatio * Real.log (halfExpFloor z) + s.lam ^ C') := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Filter.Eventually.of_forall fun s 𝒮 j k hj => absurd hj j.not_lt_zero⟩
  obtain ⟨C₂, fibre⟩ := exists_rat_split_level_approx hA h₀ C₁ κ
  obtain ⟨C₃, hCThreeSpec⟩ := level_step_approximable_of_local_bounds (n := n) hA h₀ 4
  refine ⟨C₂ + C₃ + 1, ?_⟩
  filter_upwards [fibre, hCThreeSpec, eventually_split_scale_coords n (C₀ := C₀) (by omega), exists_pair_approx_linear_combination n h₀ 1,
    BoxLaw.eventually_sizeParams_of_large_radius n (C₀ := C₀) (by omega), eventually_level_tolerance_bounds hn κ, eventually_unitIntervalModel, eventually_sqrt_variance_bounds, eventually_scaled_variance_bounds, eventually_invPowers_pos_antitone,
    eventually_invLambda_le_invLogPow 16 (κ + 5), eventually_le_log 4, eventually_mul_log_pow_le_lambda 2 κ, eventually_le_lambda 2, eventually_mul_lambda_pow_le_J (2 * C₁) 1, eventually_mul_lambda_pow_le_J 2 C₂, eventually_le_J 4,
    eventually_size_and_log_bounds n (C₀ := C₀) (by omega)]
    with s fibre hCThreeSpec vars loc eventually_sizeParams_of_large_radius ⟨b₁, _, _⟩ joinShiftedUnit hBound20 sl ⟨_, _, hSlotBound6, _⟩ hSlot ht hlt hl hJC hJ2
      hIndexJ hzRange 𝒮 j k hj hk hkBound7 α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' hExistsLift6 hExistsRep hε hDFirst hDSecond
  have hzNonneg : 0 ≤ z := by linarith [hzRange.1]
  obtain ⟨hOneLeQ, -, hQUpper⟩ := floor_exp_half_log_bounds hzNonneg
  have hLogQNonneg : 0 ≤ Real.log (halfExpFloor z) := Real.log_nonneg (by exact_mod_cast hOneLeQ)
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : 1 / (k : ℝ) ≤ 1 / 5 := by gcongr
  have hk₁ : 1 / (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hα₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hk₁.1]⟩
  obtain ⟨l', hl'⟩ := exists_coord_index_outside (2 * ⌊Real.exp (z - Real.log (halfExpFloor z))⌋₊ + 1)
    {centeredCoordIndex (z / 2 + s.logSizeBound n C₀) 0}
  have V := vars z 0 l' hz fun e => hl' (Finset.mem_singleton.2 e.symm)
  dsimp only at V
  obtain ⟨hL, shift, hat⟩ := V
  have hScaleEstimate := centeredCoord_nearly_uniform (J := s.J) (z := z / 2 + s.logSizeBound n C₀) (by linarith) (by linarith) 0
  have sY := centeredCoord_nearly_uniform (J := s.J) (z := z - Real.log (halfExpFloor z)) (by linarith) (by linarith) l'
  obtain ⟨y₁, r₁, l₁⟩ := hExistsLift6 _ hScaleEstimate
  obtain ⟨y₂, r₂, l₂⟩ := hExistsRep _ sY
  generalize centeredCoord (z / 2 + s.logSizeBound n C₀) 0 = X at *
  generalize centeredCoord (z - Real.log (halfExpFloor z)) l' = Y at *
  choose g hg using fun v : Fin k => shift (branchSpace k v) (by
    rw [branchSpace, Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg v.1.cast_nonneg]
    exact (show ((v : ℕ) : ℝ) ≤ k by exact_mod_cast v.2.le).trans (hkBound7.trans hlt))
  choose E' hEPrimeNondegenerate hIndepE0 hFourMulAddLe using hat
  choose E₁ E₂ u₁₂ controlled_approx_of_same_point proj using fun p : PowerOfTwoConstraints C₀ s.J => loc p (𝒮 p).W ((𝒮 p).T.interpolated j (α - 1 / k))
    ((𝒮 p).T.interpolated j (1 / k)) _ _ _ (E' p) (levelStep_symmetric _ hj hα₁) (levelStep_symmetric _ hj hk₁) (levelStep_le_partitionElement _ hj hα₁)
    (levelStep_le_partitionElement _ hj hk₁) hScaleEstimate.compare_of_coordinate_dependence sY.compare_of_coordinate_dependence (eventually_sizeParams_of_large_radius z _ (by linarith) hL) (hEPrimeNondegenerate p) (hIndepE0 p) (hFourMulAddLe p)
  let U : FinitePlace2 d 𝒮 j k α ε₁ ε₂ D₁ D₂ := ⟨X, Y, hScaleEstimate.compare_of_coordinate_dependence, sY.compare_of_coordinate_dependence, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    u₁₂, fun p v => line_pair_approx_of_rename_error (by linarith) (u₁₂ p) (controlled_approx_of_same_point p) (hg v)⟩
  obtain ⟨w, hw, red⟩ := fibre 𝒮 j k (halfExpFloor z) α ε₁ ε₂ D₁ D₂ U hj hk hkBound7 hOneLeQ (by linarith) hα hα'
    hε hDFirst hDSecond
  have hε₀ : ε₁ + ε₂ ≤ 1 / 80 := by
    by_contra h
    nlinarith [hε.trans b₁]
  have hN : 0 ≤ 2 * s.etaOfScale * √(dyadicScale s.etaOfScale) / k := by have := joinShiftedUnit.pos; positivity
  have hInvTLeQuarter : s.t⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hN' : 2 * s.etaOfScale * √(dyadicScale s.etaOfScale) / k ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [joinShiftedUnit.small, joinShiftedUnit.pos, hBound20.2, Real.sqrt_nonneg (dyadicScale s.etaOfScale)]
  have hScaleLeQuarter : s.invLogPow (κ + 5) ≤ 1 / 4 :=
    (pow_le_of_le_one (by positivity) (by linarith) (by omega)).trans hInvTLeQuarter
  have hD : D₁ + D₂ + s.residueRatio * Real.log (halfExpFloor z) + s.lam ^ C₂ ≤ 2 * s.J ^ 2 := by
    have h₁ := mul_le_mul (show s.residueRatio ≤ s.lam from sl.2) (show Real.log (halfExpFloor z) ≤ C₁ * s.J by
      linarith) hLogQNonneg (by linarith)
    rw [pow_one] at hJC
    nlinarith
  change ForMostGoodPrimes _ (fun p => dist (A.restrictValue p.1 w) ((𝒮 p).shiftIncrement ((𝒮 p).T.interpolated j (α - 1 / k)
    (linearCombo (E₁ p) (E₂ p) (halfExpFloor z)) ⊞₂ (𝒮 p).T.interpolated j (1 / k) (E₂ p))) ≤ _) at red
  have hShiftedAlpha := hCThreeSpec 𝒮 j (α - 1 / k) z (ε₁ + ε₂ + 3 * s.invLambdaPow 1)
    (ε₁ + ε₂ + 12 * s.invLambdaPow 1 + 2 * s.etaOfScale * √(dyadicScale s.etaOfScale) / k)
    (ε₁ + ε₂ + 2 * s.etaOfScale * √(dyadicScale s.etaOfScale) / k + s.invLogPow (κ + 5)) _ _ w _ hj hα₁ (by linarith) hL hw hD red
    proj (by linarith only [hSlot, hSlotBound6 1, hN]) (by linarith only [hSlot, hN])
    (by linarith only [hε₀, hN', hScaleLeQuarter])
  exact approximable_mono hShiftedAlpha le_rfl (by linarith [add_powers_le_power_sum_succ hl C₂ C₃])

end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
