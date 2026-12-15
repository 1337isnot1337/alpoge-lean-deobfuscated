/- Reading edition
Combines lift estimates for interpolated and generator families at nearby scales to
propagate box-law lift bounds from level j to level j+1, starting from a trivial base
case.
-/

module

public import P.PrimeCoordinates.S.ScaleFilterRationalApproximationGoalsPart2
public import P.PrimeCoordinates.T.TowerShiftBoundsAlongScalesPart2
import P.PrimeCoordinates.L.LevelLiftingIterationBoundsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

def Sc.levelStepCount (s : Sc) (κ : ℕ) : ℕ := ⌈s.t ^ κ⌉₊

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ} (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem approximable_levelStep_sub_inv (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter,
    ∀ (𝒮 : StructuralData A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.logSizeBound n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.interpolated j α) (z / 2 + s.logSizeBound n C₀) ε₁ D₁ →
    HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (halfExpFloor z)) ε₂ D₂ →
    s.levelStepCount κ * (ε₁ + ε₂) ≤ √(dyadicScale s.etaOfScale) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 →
    D₂ ≤ s.J ^ 2 / 2 →
    HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.interpolated j (α - 1 / s.levelStepCount κ)) z
      (ε₁ + ε₂ + 2 * s.etaOfScale * √(dyadicScale s.etaOfScale) / s.levelStepCount κ + s.invLogPow (κ + 5))
      (D₁ + D₂ + s.residueRatio * Real.log (halfExpFloor z) + s.lam ^ C') := by
  obtain ⟨C', hd⟩ := LevelStepLifting.approximable_level_step_sub_inv (n := n) hA h₀ C₁ κ
  refine ⟨C', ?_⟩
  filter_upwards [hd, LevelStepLifting.eventually_ceil_pow_bounds (κ := κ) (by omega)] with s hd ⟨h5, _, h2⟩ 𝒮 j hj
  exact hd 𝒮 j (s.levelStepCount κ) hj h5 h2

omit hA in
theorem approximable_G_near_startRadius {j a c : ℕ} (hj : j ≤ n) (h : HasBoundedInputLifts d n C₀ j (a + 1) c)
    (hA : DegreeEstimates d C) : ∀ᶠ s : Sc in scaleFilter,
    ∀ (𝒮 : StructuralData A n C₀ s) (z : ℝ), s.logSizeBound n C₀ ≤ z → z ≤ 30 * s.logSizeBound n C₀ →
    HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G j) z (s.invLogPow a) (s.lam ^ c) := by
  filter_upwards [h, LevelStepLifting.approximable_of_good_approx (n := n) hA h₀, BoxLaw.eventually_sizeParams_of_large_radius n (C₀ := C₀) (by omega),
    eventually_size_and_log_bounds n (C₀ := C₀) (by omega), eventually_log_power_absorption 2 0 a, eventually_invLambda_le_invLogPow 1 (a + 1), eventually_invPowers_pos_antitone, eventually_le_J 1, eventually_le_log 0]
    with s h tr eventually_sizeParams_of_large_radius ⟨hΔ, _, _⟩ h2 hti ⟨_, anti, _⟩ hIndexJ ht 𝒮 z hz hz'
  have hz₀ : 0 ≤ z := by linarith
  have hb : (1 : ℝ) ≤ s.base_proof n C₀ := (one_le_pow₀ hIndexJ).trans (Nat.le_ceil _)
  have hAtomCount2 : Real.exp z ≤ s.budget n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp (30 * s.logSizeBound n C₀) := Real.exp_le_exp.2 hz'
      _ = Real.exp (s.logSizeBound n C₀) ^ 30 := by rw [← Real.exp_nat_mul]; norm_num
      _ = (s.base_proof n C₀ : ℝ) ^ 30 := by rw [Sc.logSizeBound, Real.exp_log (by linarith)]
      _ ≤ (s.base_proof n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ hb (by unfold ex; omega)
      _ ≤ s.budget n C₀ (ex n j) := by simp only [Sc.budget]; push_cast; linarith
  have hL := centeredCoord_nearly_uniform (J := s.J) (by linarith) hz₀ 0
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (eventually_sizeParams_of_large_radius z _ hz hL) fun ω => (abs_centeredCoord_le_exp hz₀ 0 ω).trans hAtomCount2
  exact tr 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.up_symmetric j hj).eqv, (𝒮 p).T.generator_mono j hj⟩) hz hL hy hl
    (anti (by omega)) (by norm_num at h2 hti; linarith)

theorem graded_approximation_succ (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
    HasBoundedInputLifts d n C₀ (j + 1) a c → HasLinearBoxLiftBound d n C₀ C₁ j a c →
    HasLinearBoxLiftBound d n C₀ C₁ (j + 1) a' C' := by
  refine ⟨a' + 3 + 6, fun c => ?_⟩
  obtain ⟨C₂, hdb⟩ := approximable_levelStep_sub_inv (n := n) hA h₀ C₁ (κ := a' + 3) (by omega)
  obtain ⟨M, hM⟩ := LevelStepLifting.exists_iteration_degree_exponent n h₀ C₁ c C₂
  refine ⟨M + 1, fun hOff2 hAtomCount2 => ?_⟩
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  filter_upwards [hdb, hM, approximable_G_near_startRadius h₀ (a := a' + 3 + 5) hj hOff2 hA, hAtomCount2, LevelStepLifting.eventually_mul_J_le_geometric_growth C₁,
    LevelStepLifting.eventually_ceil_pow_bounds (κ := a' + 3) (by omega), LevelStepLifting.eventually_scaled_iteration_error_le (n := n) (by omega) (a' + 3),
    LevelStepLifting.eventually_total_iteration_error_le a', eventually_size_and_log_bounds n (C₀ := C₀) (by omega), eventually_invPowers_pos_antitone, LevelStepLifting.eventually_scaled_variance_bounds, eventually_scale_pos]
    with s hdb ⟨hM₁, hM₂⟩ base hAtomCount2 hCoordinateDependence ⟨hStepCountGe, hkBound7, hkBound6⟩ hErrSum productConfig ⟨hΔ, _, _⟩ ⟨pos, _⟩ ⟨σ, _⟩
      ⟨ht, hl, _⟩ 𝒮 z hz hzJ
  have hFiveLeStepCount : (5 : ℝ) ≤ (s.levelStepCount (a' + 3) : ℝ) := by unfold Sc.levelStepCount; exact_mod_cast hStepCountGe
  set k : ℝ := ((s.levelStepCount (a' + 3) : ℕ) : ℝ)
  have hLamPowNonneg : 0 ≤ s.lam ^ M := pow_nonneg (by linarith) _
  replace σ : 0 ≤ s.residueRatio := σ
  have hTermNonneg : 0 ≤ s.logSizeBound n C₀ := by linarith
  have hcM : s.lam ^ c ≤ s.lam ^ M := by
    have := mul_nonneg σ (mul_nonneg n.cast_nonneg (show 0 ≤ s.logSizeBound n C₀ + 1 by linarith))
    linarith [pow_nonneg (show 0 ≤ s.lam by linarith) C₂]
  have hCastRLe : ∀ r < ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr.le).trans (Nat.floor_le (by linarith))
  have key := LevelStepLifting.induction_by_halving_with_error (Δ := s.logSizeBound n C₀) (Z := C₁ * s.J) (h := 1 / k)
    (N := ⌊5 * s.t⌋₊) (P := fun r α z => HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.interpolated j α) z
      (LevelStepLifting.lowDigitSum s (a' + 3) k r) (s.residueRatio * (j + 1) * z + (r + 1) * s.lam ^ M))
    (by linarith) (by positivity) (fun r z h₁ h₂ => by
      have e := base 𝒮 z (by linarith) h₂
      simp only [LevelStepLifting.levelStep_one]
      refine LevelStepLifting.approximable_mono e ?_ ?_
      · have := pos (a' + 3 + 6); have := pos (a' + 3 + 5); have : 0 ≤ s.etaOfScale := sq_nonneg _
        exact le_add_of_nonneg_right (by positivity)
      · have : 0 ≤ s.residueRatio * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
        nlinarith [r.cast_nonneg (α := ℝ)]) (fun r hr α z h₁ h₂ hα₁ hα₂ hP => by
      obtain ⟨-, hq₁, hq₂⟩ := LevelStepLifting.floor_exp_half_log_bounds (z := z) (by linarith)
      have hFirstBound := (productConfig k r hkBound7 r.cast_nonneg (hCastRLe r hr)).1
      have e₂ := hAtomCount2 𝒮 (z - Real.log (halfExpFloor z)) (by linarith) (by linarith)
      have D₁ := (hM₂ (j + 1) (z / 2 + s.logSizeBound n C₀) r hjn (by linarith) (by linarith) (hCastRLe r hr)).2
      have D₂ := (hM₂ j (z - Real.log (halfExpFloor z)) 0 (by linarith) (by linarith) (by linarith)
        (by linarith)).2
      have e := hdb 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) hα₂ hP e₂
        (hErrSum k r (by linarith) hkBound6 (hCastRLe r hr)) D₁ (by linarith)
      refine LevelStepLifting.approximable_mono e (le_of_eq (by unfold LevelStepLifting.lowDigitSum; push_cast; ring)) ?_
      have sc := mul_le_mul_of_nonneg_left (LevelStepLifting.halving_cost_le (j := j) (n := n)
        (Δ := s.logSizeBound n C₀) (by positivity) hjn hTermNonneg hq₁ hq₂) σ
      push_cast
      linear_combination sc + hM₁)
  obtain ⟨α, hα₁, hα₂, hfin⟩ := key _ le_rfl z hz hzJ
    (hzJ.trans (hCoordinateDependence.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  have ⟨hFirstBound, fin⟩ := productConfig k _ hkBound7 (Nat.cast_nonneg _) (Nat.floor_le (by linarith))
  intro L hL
  obtain ⟨y, hy, hlift⟩ := hfin L hL
  refine ⟨y, hy.mono le_rfl ?_, ForMostGoodPrimes.mono hlift ?_ fun p H E hE => ?_⟩
  · have := (hM₂ j z _ (by linarith) (by linarith) hzJ (Nat.floor_le (by linarith))).1
    push_cast; linarith
  · linarith [show 0 ≤ (⌊5 * s.t⌋₊ : ℝ) * (1 / k) * √(dyadicScale s.etaOfScale) by positivity]
  refine (dist_triangle _ ((𝒮 p).shiftIncrement ((𝒮 p).T.interpolated j α E)) _).trans ?_
  rw [ImportedHeightTransferSite.dist_pushforward, LevelStepLifting.dist_levelStep_next (𝒮 p).T hj ⟨by linarith, hα₂⟩ hE.1]
  nlinarith [H E hE, Real.sqrt_nonneg (dyadicScale s.etaOfScale)]

theorem graded_approximation_zero (C₁ : ℝ) (a : ℕ) : HasLinearBoxLiftBound d n C₀ C₁ 0 a 0 := by
  filter_upwards [eventually_invPowers_pos_antitone, eventually_le_log 0] with s ⟨hp, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.topPath hA).mono (by linarith) (by simp), ForMostGoodPrimes.of_forall2 (hp a).le fun p E h => ?_⟩
  simpa [normOf_eq_zero.1 ((degree_reduce p.1 0).2.trans normOf_zero), (𝒮 p).T.generator_zero_level E h.1, ImportedHeightTransferSite.pushforward_zero]
    using (hp a).le

end AuxiliaryTheory.PrimeCoordinates
