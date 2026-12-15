/- Reading edition
Defines a bump supported on a logarithmic window, proves measurability, decreasing
structure and a log-measure bound, and uses these to control subspace distance and frame
distances after adding the bump.
-/

module

public import P.Zeta.I.InterpolatedLayerProfiles
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.W.WeightProfileSupportBounds
public import P.Zeta.B.BoundedStepLogarithmicBands
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.S.ShellPointLipschitzEstimates
public import P.ZeroEstimates.T.TwoProfileShearsAndAveraging
public import P.ZeroEstimates.D.DecreasingProfileClosureAndSizeBounds
public import P.ZeroEstimates.L.LogDistanceFromUniformIntervalError
public import P.CoordinateModels.W.WindowStepApproximationOnUnitToPRange

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.SieveParams.averagedWeightProfile.BumpPerturbation
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.SieveParams.averagedWeightProfile

namespace WindowMeasure

theorem is_decreasing_profile_mono5 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile m a) (hmn : m ≤ n) : IsDecreasingProfile n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun k hk => ha.2.2.2 k (hmn.trans hk)⟩

def lowerRangeErrorProfile (h η : ℝ) (r : ℕ) (k₀ : ℤ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if j < r then (shellInterval h η k₀).indicator (fun _ => Real.toNNReal (10 * η)) μ else 0

theorem measurableSet_window (h η : ℝ) (k₀ : ℤ) : MeasurableSet (shellInterval h η k₀) := by
  have : shellInterval h η k₀ = Set.Ioc (h * Real.exp (k₀ * η)) (h * Real.exp (logTwoIndex η * η)) := by
    ext μ; rfl
  rw [this]
  exact measurableSet_Ioc

theorem mollifierBump_decreasing (h η : ℝ) {r n : ℕ} (k₀ : ℤ) (hrn : r ≤ n) : IsDecreasingProfile n (lowerRangeErrorProfile h η r k₀) := by
  refine ⟨fun j => ?_, ⟨Real.toNNReal (10 * η), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold lowerRangeErrorProfile
    split_ifs
    · exact (measurable_const.indicator (measurableSet_window h η k₀))
    · exact measurable_const
  · unfold lowerRangeErrorProfile
    split_ifs
    · exact Set.indicator_le_self' (fun _ _ => by positivity) μ
    · positivity
  · unfold lowerRangeErrorProfile
    by_cases h1 : j + 1 < r
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]; positivity
  · funext μ
    unfold lowerRangeErrorProfile
    rw [if_neg (by omega)]
    rfl

theorem logMeasure_window_le (p : ℕ) [Fact p.Prime] {h η Θ : ℝ} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η)
    (hΘ : Real.exp (-(k₀ * η)) ≤ Θ) (hOneLeTheta3 : 1 ≤ Θ) :
    (logMeasure p).real (shellInterval h η k₀) ≤ Real.log 2 + η + Real.log Θ := by
  set A := h * Real.exp (k₀ * η) with hA
  set B := h * Real.exp (logTwoIndex η * η) with hB
  have hAPos : 0 < A := by positivity
  have hThetaPos : 0 < Θ := lt_of_lt_of_le (Real.exp_pos _) hΘ
  have hLogThetaLower : -(k₀ * η) ≤ Real.log Θ := by
    have := Real.log_le_log (Real.exp_pos _) hΘ
    rwa [Real.log_exp] at this
  have hk : (logTwoIndex η : ℝ) * η < Real.log 2 + η := by
    have h1 : (logTwoIndex η : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    exact h2
  have hsub : shellInterval h η k₀ ⊆ Set.Icc A B := fun μ hμ => ⟨hμ.1.le, hμ.2⟩
  have hfin : logMeasure p (Set.Icc A B) ≠ ⊤ := measure_ne_top _ _
  have hmono : (logMeasure p).real (shellInterval h η k₀) ≤ (logMeasure p).real (Set.Icc A B) :=
    measureReal_mono hsub hfin
  by_cases hAB : A ≤ B
  · have hI := ZeroEstimates.ShavedTentBounds.logMeasure_Icc_le_log_ratio p hAPos hAB
    have hLogDivEq : Real.log (B / A) = (logTwoIndex η : ℝ) * η - k₀ * η := by
      rw [hA, hB, mul_div_mul_left _ _ hh.ne', ← Real.exp_sub, Real.log_exp]
    have hr : (logMeasure p).real (Set.Icc A B) ≤ Real.log (B / A) := by
      have hnn : 0 ≤ Real.log (B / A) := Real.log_nonneg ((one_le_div hAPos).2 hAB)
      rw [measureReal_def]
      calc ((logMeasure p) (Set.Icc A B)).toReal ≤ (ENNReal.ofReal (Real.log (B / A))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
        _ = Real.log (B / A) := ENNReal.toReal_ofReal hnn
    linarith
  · push_neg at hAB
    have hempty : shellInterval h η k₀ = ∅ := by
      ext μ
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hμ
      have := lt_of_lt_of_le hμ.1 hμ.2
      linarith
    rw [hempty, measureReal_empty]
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ Real.log Θ := Real.log_nonneg hOneLeTheta3
    linarith

theorem subspaceDistSq_add_bump_le (p : ℕ) [Fact p.Prime] {n : ℕ} (a : ℕ → ℝ → ℝ≥0) {h η : ℝ} {r : ℕ} {k₀ : ℤ}
    (hη : 0 < η) (hrn : r ≤ n) :
    ZeroEstimates.Cone.logDistanceSq p n (a + lowerRangeErrorProfile h η r k₀) a ≤ r * ((10 * η) ^ 2 * (logMeasure p).real (shellInterval h η k₀)) := by
  unfold ZeroEstimates.Cone.logDistanceSq
  have hCutDiffBound : ∀ m ∈ Finset.range n, AuxiliaryTheory.CoordinateModels.logDistSq p (ZeroEstimates.cut2 p ((a + lowerRangeErrorProfile h η r k₀) m)) (ZeroEstimates.cut2 p (a m)) ≤
      if m < r then (10 * η) ^ 2 * (logMeasure p).real (shellInterval h η k₀) else 0 := by
    intro m _
    set c : ℝ := if m < r then (10 * η) ^ 2 else 0 with hc
    have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> positivity
    have hCoeffDiffSqBound : ∀ μ, (((ZeroEstimates.cut2 p ((a + lowerRangeErrorProfile h η r k₀) m)) μ : ℝ) - (ZeroEstimates.cut2 p (a m)) μ) ^ 2 ≤
        (shellInterval h η k₀).indicator (fun _ => c) μ := by
      intro μ
      by_cases hWindowMeas2 : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p
      · have e1 : ZeroEstimates.cut2 p ((a + lowerRangeErrorProfile h η r k₀) m) μ = a m μ + lowerRangeErrorProfile h η r k₀ m μ := by
          simp [ZeroEstimates.cut2, Set.indicator_apply, hWindowMeas2]
        have e2 : ZeroEstimates.cut2 p (a m) μ = a m μ := by simp [ZeroEstimates.cut2, Set.indicator_apply, hWindowMeas2]
        rw [e1, e2]
        push_cast
        rw [add_sub_cancel_left]
        by_cases hw : μ ∈ shellInterval h η k₀
        · by_cases hm : m < r
          · simp [lowerRangeErrorProfile, hm, hw, Set.indicator_apply, hc, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 10 * η)]
          · simp [lowerRangeErrorProfile, hm, hw, Set.indicator_apply, hc]
        · simp [lowerRangeErrorProfile, hw, Set.indicator_apply]
      · have e1 : ZeroEstimates.cut2 p ((a + lowerRangeErrorProfile h η r k₀) m) μ = 0 := by simp [ZeroEstimates.cut2, Set.indicator_apply, hWindowMeas2]
        have e2 : ZeroEstimates.cut2 p (a m) μ = 0 := by simp [ZeroEstimates.cut2, Set.indicator_apply, hWindowMeas2]
        rw [e1, e2]
        simp only [NNReal.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,   not_false_eq_true, zero_pow]
        exact Set.indicator_nonneg (fun _ _ => hc0) μ
    unfold AuxiliaryTheory.CoordinateModels.logDistSq
    have hint : Integrable (fun μ => (shellInterval h η k₀).indicator (fun _ => c) μ) (logMeasure p) :=
      (integrable_const c).indicator (measurableSet_window h η k₀)
    have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall hCoeffDiffSqBound)
    rw [integral_indicator_const _ (measurableSet_window h η k₀), smul_eq_mul] at hle
    refine hle.trans ?_
    rw [hc]
    split_ifs
    · rw [mul_comm]
    · simp
  calc ∑ m ∈ Finset.range n, AuxiliaryTheory.CoordinateModels.logDistSq p (ZeroEstimates.cut2 p ((a + lowerRangeErrorProfile h η r k₀) m)) (ZeroEstimates.cut2 p (a m)) ≤
        ∑ m ∈ Finset.range n, (if m < r then (10 * η) ^ 2 * (logMeasure p).real (shellInterval h η k₀) else 0) :=
        Finset.sum_le_sum hCutDiffBound
    _ = r * ((10 * η) ^ 2 * (logMeasure p).real (shellInterval h η k₀)) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.range n).filter (fun m => m < r) = Finset.range r := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end WindowMeasure

open WindowMeasure in
theorem frame_dist_le_digitSum : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ, ∀ E : SampleDomain → Unit × Fin (segmentDegree β r + 1) → ZMod ((P : ℕ) ^ sc.n), Uniform2 E →
      dist ((((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹ •
          GradedFlag.nodeFrameSum (w := w) P sc.n (fun _ : Unit => shellAdjustedTable h η β r k₀ i) E (some 0))
        (GradedFlag.nodeFrameSum (w := w) P sc.n (fun _ : Unit => fun l => (extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l).toBoundedStep h η) E
          (some 0)) ≤
        10 * η * Real.sqrt (r * Θ * (segmentDegree β r + 1)) := by
  classical
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc hN hR P _ i E hE
  have hh := hN.h_pos
  have hη := hN.etaPos
  have hβ := hN.betaPos
  have hr1 := hN.one_le_r
  have hEtaSmall3 : η ≤ 1 / 2000 := by have := hN.etaLe; have := hN.beta_le_one_twentieth; linarith
  have hEtaLeOneDivFifty : η ≤ 1 / 50 := by linarith
  have hTwentyLeTheta : 20 ≤ Θ := by
    have h1 : 20 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith [hN.beta_le_one_twentieth]
    linarith [hR.hInvBetaLeTheta]
  have hrn : r ≤ sc.n := hR.r_le
  have hScaledSqrtNonneg : 0 ≤ 10 * η * Real.sqrt (r * Θ * (segmentDegree β r + 1)) := by positivity
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · have h0 : ∀ a : Unit → ProfileFamily (segmentDegree β r), GradedFlag.nodeFrameSum (w := w) P sc.n a E (some 0) = 0 := by
      intro a; unfold GradedFlag.nodeFrameSum; simp only [h7, ↓reduceDIte]
    rw [h0, h0]
    change norm2 _ ≤ _
    rw [MetricCone.normOf_smul]
    have : norm2 (0 : (w.core P).W'.M.F) = 0 := dist_self _
    rw [this, mul_zero]
    exact hScaledSqrtNonneg
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set S := w.sys P h7 with hS
  set Z : SampleDomain → Fin (segmentDegree β r + 1) → ZMod ((P : ℕ) ^ sc.n) := fun o l => E o ((), l) with blockMatrix
  have hNondegZ : Uniform2 Z :=
    Locality.nondegenerate_comp_equiv hE (Equiv.arrowCongr (Equiv.punitProd (Fin (segmentDegree β r + 1))) (Equiv.refl _))
  have hT : ∀ a : ProfileFamily (segmentDegree β r), GradedFlag.nodeFrameSum (w := w) P sc.n (fun _ : Unit => a) E (some 0) =
      nodeShellPoint S sc.n a Z (some 0) := by
    intro a
    unfold GradedFlag.nodeFrameSum
    simp only [h7, ↓reduceDIte]
    simp [coneSum, box_zero, hS, blockMatrix]
  set s : ProfileFamily (segmentDegree β r) := fun l => (extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l).toBoundedStep h η with hs
  set b : ProfileFamily (segmentDegree β r) := fun _ => lowerRangeErrorProfile h η r k₀ with hb
  have hSAdmissible : IsDecreasingTable sc.n s := fun l => is_decreasing_profile_mono5 (ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.bounded_step_band_properties _
    (withinBounds_weightAt_excess hN i (Nat.lt_succ_iff.1 l.isLt)) hh hη hEtaLeOneDivFifty).1 hrn
  have hBAdmissible : IsDecreasingTable sc.n b := fun _ => mollifierBump_decreasing h η k₀ hrn
  have hShiftMem : IsDecreasingTable sc.n (s + b) := fun l => ZeroEstimates.Admissible7.isDecreasingProfile_add (hSAdmissible l) (hBAdmissible l)
  have hρ : (0 : ℝ) < (shiftedLevelCount β r : ℝ) := by
    unfold shiftedLevelCount; exact_mod_cast (by omega : 0 < segmentDegree β r + 2 * r)
  have hProductPos : (0 : ℝ) < scaledHeight2 h * shiftedLevelCount β r := by unfold scaledHeight2; positivity
  set tripleBound : ℝ≥0 := ((3 : ℕ) : ℝ≥0) * segmentScale h β r with hCube2
  have hCardEq8 : (tripleBound : ℝ) = 3 * (scaledHeight2 h * shiftedLevelCount β r) := by
    rw [hCube2, NNReal.coe_mul, segmentScale, Real.coe_toNNReal _ hProductPos.le]; push_cast; ring
  have hCardNe : tripleBound ≠ 0 := by
    intro h0
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h0
    simp only [hCardEq8, NNReal.coe_zero] at this
    linarith
  have hm : shellAdjustedTable h η β r k₀ i = tripleBound • (s + b) := by
    have hTripleProductNonneg : 0 ≤ 3 * scaledHeight2 h * (shiftedLevelCount β r : ℝ) := by nlinarith [hProductPos]
    have hErrNonneg2 : 0 ≤ 30 * scaledHeight2 h * (shiftedLevelCount β r : ℝ) * η := by have := mul_pos hProductPos hη; nlinarith
    have hTenEtaNonneg : 0 ≤ 10 * η := by linarith
    funext l j μ
    apply NNReal.eq
    by_cases hj : j < r <;> by_cases hw : μ ∈ shellInterval h η k₀ <;>
      simp [shellAdjustedTable, hs, hb, lowerRangeErrorProfile, hj, hw, Set.indicator_apply, hCardEq8, max_eq_left hTripleProductNonneg, max_eq_left hErrNonneg2,
        max_eq_left hTenEtaNonneg] <;> first | ring1 | exact Or.inl (by ring) | exact Or.inl trivial
  have hTermAdmissible : IsDecreasingTable sc.n (shellAdjustedTable h η β r k₀ i) := by
    rw [hm]; exact fun l => ZeroEstimates.NumberFieldResults.isDecreasingProfile_smul5 (hShiftMem l) tripleBound
  have hL : tripleBound⁻¹ • nodeShellPoint S sc.n (shellAdjustedTable h η β r k₀ i) Z (some 0) = nodeShellPoint S sc.n (s + b) Z (some 0) := by
    rw [← windowTerm_smul S hTermAdmissible tripleBound⁻¹ hNondegZ, hm, smul_smul, inv_mul_cancel₀ hCardNe, one_smul]
  rw [hT, hT, hL]
  have hd := ZetaTheory.ProjectiveLineShells.RenamingEquivariance.dist_sq_shellPoint_eq S hNondegZ hShiftMem hSAdmissible (some 0)
  have hEtaAux := logMeasure_window_le (P : ℕ) hh hη hR.scaled_bound_le (by linarith)
  have hLogSumLeTheta : Real.log 2 + η + Real.log Θ ≤ Θ := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < Θ)
    have h2 := Real.log_two_lt_d9
    linarith
  have hConeDiffBound : ∀ l, ZeroEstimates.Cone.logDistanceSq (P : ℕ) sc.n ((s + b) l) (s l) ≤ (r : ℝ) * ((10 * η) ^ 2 * Θ) := by
    intro l
    have h1 : ZeroEstimates.Cone.logDistanceSq (P : ℕ) sc.n ((s + b) l) (s l) ≤
        r * ((10 * η) ^ 2 * (logMeasure (P : ℕ)).real (shellInterval h η k₀)) :=
      subspaceDistSq_add_bump_le (P : ℕ) (s l) hη hrn
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hEtaAux.trans hLogSumLeTheta) (sq_nonneg _))
      (Nat.cast_nonneg _)
  have hsum : dist (nodeShellPoint S sc.n (s + b) Z (some 0)) (nodeShellPoint S sc.n s Z (some 0)) ^ 2 ≤
      (10 * η) ^ 2 * (r * Θ * (segmentDegree β r + 1)) := by
    rw [hd]
    calc ∑ l, ZeroEstimates.Cone.logDistanceSq (P : ℕ) sc.n ((s + b) l) (s l) ≤ ∑ _l : Fin (segmentDegree β r + 1), (r : ℝ) * ((10 * η) ^ 2 * Θ) :=
          Finset.sum_le_sum fun l _ => hConeDiffBound l
      _ = (10 * η) ^ 2 * (r * Θ * (segmentDegree β r + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have habs := Real.abs_le_sqrt hsum
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at habs
  exact (le_abs_self _).trans habs

end ZetaTheory.SieveParams.averagedWeightProfile.BumpPerturbation
