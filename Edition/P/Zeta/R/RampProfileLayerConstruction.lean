/- Reading edition
Proves bracketing of μ by ceiling log indices, a Lipschitz estimate of the ramp numerator
in μ, and constructs layer data whose parameters match the base, excess and shell-adjusted
profiles.
-/

module
public import P.Zeta.P.PeakWindowRampProfileDefinitions
public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.M.ModifiedWeightDatumConstruction
public import P.Zeta.M.MajorantProfileRegularityAndBounds
public import P.Zeta.C.CombinedProfilePointwiseMajorant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

open LayerDecomposition

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

private theorem exists_shell_index_bracket {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  have h1 : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) < Real.log (μ / h) / η := by
    push_cast; linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
  have h2 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.le_ceil (Real.log (μ / h) / η)]
  have hMuDivHPos : 0 < μ / h := div_pos hμ hh
  constructor
  · have e : ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η < Real.log (μ / h) := by
      have := mul_lt_mul_of_pos_right h1 hη
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_lt_exp.mpr e
    rw [Real.exp_log hMuDivHPos] at this
    calc h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < h * (μ / h) :=
          mul_lt_mul_of_pos_left this hh
      _ = μ := by field_simp
  · have e : Real.log (μ / h) ≤ (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η := by
      have := mul_le_mul_of_nonneg_right h2 hη.le
      rwa [div_mul_cancel₀ _ hη.ne'] at this
    have := Real.exp_le_exp.mpr e
    rw [Real.exp_log hMuDivHPos] at this
    calc μ = h * (μ / h) := by field_simp
      _ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) :=
          mul_le_mul_of_nonneg_left this hh.le

private theorem measurable_toBoundedStep (P : WeightSystem) (h η : ℝ) (j : ℕ) : Measurable (P.toBoundedStep h η j) := by
  unfold WeightSystem.toBoundedStep
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem abs_max_div_sub_le (X Y D : ℝ) (hD : 0 < D) : |max X 0 / D - max (Y / D) 0| ≤ |X - Y| / D := by
  have e : max X 0 / D = max (X / D) 0 := by rw [← max_div_div_right hD.le, zero_div]
  rw [e]
  calc |max (X / D) 0 - max (Y / D) 0| ≤ |X / D - Y / D| := abs_max_sub_max_le_abs _ _ _
    _ = |X - Y| / D := by rw [← sub_div, abs_div, abs_of_pos hD]

private theorem rampNumerator_lipschitz_in_mu {a b c μ ν R l ρ η : ℝ} (ha : 0 < a) (hR : 0 < R) (hρ : R ≤ ρ) (hLamPos8 : 0 ≤ l)
    (hLLeR : l ≤ R) (hμν : μ ≤ ν) (hν : ν - μ ≤ 2 * η * μ) (hSuppJ : μ ≤ 3 * a) (hη : 0 ≤ η) :
    |(3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * (R / 2 - l)) -
      (3 * a * (c + R * b / 2) + max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) * (R / 2 - l))| /
      (3 * a * ρ) ≤ 10 * η := by
  have hRhoPos : 0 < ρ := lt_of_lt_of_le hR hρ
  set g₁ := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hg₁
  set g₂ := max 0 (6 * min (a * b) ν - 3 * a * b - 2 * ν) with hg₂
  have hm1 : min (a * b) μ ≤ min (a * b) ν := min_le_min_left _ hμν
  have hMinNuLeMinMuAddDiff : min (a * b) ν ≤ min (a * b) μ + (ν - μ) := by
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  have hg : |g₁ - g₂| ≤ 8 * (ν - μ) := by
    rw [hg₁, hg₂, max_comm 0, max_comm 0]
    refine le_trans (abs_max_sub_max_le_abs _ _ _) ?_
    rw [abs_le]
    constructor <;> linarith
  have hl : |R / 2 - l| ≤ R / 2 := by
    rw [abs_le]
    constructor <;> linarith
  rw [div_le_iff₀ (by positivity)]
  have e : (3 * a * (c + R * b / 2) + g₁ * (R / 2 - l)) - (3 * a * (c + R * b / 2) + g₂ * (R / 2 - l)) =
      (g₁ - g₂) * (R / 2 - l) := by ring
  rw [e, abs_mul]
  have h1 : |g₁ - g₂| * |R / 2 - l| ≤ 8 * (ν - μ) * (R / 2) :=
    mul_le_mul hg hl (abs_nonneg _) (by linarith)
  have h2 : 8 * (ν - μ) * (R / 2) ≤ 8 * (2 * η * μ) * (R / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h3 := mul_nonneg (mul_nonneg hη hR.le) (sub_nonneg.mpr hSuppJ)
  have h4 := mul_le_mul_of_nonneg_left hρ (by positivity : (0 : ℝ) ≤ 24 * η * a)
  have h5 := mul_nonneg (mul_nonneg hη ha.le) hRhoPos.le
  nlinarith

theorem abs_highWeight_sub_rampProfile_le (hN : ParameterSet h η β r k₀) {ω : WeightSystem} (hω : ∀ j k, ω j k ≤ 1) (i : Fin (segmentDegree β r + 1)) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ highRange (scaledHeight2 h)) (hμ' : μ ≤ 3 * scaledHeight2 h) :
    |(highWeightTable (segmentDegree β r) (scaledHeight2 h) (ω.toBoundedStep h η) (WeightSystem.toBoundedStep (fun j k => (r : ℝ≥0) * ω j k) h η) i j μ : ℝ) /
        (3 * scaledHeight2 h * shiftedLevelCount β r) - ((rampGridProfile h η β r ω (fun j k => (r : ℝ≥0) * ω j k) i).toBoundedStep h η j μ : ℝ)| ≤ 10 * η := by
  have hh := hN.h_pos
  have hη := hN.etaPos
  have ha : 0 < scaledHeight2 h := by unfold scaledHeight2; positivity
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) (show (0.76 : ℝ) * scaledHeight2 h ≤ μ from hμ)
  obtain ⟨-, t2⟩ := exists_shell_index_bracket hh hη hμ0
  have t1 := (exists_shell_index_bracket hh hη hμ0).1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_r
  have hR : (0 : ℝ) < segmentDegree β r := by
    have hSixtyRDivBetaPos : (0 : ℝ) < 60 * (r : ℝ) / β := div_pos (by linarith) hN.betaPos
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr hSixtyRDivBetaPos)
  have hρ : (segmentDegree β r : ℝ) ≤ shiftedLevelCount β r := by unfold shiftedLevelCount; push_cast; linarith
  have hIndexCastBound : ((i : ℕ) : ℝ) ≤ segmentDegree β r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  have hEtaLeOne : η ≤ 1 := by linarith [hN.etaLe, hN.beta_le_one_twentieth]
  have hExpEtaSubOneLeTwoEta : Real.exp η - 1 ≤ 2 * η := by
    have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; exact hEtaLeOne)
    rw [abs_of_pos hη] at this
    exact le_trans (le_abs_self _) this
  have hν : h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) - μ ≤ 2 * η * μ := by
    have e : h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) =
        h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) * Real.exp η := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [e]
    have m1 := mul_le_mul_of_nonneg_right t1.le (Real.exp_pos η).le
    have hMeasureEq2 := mul_le_mul_of_nonneg_left hExpEtaSubOneLeTwoEta hμ0.le
    nlinarith
  simp only [highWeightTable, Set.indicator_of_mem hμ, WeightSystem.toBoundedStep, if_pos hμ0, rampGridProfile, rampProfileValue, gridRightEndpoint, scaledTentWeight, ProjectiveLineShells.rho2,
    Real.coe_toNNReal']
  exact le_trans (abs_max_div_sub_le _ _ _ (mul_pos (mul_pos (by norm_num) ha) (lt_of_lt_of_le hR hρ)))
    (rampNumerator_lipschitz_in_mu ha hR hρ (Nat.cast_nonneg _) hIndexCastBound t2 hν hμ' hη.le)

def shellAdjustedTable (h η β : ℝ) (r : ℕ) (k₀ : ℤ) (i : ℕ) : ProjectiveLineShells.ProfileFamily (segmentDegree β r) := fun l j μ =>
  Real.toNNReal (3 * scaledHeight2 h * shiftedLevelCount β r) * (extendedSegmentWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) l).toBoundedStep h η j μ +
    (if j < r then (shellInterval h η k₀).indicator (fun _ => Real.toNNReal (30 * scaledHeight2 h * shiftedLevelCount β r * η)) μ else 0)

theorem exists_layer_for_excess (hN : ParameterSet h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * scaledHeight2 h ≤ p * lo) (hrn : r ≤ n) (hLoLe5 : lo ≤ h * Real.exp (k₀ * η))
    (hWindowMeas2 : ∀ μ ∈ shellInterval h η k₀, μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p) (i : ℕ) :
    ∃ L : LayerData p n, (L.a : ℝ) = scaledHeight2 h ∧ L.lo = lo ∧ L.weightDepth = r ∧
      L.b = (modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i)).toBoundedStep h η ∧
      L.c = (extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i)).toBoundedStep h η ∧
      isIndicatorOn L (shellInterval h η k₀) ∧ ProjectiveLineShells.IsDecreasingTable n (shellAdjustedTable h η β r k₀ i) ∧
      (∀ l j μ, μ ∈ highRange L.a → highWeightTable (segmentDegree β r) L.a L.b L.c l j μ ≤ shellAdjustedTable h η β r k₀ i l j μ) ∧
      (∀ l j μ, μ ∉ highRange L.a → shellAdjustedTable h η β r k₀ i l j μ = shellAdjustedTable h η β r k₀ i 0 j μ) ∧
      (∀ j μ, (L.c j μ : ℝ) ≤ 2 * r) ∧
      (∀ j μ, μ ∉ highRange L.a → j < L.weightDepth → L.c 0 μ ≠ 0 →
        3 * L.a * ((2 * r : ℝ) + segmentDegree β r / 2) + μ * segmentDegree β r / 2 ≤ shellAdjustedTable h η β r k₀ i 0 j μ) := by
  obtain ⟨L, ha, hLoSqBound, hD, hb, hc, hLow, hCBound⟩ := ModifiedWeightProfile.exists_modified_weight_datum hN hlo hp hrn hLoLe5 hWindowMeas2 i
  refine ⟨L, ha, hLoSqBound, hD, hb, hc, hLow, ModifiedWeightProfile.majorant_profile_is_decreasing hN hrn i, ?_, ?_, hCBound, ?_⟩
  · intro l j μ hμ
    rw [ha] at hμ
    rw [ha, hb, hc]
    exact ModifiedWeightProfile.combined_profile_le_majorant hN i l j hμ
  · intro l j μ hμ
    rw [ha] at hμ
    exact ModifiedWeightProfile.majorant_eq_zero_index_off_high hN i l j hμ
  · intro j μ hμ hj hc0
    rw [ha] at hμ ⊢
    rw [hc] at hc0
    rw [hD] at hj
    exact ModifiedWeightProfile.affine_le_majorant_off_high hN i j hμ hj hc0

theorem exists_layer_for_step (hN : ParameterSet h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * scaledHeight2 h ≤ p * lo) (hrn : r ≤ n) (hLoLe5 : lo ≤ 6 / 5 * h)
    (hWindowMeas2 : ∀ μ, 6 / 5 * h < μ → μ ≤ 8 / 5 * h → μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p) {ω : WeightSystem}
    (hst : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hω : ∀ j k, ω j k ≤ 1)
    (hr : ∀ j k, r ≤ j → ω j k = 0) (hb : ∀ j k, ¬ DefectVanishesOn.insideCentralWindow η k → ω j k = 0) :
    ∃ L : LayerData p n, (L.a : ℝ) = scaledHeight2 h ∧ L.lo = lo ∧ L.weightDepth = r ∧ L.b = ω.toBoundedStep h η ∧
      L.c = WeightSystem.toBoundedStep (fun j k => (r : ℝ≥0) * ω j k) h η := by
  have hh := hN.h_pos
  have hη := hN.etaPos
  have ha : 0 < scaledHeight2 h := by unfold scaledHeight2; positivity
  have hRRealPos : (0 : ℝ) < r := by exact_mod_cast hN.one_le_r
  have hanti : ∀ j k, ω (j + 1) k ≤ ω j k := by
    intro j k
    by_contra hc
    push_neg at hc
    have hc' : (ω j k : ℝ) < ω (j + 1) k := by exact_mod_cast hc
    have := mul_neg_of_pos_of_neg hRRealPos (sub_neg.mpr hc')
    linarith [hst j k, NNReal.coe_nonneg (ω j k)]
  have hsupp : ∀ P : WeightSystem, (∀ j k, P j k ≠ 0 → ω j k ≠ 0) →
      ∀ j μ, P.toBoundedStep h η j μ ≠ 0 → lo < μ ∧ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p := by
    intro P hP j μ hNonzero
    unfold WeightSystem.toBoundedStep at hNonzero
    split_ifs at hNonzero with hμ
    · obtain ⟨t1, t2⟩ := exists_shell_index_bracket hh hη hμ
      have hib : DefectVanishesOn.insideCentralWindow η (⌈Real.log (μ / h) / η⌉ - 1) := by
        by_contra hnb
        exact hP _ _ hNonzero (hb _ _ hnb)
      obtain ⟨hb1, hb2⟩ := hib
      have m1 := mul_le_mul_of_nonneg_left hb1 hh.le
      have hMeasureEq2 := mul_le_mul_of_nonneg_left hb2 hh.le
      have e1 : 6 / 5 * h < μ := by linarith
      have e2 : μ ≤ 8 / 5 * h := by linarith
      exact ⟨lt_of_le_of_lt hLoLe5 e1, hWindowMeas2 μ e1 e2⟩
    · exact absurd rfl hNonzero
  have hNNRealPos : (0 : ℝ≥0) < ⟨scaledHeight2 h, ha.le⟩ :=
    NNReal.coe_pos.mp (show (0 : ℝ) < ((⟨scaledHeight2 h, ha.le⟩ : ℝ≥0) : ℝ) from ha)
  refine ⟨LayerData.mk ⟨scaledHeight2 h, ha.le⟩ lo r (ω.toBoundedStep h η) (WeightSystem.toBoundedStep (fun j k => (r : ℝ≥0) * ω j k) h η)
      hNNRealPos hlo hp hrn ?_ ?_ ?_ ?_ ?_ ?_, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨measurable_toBoundedStep _ _ _, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold WeightSystem.toBoundedStep
      split_ifs
      exacts [hω _ _, zero_le_one]
    · unfold WeightSystem.toBoundedStep
      split_ifs
      exacts [hanti _ _, le_rfl]
    · funext μ
      unfold WeightSystem.toBoundedStep
      split_ifs
      exacts [hr _ _ hj, rfl]
  · refine ⟨measurable_toBoundedStep _ _ _, ⟨r, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
    · unfold WeightSystem.toBoundedStep
      split_ifs
      exacts [mul_le_of_le_one_right (by positivity) (hω _ _), by positivity]
    · unfold WeightSystem.toBoundedStep
      split_ifs
      exacts [mul_le_mul_of_nonneg_left (hanti _ _) (by positivity), le_rfl]
    · funext μ
      unfold WeightSystem.toBoundedStep
      split_ifs
      · show (r : ℝ≥0) * ω j _ = 0
        rw [hr _ _ hj, mul_zero]
      · rfl
  · intro j μ
    unfold WeightSystem.toBoundedStep
    split_ifs
    exacts [hω _ _, zero_le_one]
  · exact hsupp ω fun j k h => h
  · exact hsupp _ fun j k hNonzero h0 => hNonzero (by rw [h0, mul_zero])
  · intro j μ
    unfold WeightSystem.toBoundedStep
    split_ifs
    · rw [← NNReal.coe_le_coe]
      push_cast
      linarith [hst j (⌈Real.log (μ / h) / η⌉ - 1)]
    · simp

end ZetaTheory.SieveParams
