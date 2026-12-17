/- Reading edition
Verifies measurability, decreasing profile, support, upper bound, and step recurrence
properties for modified rounding excess weights and their companion profile. It assembles
a prime level weight datum whose indicator is supported on the shell interval in the
admissible window, with companion values at most twice the depth. Names to read with
care: `extendedProfile3` and `scaledHeight2` carry meaningless suffixes,
`block_vector_step_le` is the ramp weight recurrence with no block vector, and the
`SieveParams` namespace states no sieve.
-/

module
public import P.Zeta.P.PeakWindowRampProfileDefinitions
public import P.Zeta.W.WeightTableLayerDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ModifiedWeightProfile

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.LayerDecomposition

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

private theorem ceil_log_grid_interval_bounds {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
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

private theorem measurable_to_bounded_step (P : WeightSystem) (h η : ℝ) (j : ℕ) : Measurable (P.toBoundedStep h η j) := by
  unfold WeightSystem.toBoundedStep
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem to_bounded_step_of_pos (P : WeightSystem) {μ : ℝ} (hμ : 0 < μ) (j : ℕ) :
    P.toBoundedStep h η j μ = P j (⌈Real.log (μ / h) / η⌉ - 1) := by
  unfold WeightSystem.toBoundedStep; rw [ite_eq_left hμ]

private theorem to_bounded_step_eq_zero_of_nonpos (P : WeightSystem) {μ : ℝ} (hμ : μ ≤ 0) (j : ℕ) : P.toBoundedStep h η j μ = 0 := by
  unfold WeightSystem.toBoundedStep; rw [ite_eq_right (not_lt.mpr hμ)]

private theorem to_bounded_step_le_of_forall_le (P : WeightSystem) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B) (j : ℕ) (μ : ℝ) :
    P.toBoundedStep h η j μ ≤ B := by
  unfold WeightSystem.toBoundedStep; split_ifs
  · exact hB _ _
  · exact zero_le

private theorem is_decreasing_profile_to_bounded_step (P : WeightSystem) (m : ℕ) (B : ℝ≥0) (hB : ∀ j k, P j k ≤ B)
    (hanti : ∀ j k, P (j + 1) k ≤ P j k) (hz : ∀ j k, m ≤ j → P j k = 0) :
    ZeroEstimates.IsDecreasingProfile m (P.toBoundedStep h η) := by
  refine ⟨measurable_to_bounded_step P h η, ⟨B, to_bounded_step_le_of_forall_le P B hB⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold WeightSystem.toBoundedStep; split_ifs
    · exact hanti _ _
    · exact le_refl _
  · funext μ
    simp only [WeightSystem.toBoundedStep, Pi.zero_apply, hz _ _ hj, ite_self]

private theorem mul_exp_mono (hh : 0 < h) (hη : 0 < η) {x y : ℝ} (hxy : x ≤ y) :
    h * Real.exp (x * η) ≤ h * Real.exp (y * η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hη.le)) hh.le

private theorem mem_exp_window_iff_prefix_bounded (hh : 0 < h) (hη : 0 < η) {μ : ℝ} {k : ℤ}
    (h1 : h * Real.exp (k * η) < μ) (h2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ shellInterval h η k₀ ↔ InLowerRange η k₀ k := by
  unfold shellInterval InLowerRange
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast (by omega : k + 1 ≤ k₀)
      linarith [mul_exp_mono hh hη hk']
    · by_contra hk
      have hk' : (logTwoIndex η : ℝ) ≤ k := by exact_mod_cast (by omega : logTwoIndex η ≤ k)
      linarith [mul_exp_mono hh hη hk']
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · have : (k₀ : ℝ) ≤ k := by exact_mod_cast hA
      linarith [mul_exp_mono hh hη this]
    · have : (k : ℝ) + 1 ≤ logTwoIndex η := by exact_mod_cast (by omega : k + 1 ≤ logTwoIndex η)
      linarith [mul_exp_mono hh hη this]

private theorem rounding_excess_le_one (i j : ℕ) (k : ℤ) : DefectVanishesOn.extendedProfile3 r η k₀ i j k ≤ 1 := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact Real.toNNReal_le_one.mpr (by linarith)

private theorem rounding_excess_eq_zero_of_ge (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    DefectVanishesOn.extendedProfile3 r η k₀ i j k = 0 := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  have h0 : 1 - ((i : ℝ) + j) / r ≤ 0 := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [sub_nonpos, le_div_iff₀ hr']
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  split_ifs <;> first
      | rfl
      | exact Real.toNNReal_eq_zero.mpr h0
      | (exfalso; omega)

private theorem rounding_excess_antitone_step (i j : ℕ) (k : ℤ) :
    DefectVanishesOn.extendedProfile3 r η k₀ i (j + 1) k ≤ DefectVanishesOn.extendedProfile3 r η k₀ i j k := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact Real.toNNReal_le_toNNReal (by push_cast; gcongr; linarith)

private theorem prefix_bounded_of_excess_ne_zero (hN : ParameterSet h η β r k₀) (i j : ℕ) {k : ℤ} (hk : DefectVanishesOn.extendedProfile3 r η k₀ i j k ≠ 0) :
    InLowerRange η k₀ k := by
  have hE : 0 < logTwoIndex η := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hN.etaPos)
  have := hN.hKZeroNonpos
  unfold DefectVanishesOn.extendedProfile3 at hk
  unfold InLowerRange
  split_ifs at hk with h1 h2 <;> first
      | exact absurd rfl hk
      | exact ⟨by omega, h1.2⟩
      | exact ⟨h2.1, by omega⟩

private theorem central_band_index_strict_bounds (hN : ParameterSet h η β r k₀) {k : ℤ} (hk : isPeakWindow h η β k) : 0 < k ∧ k < logTwoIndex η := by
  obtain ⟨h1, h2⟩ := hk
  have hh := hN.h_pos
  have hη := hN.etaPos
  have hβ := hN.beta_le_one_twentieth
  have hBetaPos := hN.betaPos
  unfold scaledHeight2 at h1 h2
  unfold gridRightEndpoint at h2
  have e1 : 0 < (k : ℝ) * η := by
    by_contra hc
    push Not at hc
    have := Real.exp_le_exp.mpr hc
    rw [Real.exp_zero] at this
    nlinarith [mul_le_mul_of_nonneg_left this hh.le]
  have e2 : Real.exp (((k : ℝ) + 1) * η) < 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc hh.le]
  have hSuccMulEtaLtLogTwo : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt two_pos).mpr e2
  have hSuccLtLogTwoDivEta : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr hSuccMulEtaLtLogTwo
  have hSuccLtCeilCast : (k : ℝ) + 1 < (logTwoIndex η : ℝ) := lt_of_lt_of_le hSuccLtLogTwoDivEta (Int.le_ceil _)
  have hSuccLtCeil : k + 1 < logTwoIndex η := by exact_mod_cast hSuccLtCeilCast
  have hCastKPos : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith
  exact ⟨by exact_mod_cast hCastKPos, by omega⟩

private theorem ramp_step_recurrence_le {r x y : ℝ} (hr : 1 ≤ r) (hx : x ≤ 1) (hy : r * y = r * x - 1) :
    max x 0 + r * max y 0 ≤ r * max x 0 := by
  rcases le_or_gt x 0 with h1 | h1 <;> rcases le_or_gt y 0 with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]; simp
  · nlinarith
  · rw [max_eq_left h1.le, max_eq_right h2]; nlinarith
  · rw [max_eq_left h1.le, max_eq_left h2.le]; nlinarith

private theorem block_vector_step_le (hr : 1 ≤ r) (i j : ℕ) (k : ℤ) :
    DefectVanishesOn.shiftedRampWeight r i j k + (r : ℝ≥0) * DefectVanishesOn.shiftedRampWeight r i (j + 1) k ≤ (r : ℝ≥0) * DefectVanishesOn.shiftedRampWeight r i j k := by
  unfold DefectVanishesOn.shiftedRampWeight
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Real.coe_toNNReal', Real.coe_toNNReal']
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  refine ramp_step_recurrence_le hr1 (by linarith) ?_
  push_cast
  field_simp
  ring

private theorem modified_weights_le_one (i j : ℕ) (k : ℤ) : modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k ≤ 1 := by
  unfold modifiedWeights
  split_ifs <;> first
      | exact rounding_excess_le_one i j k
      | exact le_refl _
      | exact zero_le

private theorem c_profile_le_two_mul_r (i j : ℕ) (k : ℤ) :
    extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k ≤ 2 * (r : ℝ≥0) := by
  unfold extendedScaledWeights
  split_ifs
  · calc (r : ℝ≥0) * DefectVanishesOn.extendedProfile3 r η k₀ i j k ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (rounding_excess_le_one i j k) zero_le
      _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
  · exact_mod_cast Nat.sub_le (2 * r) j
  · exact zero_le
  · exact zero_le

private theorem modified_weights_eq_zero_of_ge (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k = 0 := by
  unfold modifiedWeights
  split_ifs <;> first
      | rfl
      | exact rounding_excess_eq_zero_of_ge hr i hj k
      | (exfalso; omega)

private theorem c_profile_eq_zero_of_ge (hr : 0 < r) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k = 0 := by
  unfold extendedScaledWeights
  split_ifs <;> first
      | rfl
      | rw [rounding_excess_eq_zero_of_ge hr i hj k, mul_zero]
      | (exfalso; omega)

private theorem modified_weights_antitone_step (i j : ℕ) (k : ℤ) :
    modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) (j + 1) k ≤ modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k := by
  unfold modifiedWeights
  split_ifs <;> first
      | exact rounding_excess_antitone_step i j k
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)

private theorem c_profile_antitone_step (i j : ℕ) (k : ℤ) :
    extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) (j + 1) k ≤ extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k := by
  unfold extendedScaledWeights
  split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (rounding_excess_antitone_step i j k) zero_le
      | exact le_refl _
      | exact zero_le
      | (exfalso; omega)
      | exact_mod_cast (by omega : 2 * r - (j + 1) ≤ 2 * r - j)

private theorem prefix_bounded_of_modified_ne_zero (hN : ParameterSet h η β r k₀) (i j : ℕ) {k : ℤ}
    (hk : modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k ≠ 0) : InLowerRange η k₀ k := by
  unfold modifiedWeights at hk
  split_ifs at hk <;> first
      | exact absurd rfl hk
      | exact prefix_bounded_of_excess_ne_zero hN i j hk
      | assumption

private theorem prefix_bounded_of_c_profile_ne_zero (hN : ParameterSet h η β r k₀) (i j : ℕ) {k : ℤ}
    (hk : extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k ≠ 0) : InLowerRange η k₀ k := by
  unfold extendedScaledWeights at hk
  split_ifs at hk <;> first
      | exact absurd rfl hk
      | exact prefix_bounded_of_excess_ne_zero hN i j (right_ne_zero_of_mul hk)
      | assumption

private theorem modified_add_c_profile_step_le (hN : ParameterSet h η β r k₀) (i j : ℕ) (k : ℤ) :
    modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k + extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) (j + 1) k ≤
      extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i) j k := by
  unfold modifiedWeights extendedScaledWeights
  by_cases hI : isPeakWindow h η β k
  · simp only [ite_eq_left hI]
    obtain ⟨hKPos, hKLtLogTwoIndex⟩ := central_band_index_strict_bounds hN hI
    have e : ∀ m, DefectVanishesOn.extendedProfile3 r η k₀ i m k = DefectVanishesOn.shiftedRampWeight r i m k := fun m => by
      unfold DefectVanishesOn.extendedProfile3; rw [ite_eq_left ⟨hKPos.le, hKLtLogTwoIndex⟩]
    simp only [e]
    exact block_vector_step_le hN.one_le_r i j k
  · simp only [ite_eq_right hI]
    split_ifs <;> first
      | exact le_refl _
      | (exfalso; omega)
      | exact_mod_cast (by omega : 1 + (2 * r - (j + 1)) ≤ 2 * r - j)
      | (rw [add_zero]; exact_mod_cast (by omega : 1 ≤ 2 * r - j))
      | simp

private theorem support_to_bounded_step_admissible (hN : ParameterSet h η β r k₀) {lo : ℝ} {p : ℕ}
    (hLoLe : lo ≤ h * Real.exp (k₀ * η))
    (hShellAdmissible : ∀ μ ∈ shellInterval h η k₀, μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p) (P : WeightSystem)
    (hP : ∀ j k, P j k ≠ 0 → InLowerRange η k₀ k)
    (j : ℕ) (μ : ℝ) (hNonzero : P.toBoundedStep h η j μ ≠ 0) : lo < μ ∧ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p := by
  have hμ : 0 < μ := by
    by_contra hc
    exact hNonzero (to_bounded_step_eq_zero_of_nonpos P (not_lt.mp hc) j)
  rw [to_bounded_step_of_pos P hμ] at hNonzero
  obtain ⟨t1, t2⟩ := ceil_log_grid_interval_bounds hN.h_pos hN.etaPos hμ
  have hw : μ ∈ shellInterval h η k₀ := (mem_exp_window_iff_prefix_bounded hN.h_pos hN.etaPos t1 t2).mpr (hP _ _ hNonzero)
  have hw1 : h * Real.exp (k₀ * η) < μ := hw.1
  exact ⟨lt_of_le_of_lt hLoLe hw1, hShellAdmissible μ hw⟩

theorem exists_modified_weight_datum (hN : ParameterSet h η β r k₀) {p n : ℕ} [Fact p.Prime] {lo : ℝ} (hlo : 2 ≤ lo)
    (hp : 3 * scaledHeight2 h ≤ p * lo) (hrn : r ≤ n) (hLoLe : lo ≤ h * Real.exp (k₀ * η))
    (hShellAdmissible : ∀ μ ∈ shellInterval h η k₀, μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p) (i : ℕ) :
    ∃ L : LayerData p n, (L.a : ℝ) = scaledHeight2 h ∧ L.lo = lo ∧ L.weightDepth = r ∧
      L.b = (modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i)).toBoundedStep h η ∧
      L.c = (extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i)).toBoundedStep h η ∧
      isIndicatorOn L (shellInterval h η k₀) ∧ ∀ j μ, (L.c j μ : ℝ) ≤ 2 * r := by
  have hh := hN.h_pos
  have hη := hN.etaPos
  have hr : 0 < r := hN.one_le_r
  have ha0 : 0 < scaledHeight2 h := by unfold scaledHeight2; positivity
  have hac : (((scaledHeight2 h).toNNReal : ℝ≥0) : ℝ) = scaledHeight2 h := Real.coe_toNNReal _ ha0.le
  refine ⟨{
      a := (scaledHeight2 h).toNNReal
      lo := lo
      weightDepth := r
      b := (modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i)).toBoundedStep h η
      c := (extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i)).toBoundedStep h η
      a_pos := Real.toNNReal_pos.mpr ha0
      twoLeLo := hlo
      threeALePLo := by rw [hac]; exact hp
      rankLeN := hrn
      bBounded := is_decreasing_profile_to_bounded_step _ r 1 (modified_weights_le_one i) (modified_weights_antitone_step i) (fun j k hj => modified_weights_eq_zero_of_ge hr i hj k)
      cBounded := is_decreasing_profile_to_bounded_step _ r (2 * (r : ℝ≥0)) (c_profile_le_two_mul_r i) (c_profile_antitone_step i)
        (fun j k hj => c_profile_eq_zero_of_ge hr i hj k)
      bLeOne := to_bounded_step_le_of_forall_le _ 1 (modified_weights_le_one i)
      bSupport := support_to_bounded_step_admissible hN hLoLe hShellAdmissible _ (prefix_bounded_of_modified_ne_zero hN i)
      cSupport := support_to_bounded_step_admissible hN hLoLe hShellAdmissible _ (prefix_bounded_of_c_profile_ne_zero hN i)
      bAddNextCLe := fun j μ => by
        unfold WeightSystem.toBoundedStep
        split_ifs
        · exact modified_add_c_profile_step_le hN i j _
        · simp }, hac, rfl, rfl, rfl, rfl, ⟨measurableSet_Ioc, ?_⟩, ?_⟩
  · intro j μ hμ
    dsimp only at hμ ⊢
    simp only [highRange, Set.mem_ofPred_eq, not_le, hac] at hμ
    unfold scaledHeight2 at hμ
    rcases le_or_gt μ 0 with hμ0 | hμ0
    · rw [to_bounded_step_eq_zero_of_nonpos _ hμ0]
      have hMuNotMem : μ ∉ shellInterval h η k₀ := fun hw => by
        have hw1 : h * Real.exp (k₀ * η) < μ := hw.1
        linarith [mul_pos hh (Real.exp_pos (k₀ * η))]
      rw [ite_eq_right fun hc => hMuNotMem hc.2]
    · rw [to_bounded_step_of_pos _ hμ0]
      obtain ⟨t1, t2⟩ := ceil_log_grid_interval_bounds hh hη hμ0
      have hnI : ¬ isPeakWindow h η β (⌈Real.log (μ / h) / η⌉ - 1) := fun hI => by
        have hI1 := hI.1
        unfold scaledHeight2 at hI1
        nlinarith [hN.beta_le_one_twentieth]
      have hiff := mem_exp_window_iff_prefix_bounded (k₀ := k₀) hh hη t1 t2
      unfold modifiedWeights
      rw [ite_eq_right hnI]
      by_cases hW : InLowerRange η k₀ (⌈Real.log (μ / h) / η⌉ - 1)
      · rw [ite_eq_left hW]
        by_cases hj : j < r <;> simp [hj, hiff.mpr hW]
      · rw [ite_eq_right hW, ite_eq_right fun hc => hW (hiff.mp hc.2)]
  · intro j μ
    dsimp only
    exact_mod_cast to_bounded_step_le_of_forall_le _ (2 * (r : ℝ≥0)) (c_profile_le_two_mul_r i) j μ

end ZetaTheory.SieveParams.ModifiedWeightProfile
