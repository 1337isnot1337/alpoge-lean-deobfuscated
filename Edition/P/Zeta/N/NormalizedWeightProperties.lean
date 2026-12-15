/- Reading edition
Defines a normalized wide-scale weight system, verifies basic rounding-excess and
band-support properties, proves the normalized weight lies within bounds, and establishes
its scalar proportionality to the wide-scale weight.
-/

module
public import P.Zeta.P.PeakWindowRampProfileDefinitions
public import P.Zeta.P.PairedResidueBoxTransformations

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WeightRescalingTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

variable {Φ : Type}

def normalizedWeight (h η β : ℝ) (r : ℕ) (k₀ : ℤ) (x : GridParameters Φ β r) : WeightSystem := fun j k =>
  (((segmentDegree β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ x.1.2) j k +
      extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ x.1.2) j k) / (((segmentDegree β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r)

theorem rounding_excess_basic_properties {η : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    (∀ j k, DefectVanishesOn.extendedProfile3 r η k₀ i j k ≤ 1) ∧ (∀ k, Antitone fun j => DefectVanishesOn.extendedProfile3 r η k₀ i j k) ∧
      ∀ j k, r ≤ j → DefectVanishesOn.extendedProfile3 r η k₀ i j k = 0 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨fun j k => ?_, fun k j j' hjLe2 => ?_, fun j k hj => ?_⟩
  · unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  · dsimp only
    unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
    split_ifs <;> first
      | exact Real.toNNReal_le_toNNReal (by gcongr)
      | exact le_refl _
      | exact zero_le
      | omega
  · have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr']
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have hNotLt3 : ¬ j < r := by omega
    unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
    split_ifs <;> simp_all

theorem prefix_bounded_of_central_band {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : ParameterSet h η β r k₀) {k : ℤ}
    (hk : isPeakWindow h η β k) : InLowerRange η k₀ k := by
  obtain ⟨h1, h2⟩ := hk
  have hh := hN.h_pos
  have hη := hN.etaPos
  have hβ := hN.beta_le_one_twentieth
  have hBetaPos := hN.betaPos
  unfold scaledHeight2 at h1 h2
  unfold gridRightEndpoint at h2
  have he1 : 1 < Real.exp (k * η) := by
    have e : 7 / 5 * h * (1 - β) = h * (7 / 5 * (1 - β)) := by ring
    rw [e] at h1
    have := le_of_mul_le_mul_left h1 hh
    linarith
  have hCastKPos : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hη.le
    have := Real.exp_le_one_iff.mpr this
    linarith
  have hIntKPos : (0 : ℤ) < k := by exact_mod_cast hCastKPos
  refine ⟨le_trans hN.hKZeroNonpos hIntKPos.le, ?_⟩
  have hExpSuccMulEtaLtTwo : Real.exp ((k + 1) * η) < 2 := by
    have e : 7 / 5 * h * (1 + β) = h * (7 / 5 * (1 + β)) := by ring
    rw [e] at h2
    have := le_of_mul_le_mul_left h2 hh
    linarith
  have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact hExpSuccMulEtaLtTwo
  have h4 : (k : ℝ) < Real.log 2 / η := by
    rw [lt_div_iff₀ hη]
    nlinarith
  exact Int.lt_ceil.mpr h4

theorem normalized_weight_within_bounds {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : ParameterSet h η β r k₀) (x : GridParameters Φ β r) :
    (normalizedWeight h η β r k₀ x).withinBounds r k₀ (logTwoIndex η) := by
  obtain ⟨hle, hanti, hRoundingAux⟩ := rounding_excess_basic_properties (η := η) (k₀ := k₀) hN.one_le_r (x.1.2 : ℕ)
  have hr := hN.one_le_r
  have hWeightExpansion : ∀ j k, normalizedWeight h η β r k₀ x j k =
      (((segmentDegree β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ x.1.2) j k +
        extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ x.1.2) j k) / (((segmentDegree β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) :=
    fun j k => rfl
  have hAntitone3 : ∀ k, Antitone fun j => modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ x.1.2) j k := by
    intro k j j' hjLe2
    dsimp only
    unfold modifiedWeights
    split_ifs <;> first | exact hanti k hjLe2 | exact le_refl _ | exact zero_le | omega
  have hAntitoneP : ∀ k, Antitone fun j => extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ x.1.2) j k := by
    intro k j j' hjLe2
    dsimp only
    unfold extendedScaledWeights
    split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (hanti k hjLe2) zero_le
      | exact Nat.cast_le.mpr (by omega)
      | exact zero_le
      | exact le_refl _
      | omega
  have hRoundedTermLeOne : ∀ j k, modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ x.1.2) j k ≤ 1 := by
    intro j k
    unfold modifiedWeights
    split_ifs
    · exact hle j k
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  have hc_le : ∀ j k, extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ x.1.2) j k ≤ 2 * r := by
    intro j k
    unfold extendedScaledWeights
    split_ifs
    · calc (r : ℝ≥0) * DefectVanishesOn.extendedProfile3 r η k₀ x.1.2 j k ≤ r * 1 := mul_le_mul_of_nonneg_left (hle j k) zero_le
        _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
    · have : ((2 * r - j : ℕ) : ℝ≥0) ≤ ((2 * r : ℕ) : ℝ≥0) := Nat.cast_le.mpr (by omega)
      exact this.trans_eq (by push_cast; ring)
    · exact zero_le
    · exact zero_le
  have hRoundedTermZeroOfRLeJ : ∀ j k, r ≤ j → modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ x.1.2) j k = 0 := by
    intro j k hj
    have hNotLt3 : ¬ j < r := by omega
    unfold modifiedWeights
    split_ifs <;> simp_all
  have hc0 : ∀ j k, r ≤ j → extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ x.1.2) j k = 0 := by
    intro j k hj
    have hNotLt3 : ¬ j < r := by omega
    unfold extendedScaledWeights
    split_ifs <;> simp_all
  have hoff : ∀ k, ¬ (k₀ ≤ k ∧ k < logTwoIndex η) → ¬ isPeakWindow h η β k ∧ ¬ InLowerRange η k₀ k :=
    fun k hk => ⟨fun hI => hk (prefix_bounded_of_central_band hN hI), hk⟩
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hIndexCondition => ?_⟩
  · intro j j' hjLe2
    dsimp only
    rw [hWeightExpansion, hWeightExpansion]
    gcongr
    · exact hAntitone3 k hjLe2
    · exact hAntitoneP k hjLe2
  · rw [hWeightExpansion]
    refine div_le_one_of_le₀ (add_le_add ?_ (hc_le j k)) (zero_le)
    exact mul_le_of_le_one_right (zero_le) (hRoundedTermLeOne j k)
  · rw [hWeightExpansion, hRoundedTermZeroOfRLeJ j k hj, hc0 j k hj]
    simp
  · by_contra hk
    obtain ⟨hI, hW⟩ := hoff k hk
    apply hIndexCondition
    rw [hWeightExpansion]
    unfold modifiedWeights extendedScaledWeights
    simp [hI, hW]

theorem smul_normalized_weight_eq_wide_weight {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : ParameterSet h η β r k₀) (x : GridParameters Φ β r) :
    ((((segmentDegree β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) • normalizedWeight h η β r k₀ x) =
      (shiftedLevelCount β r : ℝ≥0) • averagedExcessFamily (β := β) h η k₀ x := by
  have hr := hN.one_le_r
  have hTwiceRPos : (0 : ℝ≥0) < 2 * r := by
    have : (0 : ℝ≥0) < r := by exact_mod_cast hr
    positivity
  have hc : (((segmentDegree β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (zero_le) hTwiceRPos).ne'
  have hρ : (shiftedLevelCount β r : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold shiftedLevelCount; omega)
  funext j k
  simp only [Pi.smul_apply, smul_eq_mul, normalizedWeight, averagedExcessFamily, averagedWeightProfile]
  rw [mul_div_cancel₀ _ hc, mul_div_cancel₀ _ hρ]

end ZetaTheory.SieveParams.WeightRescalingTransfer
